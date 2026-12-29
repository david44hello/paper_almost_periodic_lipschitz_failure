#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check solution sources, claim names, and the axiom dependencies reported by Lean."""

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|"
    r"csimp|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
    re.MULTILINE,
)


def claim_names():
    config = json.loads((ROOT / "comparator.json").read_text())
    if set(config["permitted_axioms"]) != PERMITTED:
        raise ValueError("Unexpected axiom policy")
    with (ROOT / "CLAIM_MAP.tsv").open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    names = [row["lean_decl"] for row in rows]
    if not all(re.fullmatch(r"AlmostPeriodicLipschitzFailure\.\w+", name) for name in names):
        raise ValueError("Invalid declaration in the claim map")
    main_names = [
        row["lean_decl"]
        for row in rows
        if row["kind"] in ("main_theorem", "main_corollary")
    ]
    if main_names != config["theorem_names"] or len(set(main_names)) != 3:
        raise ValueError("Claim map and comparator selection disagree")
    return names


def scan_sources():
    for source in sorted([*ROOT.glob("*.lean"), *(ROOT / "AlmostPeriodicLipschitzFailure").rglob("*.lean")]):
        code = source.read_text()
        if source.name == "RegistryChallenge.lean":
            code, count = re.subn(r"(?m)^  sorry$", "", code)
            if count != 3:
                raise ValueError(f"Expected 3 open statements in RegistryChallenge.lean, found {count}")
        match = BANNED.search(code)
        if match:
            raise ValueError(f"{source.relative_to(ROOT)} contains banned token {match.group()!r}")


def parse_reports(names, text):
    found = {}
    for name, report in REPORT.findall(text):
        if name in found:
            raise ValueError(f"Duplicate report for {name}")
        dependencies = {item.strip() for item in report.split(",") if item.strip()}
        if dependencies - PERMITTED:
            raise ValueError(f"Unexpected axiom for {name}: {sorted(dependencies - PERMITTED)}")
        found[name] = ", ".join(sorted(dependencies)) or "none"
    if set(names) != set(found):
        missing = sorted(set(names) - set(found))
        extra = sorted(set(found) - set(names))
        raise ValueError(f"Incomplete or unexpected Lean reports (missing={missing}, extra={extra})")
    return found


def report(names):
    source = (
        "import AlmostPeriodicLipschitzFailure\n"
        + "".join(f"#print axioms {name}\n" for name in names)
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        input=source,
        text=True,
        check=True,
        stdout=subprocess.PIPE,
    )
    return parse_reports(names, proc.stdout)


def self_test():
    if not BANNED.search("by admit") or BANNED.search("by exact h"):
        raise ValueError("Source check failed")
    parse_reports(["T"], "'T' depends on axioms: [propext]")
    for invalid in ("", "'T' depends on axioms: [sorryAx]"):
        try:
            parse_reports(["T"], invalid)
        except ValueError:
            continue
        raise ValueError("Invalid report accepted")
    print("Audit tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    for name in ("scan", "test"):
        mode.add_argument("--" + name, action="store_true")
    args = parser.parse_args()
    if args.test:
        return self_test()
    names = claim_names()
    scan_sources()
    if args.scan:
        print("Source check passed.")
        return
    results = report(names)
    for name in names:
        print(f"  {name}: [{results[name]}]")
    print(f"Checked {len(names)} axiom reports.")


if __name__ == "__main__":
    main()
