#!/usr/bin/env python3
"""
Automated privacy, hygiene, schema, and zero-leak audit for `forge-math-results`.

Checks:
1. No proprietary harness references, local private paths, credentials, tokens, or internal codenames.
2. No `sorry`, `admit`, custom `axiom`, `native_decide`, or `implemented_by` in any `Solution.lean` or supporting proof module (sorries are permitted ONLY inside `Challenge.lean` placeholders).
3. Every `formalization.yaml` validates cleanly against the official Mathlib Initiative v0.4 JSON Schema (when schema/jsonschema available) and contains required fields.
4. Every `comparator.json` is valid JSON with required keys and standard axioms only.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_GLOBAL_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("local_home_path", re.compile(r"/Users/mackianni|/home/[a-zA-Z0-9_]+/forge-math")),
    ("private_repo_ref", re.compile(r"forge-math(?!/|-results|\s+results)|\bforge-iron\b", re.I)),
    ("proprietary_harness", re.compile(r"\b(LeanCTL|ForgeVault|leanctl-repl|leanctl-audit|astra_provider|daemon\.py|sniper\.py|guillotine_spec|FunSearch|hostile_audit)\b")),
    ("internal_provider_codename", re.compile(r"\b(gpt-6\.2-astra|gemini-4-neon|gemini-4-carbon|antigravity)\b", re.I)),
    ("api_key_or_secret", re.compile(r"(sk-[A-Za-z0-9]{20,}|AIza[0-9A-Za-z\-_]{25,}|ghp_[A-Za-z0-9]{20,}|OPENAI_API_KEY|GEMINI_API_KEY|ANTHROPIC_API_KEY)")),
    ("formal_conjectures_util", re.compile(r"\bFormalConjecturesUtil\b")),
]

FORBIDDEN_PROOF_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry_token", re.compile(r"\bsorry\b")),
    ("admit_token", re.compile(r"\badmit\b")),
    ("custom_axiom", re.compile(r"^\s*axiom\s+", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe_decl", re.compile(r"^\s*unsafe\s+", re.M)),
]

TEXT_EXTS = {".lean", ".md", ".tex", ".yaml", ".yml", ".json", ".toml", ".sh", ".py", ".txt"}


def strip_lean_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return s


def main() -> int:
    violations: list[str] = []
    files_scanned = 0

    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(part in (".git", ".lake", "__pycache__") for part in rel.parts):
            continue
        if p.name == "privacy_audit.py":
            continue
        if p.suffix not in TEXT_EXTS and p.name not in ("LICENSE", "lean-toolchain"):
            continue
        files_scanned += 1
        text = p.read_text(encoding="utf-8", errors="replace")

        for label, pat in FORBIDDEN_GLOBAL_PATTERNS:
            # FormalConjectures PR template legitimately mentions `FormalConjecturesUtil` only inside submissions/
            if label == "formal_conjectures_util" and rel.parts[0] == "submissions":
                continue
            m = pat.search(text)
            if m:
                violations.append(f"[{label}] {rel}: matched {m.group(0)!r}")

        # Palomar §2.1 mechanical Lean source checks on EVERY committed .lean file
        if p.suffix == ".lean":
            line_count = len(text.splitlines())
            if line_count > 10000:
                violations.append(f"[palomar_line_cap] {rel}: {line_count} > 10000 physical lines")
            non_comment_head = re.sub(r"^\s*(?:/-.*?-/\s*|--[^\n]*\n\s*)*", "", text, flags=re.S)
            if not re.match(r"^module\b", non_comment_head):
                violations.append(f"[palomar_missing_module_header] {rel}: must begin with `module`")
            if p.name == "Challenge.lean":
                byte_len = len(text.encode("utf-8"))
                if line_count > 1000 or byte_len > 102400:
                    violations.append(f"[palomar_challenge_limit] {rel}: {line_count} lines, {byte_len} bytes")

        # Proof integrity scan on all .lean proof files (excluding Challenge.lean and scripts/check_comparator.lean)
        if p.suffix == ".lean" and p.name != "Challenge.lean" and rel.parts[0] == "results":
            code_only = strip_lean_comments(text)
            for label, pat in FORBIDDEN_PROOF_PATTERNS:
                m = pat.search(code_only)
                if m:
                    violations.append(f"[{label}] {rel}: matched {m.group(0)!r}")

    # Validate comparator.json and formalization.yaml coverage across every results/* package
    pkg_dirs = sorted(p for p in (ROOT / "results").iterdir() if p.is_dir())
    comp_files = sorted(ROOT.glob("results/*/comparator.json"))
    if len(comp_files) != len(pkg_dirs) or len(pkg_dirs) < 3:
        violations.append(f"[comparator_count] expected {len(pkg_dirs)} comparator.json files (1 per results/* package), found {len(comp_files)}")
    for cf in comp_files:
        try:
            cfg = json.loads(cf.read_text(encoding="utf-8"))
            for req in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms"):
                if req not in cfg:
                    violations.append(f"[comparator_schema] {cf.relative_to(ROOT)} missing key {req!r}")
            extra_ax = set(cfg.get("permitted_axioms", [])) - {"propext", "Quot.sound", "Classical.choice"}
            if extra_ax:
                violations.append(f"[comparator_axioms] {cf.relative_to(ROOT)} non-standard axioms {extra_ax}")
        except Exception as exc:
            violations.append(f"[comparator_json] {cf.relative_to(ROOT)}: {exc}")

    # Validate formalization.yaml files against v0.4 schema if available
    yaml_files = sorted(ROOT.glob("results/*/formalization.yaml"))
    if len(yaml_files) != len(pkg_dirs):
        violations.append(f"[yaml_count] expected {len(pkg_dirs)} formalization.yaml files (1 per results/* package), found {len(yaml_files)}")
    schema_path = Path("/tmp/formalization_v04.schema.json")
    try:
        import yaml
        import jsonschema

        schema = json.loads(schema_path.read_text(encoding="utf-8")) if schema_path.exists() else None
        for yf in yaml_files:
            doc = yaml.safe_load(yf.read_text(encoding="utf-8"))
            if schema is not None:
                jsonschema.validate(instance=doc, schema=schema)
            else:
                for req in ("version", "project", "sources", "automation", "review"):
                    if req not in doc:
                        violations.append(f"[yaml_schema] {yf.relative_to(ROOT)} missing key {req!r}")
    except Exception as exc:
        violations.append(f"[yaml_validation] {exc}")

    if violations:
        print(f"PRIVACY_AUDIT_FAIL ({len(violations)} violation(s) across {files_scanned} files):")
        for v in violations:
            print("  -", v)
        return 1

    print(f"PRIVACY_AUDIT_PASS: 0 violations across {files_scanned} files; {len(comp_files)} comparator.json, {len(yaml_files)} formalization.yaml, and all Palomar module checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
