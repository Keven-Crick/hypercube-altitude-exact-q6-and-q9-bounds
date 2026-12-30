#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast (< 10 s) pure-stdlib, zero-float, read-only verifier for hypercube-altitude-exact-q6-and-q9-bounds v2.0.0.

Usage:
    python3 -I -B verify_all.py [--out FILE]

Read-only safe: nothing is written inside this repository directory (can be 0555/0444 and invoked from /).
Requires Python 3.11+ standard library only (zero floating-point arithmetic, no external packages, no Lean toolchain).
For live Lean 4.37.0 builds, leanchecker --fresh Audit, and mutant execution, run:
    python3 -I -B verify.py --with-lean [--toolchain DIR]

Exit codes:
    0 = PASS
    1 = integrity, hygiene, receipt, or mathematical verification failure
    2 = damaged copy (missing required file), missing --out parent directory, or CLI usage error
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_LEAN_FILES = sorted([
    "Audit.lean",
    "HypercubeAltitude.lean",
    "HypercubeAltitude/Barriers.lean",
    "HypercubeAltitude/Charge.lean",
    "HypercubeAltitude/ExactQ6.lean",
    "HypercubeAltitude/ExactQ8.lean",
    "HypercubeAltitude/FarkasResolution.lean",
    "HypercubeAltitude/ForkBridge.lean",
    "HypercubeAltitude/ForkBudget.lean",
    "HypercubeAltitude/ForkCoverage.lean",
    "HypercubeAltitude/ForkData.lean",
    "HypercubeAltitude/ForkMatrix.lean",
    "HypercubeAltitude/ForkNumbers.lean",
    "HypercubeAltitude/ForkSpec.lean",
    "HypercubeAltitude/ForkTable.lean",
    "HypercubeAltitude/ForkTree.lean",
    "HypercubeAltitude/Graph.lean",
    "HypercubeAltitude/Harper.lean",
    "HypercubeAltitude/Hypercube.lean",
    "HypercubeAltitude/LastEdge.lean",
    "HypercubeAltitude/OrderedFlower.lean",
    "HypercubeAltitude/Pedestrian.lean",
    "HypercubeAltitude/UpperBounds.lean",
    "HypercubeAltitude/ZeroSlackQ9.lean",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
])

EXPECTED_THEOREMS_BY_MODULE = {
    "HypercubeAltitude/Graph.lean": 28,
    "HypercubeAltitude/Hypercube.lean": 28,
    "HypercubeAltitude/Harper.lean": 7,
    "HypercubeAltitude/Pedestrian.lean": 35,
    "HypercubeAltitude/ExactQ6.lean": 11,
    "HypercubeAltitude/ZeroSlackQ9.lean": 16,
    "HypercubeAltitude/UpperBounds.lean": 24,
    "HypercubeAltitude/Barriers.lean": 3,
    "HypercubeAltitude/Charge.lean": 3,
    "HypercubeAltitude/LastEdge.lean": 6,
    "HypercubeAltitude/OrderedFlower.lean": 3,
    "HypercubeAltitude/FarkasResolution.lean": 11,
    "HypercubeAltitude/ForkSpec.lean": 0,
    "HypercubeAltitude/ForkTable.lean": 0,
    "HypercubeAltitude/ForkTree.lean": 0,
    "HypercubeAltitude/ForkCoverage.lean": 1,
    "HypercubeAltitude/ForkBudget.lean": 6,
    "HypercubeAltitude/ForkBridge.lean": 1,
    "HypercubeAltitude/ForkNumbers.lean": 2,
    "HypercubeAltitude/ForkMatrix.lean": 1,
    "HypercubeAltitude/ForkData.lean": 1,
    "HypercubeAltitude/ExactQ8.lean": 5,
}

UMBRELLA_IMPORTS = [
    "HypercubeAltitude.Graph",
    "HypercubeAltitude.Hypercube",
    "HypercubeAltitude.Harper",
    "HypercubeAltitude.Pedestrian",
    "HypercubeAltitude.ExactQ6",
    "HypercubeAltitude.ZeroSlackQ9",
    "HypercubeAltitude.UpperBounds",
    "HypercubeAltitude.Barriers",
    "HypercubeAltitude.Charge",
    "HypercubeAltitude.LastEdge",
    "HypercubeAltitude.OrderedFlower",
    "HypercubeAltitude.ExactQ8",
]

CERT_RESOURCE_OPT_FILES = {
    "HypercubeAltitude/ForkData.lean",
    "HypercubeAltitude/ForkMatrix.lean",
    "HypercubeAltitude/ForkNumbers.lean",
}

HEADLINE_THEOREMS = [
    # Inherited Version 1.0.0 headline theorems
    "HypercubeAltitude.bipartite_k23free_trail6_rigid",
    "HypercubeAltitude.bipartite_k23free_trail_len_le6",
    "HypercubeAltitude.bipartite_k23free_6reg_altitude_ge_5",
    "HypercubeAltitude.altitude_q6_ge_5",
    "HypercubeAltitude.altitude_q6_exact",
    "HypercubeAltitude.q9Cert_valid",
    "HypercubeAltitude.cube_trail_q9_properties",
    "HypercubeAltitude.altitude_q9_ge_6",
    "HypercubeAltitude.altitude_qd_ge_6_of_ge_9",
    "HypercubeAltitude.altitude_q9_bracket",
    "HypercubeAltitude.hart_superadd",
    "HypercubeAltitude.harper_edge_isoperimetric",
    "HypercubeAltitude.pedestrian_double_blocked_ineq",
    "HypercubeAltitude.altitude_qd_harper_lb",
    "HypercubeAltitude.altitude_q13_ge_7",
    "HypercubeAltitude.altitude_q18_ge_8",
    "HypercubeAltitude.altitude_q19_ge_9",
    "HypercubeAltitude.altitude_q22_ge_10",
    "HypercubeAltitude.altitude_cartesian_subadd",
    "HypercubeAltitude.checkQ4SymmProp_valid",
    "HypercubeAltitude.checkQ4NoPath4_valid",
    "HypercubeAltitude.altitude_q4_le_3",
    "HypercubeAltitude.altitude_qd_le_three_quarters",
    "HypercubeAltitude.flower_no_simple_7path",
    "HypercubeAltitude.single_trail_wall_k7",
    "HypercubeAltitude.class_ordering_linear_barrier",
    # Version 2.0.0 new & shared-library headline theorems
    "HypercubeAltitude.gk_charge",
    "HypercubeAltitude.gk_cube_trail_cap",
    "HypercubeAltitude.q8_no_trail_cap_six",
    "HypercubeAltitude.Fork.verify_sound",
    "HypercubeAltitude.Fork.budget_of_table",
    "HypercubeAltitude.Fork.charge_bridge",
    "HypercubeAltitude.Fork.ps8_eq",
    "HypercubeAltitude.Fork.sums8",
    "HypercubeAltitude.Fork.matrix8",
    "HypercubeAltitude.Fork.checked8",
    "ExactCert.FarkasResolution.farkas",
    "HypercubeAltitude.fork_degree_bound",
    "HypercubeAltitude.eliminate_degree",
    "HypercubeAltitude.altitude_qd_ge_6_of_ge_8",
    "HypercubeAltitude.altitude_q8_ge_6",
    "HypercubeAltitude.altitude_q8_exact",
    "HypercubeAltitude.altitude_qd_harper_last_edge",
    "HypercubeAltitude.harperZeta_jump_four_mul_add_three",
    "HypercubeAltitude.altitude_qd_harper_last_edge_infinite",
    "HypercubeAltitude.altitude_q12_ge_7",
    "HypercubeAltitude.altitude_q17_ge_8",
    "HypercubeAltitude.altitude_q21_ge_10",
    "HypercubeAltitude.extend_edge_list",
    "HypercubeAltitude.flower_stepKeys_nodup",
    "HypercubeAltitude.ordered_flower",
]

FORBIDDEN_LEAN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable)[ \t]+)*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("by_decide", re.compile(r"\bby[ \t]+decide\b")),
    ("decide_tactic", re.compile(r"(?:<;>|;)[ \t]*decide\b")),
    ("decide_eol", re.compile(r"(?m)\bdecide[ \t]*$")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("syntax_ext", re.compile(r"(?m)^[ \t]*(?:(?:local|scoped)[ \t]+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat)\b")),
    ("set_option_unsafe", re.compile(r"(?m)\bset_option\b(?![ \t]+(?:maxRecDepth[ \t]+10000|maxHeartbeats[ \t]+0)[ \t]*$)")),
    ("hash_cmd", re.compile(r"(?m)^[ \t]*#(?:eval|reduce|exit|check_failure)\b")),
    ("run_cmd", re.compile(r"\b(?:run_cmd|run_elab|run_meta|run_tac)\b")),
    ("initialize", re.compile(r"\b(?:builtin_)?initialize\b")),
    ("reduce_bool", re.compile(r"\b(?:ofReduceBool|ofReduceNat|trustCompiler)\b")),
    ("lean_meta", re.compile(r"\bLean\.")),
    ("local_instance", re.compile(r"\b(?:local|scoped)[ \t]+instance\b")),
    ("attribute_cmd", re.compile(r"(?m)^[ \t]*attribute[ \t]*\[")),
    ("csimp", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("mathlib", re.compile(r"\bMathlib\b")),
    ("compiler_aux_ref", re.compile(r"_unsafe_rec|\._impl\b|\bctorIdx\b")),
]

Q4_TABLE = {
    (1, 0): 0, (1, 2): 0,
    (3, 1): 1, (3, 3): 1,
    (0, 0): 2, (0, 1): 2,
    (2, 2): 3, (2, 3): 3,
    (1, 1): 4, (1, 3): 4,
    (3, 0): 5, (3, 2): 5,
    (0, 2): 6, (0, 3): 6,
    (2, 0): 7, (2, 1): 7,
}


class Failed(Exception):
    """Integrity, hygiene, receipt, or mathematical check failure (exit 1)."""


class Missing(Exception):
    """Missing required file, damaged copy, or CLI usage error (exit 2)."""


def need(ok: bool, msg: str, exc: type[Exception] = Failed) -> None:
    if not ok:
        raise exc(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


class FileView:
    """Read-only filesystem view with optional in-memory overlay for zero-write fault controls."""

    def __init__(self, root: Path, overrides: dict[str, bytes | None] | None = None):
        self.root = root
        self.overrides: dict[str, bytes | None] = overrides or {}

    def read_bytes(self, rel: str) -> bytes:
        if rel in self.overrides:
            val = self.overrides[rel]
            if val is None:
                raise Missing(f"missing file: {rel}")
            return val
        p = self.root / rel
        if not p.is_file():
            raise Missing(f"missing file: {rel}")
        return p.read_bytes()

    def read_text(self, rel: str) -> str:
        return self.read_bytes(rel).decode("utf-8")

    def read_json(self, rel: str) -> dict:
        try:
            obj = json.loads(self.read_text(rel))
        except Missing:
            raise
        except Exception as exc:
            raise Failed(f"malformed JSON in {rel}: {exc}") from exc
        need(isinstance(obj, dict), f"non-object JSON in {rel}")
        return obj

    def sha256(self, rel: str) -> str:
        return sha256_bytes(self.read_bytes(rel))

    def list_files(self, prefix: str = "") -> list[str]:
        found = {
            p.relative_to(self.root).as_posix()
            for p in self.root.rglob("*")
            if p.is_file()
        }
        for k, val in self.overrides.items():
            if val is None:
                found.discard(k)
            else:
                found.add(k)
        if prefix:
            pf = prefix.rstrip("/") + "/"
            return sorted(f for f in found if f.startswith(pf))
        return sorted(found)


# ---------------------------------------------------------------------------
# 1. Manifest & Transparent Source-Edits Provenance Checks
# ---------------------------------------------------------------------------

def check_sha256sums(v: FileView) -> dict[str, str]:
    raw = v.read_text("SHA256SUMS")
    listed: dict[str, str] = {}
    for ln in raw.splitlines():
        s = ln.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        need(len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]) is not None,
             f"malformed SHA256SUMS line: {s[:80]}")
        digest, rel = parts[0], re.sub(r"^\./", "", parts[1])
        need(rel not in listed, f"duplicate SHA256SUMS entry: {rel}")
        listed[rel] = digest
    need(bool(listed), "empty SHA256SUMS manifest")
    actual_files = {f for f in v.list_files() if f != "SHA256SUMS"}
    listed_set = set(listed.keys())
    missing_files = sorted(listed_set - actual_files)
    need(not missing_files, f"missing files listed in SHA256SUMS: {missing_files[:5]}", Missing)
    stray_files = sorted(actual_files - listed_set)
    need(not stray_files, f"unhashed stray files outside SHA256SUMS: {stray_files[:5]}", Failed)
    for rel, digest in listed.items():
        got = v.sha256(rel)
        need(got == digest, f"SHA256SUMS mismatch for {rel}: got {got[:16]} want {digest[:16]}")
    return listed


_LEAN_TOK_RE = re.compile(r'--|/-|-/|"(?:\\.|[^"\\])*"')


def strip_lean_comments(src: str, strip_strings: bool = False) -> str:
    """Nested-block-comment and string-literal aware Lean source stripper."""
    out: list[str] = []
    pos, depth, n = 0, 0, len(src)
    while pos < n:
        m = _LEAN_TOK_RE.search(src, pos)
        if m is None:
            out.append(src[pos:] if depth == 0 else "\n" * src.count("\n", pos))
            break
        s, e = m.span()
        tok = m.group(0)
        if depth == 0:
            if s > pos:
                out.append(src[pos:s])
            if tok == "--":
                nl = src.find("\n", e)
                pos = n if nl == -1 else nl
                continue
            elif tok == "/-":
                depth = 1
            elif tok == "-/":
                out.append(tok)
            else:
                out.append(" " * (e - s) if strip_strings else tok)
            pos = e
        else:
            out.append("\n" * src.count("\n", pos, s))
            if tok == "/-":
                depth += 1
                pos = e
            elif tok == "-/":
                depth -= 1
                pos = e
            else:
                pos = s + 1
                if src[s] == "\n":
                    out.append("\n")
    return "".join(out)


def lean_sums_digest(v: FileView) -> str:
    lines = [f"{v.sha256('lean/' + rel)}  ./{rel}\n" for rel in EXPECTED_LEAN_FILES]
    return sha256_text("".join(lines))


def check_source_edits(v: FileView) -> dict:
    se = v.read_json("source_edits.json")
    need(se.get("edited_theorem_type_lines") == 0, "source_edits.json must have edited_theorem_type_lines == 0")
    unch = se.get("unchanged", {})
    ed = se.get("edited_files", {})
    need(sorted(list(unch.keys()) + list(ed.keys())) == EXPECTED_LEAN_FILES,
         "source_edits.json file inventory mismatch")
    for rel, want_sha in unch.items():
        got = v.sha256("lean/" + rel)
        need(got == want_sha, f"unchanged file hash mismatch for lean/{rel}")

    proof_lines_verified = 0
    import_lines_verified = 0
    comment_lines_verified = 0
    for rel, info in ed.items():
        need(info.get("edited_theorem_type_lines") == 0, f"edited_theorem_type_lines != 0 in {rel}")
        raw = v.read_text("lean/" + rel)
        need(sha256_text(raw) == info["sha256_now"], f"sha256_now mismatch for lean/{rel}")
        lines = raw.splitlines()
        for item in info["lines"]:
            lno = item["line"]
            need(1 <= lno <= len(lines), f"invalid line {lno} in source_edits.json for {rel}")
            need(lines[lno - 1] == item["now"], f"edited line text mismatch at {rel}:{lno}")
            kind = item["kind"]
            if kind == "proof_by_decide_removal":
                proof_lines_verified += 1
            elif kind == "umbrella_import":
                import_lines_verified += 1
            elif kind == "comment":
                comment_lines_verified += 1
            else:
                raise Failed(f"unexpected edit kind {kind!r} at {rel}:{lno}")

    need(proof_lines_verified == se.get("edited_proof_lines") == 3,
         f"edited_proof_lines mismatch: got {proof_lines_verified}")
    need(import_lines_verified == se.get("edited_import_lines") == 4,
         f"edited_import_lines mismatch: got {import_lines_verified}")
    need(comment_lines_verified == se.get("edited_comment_lines"),
         f"edited_comment_lines mismatch: got {comment_lines_verified}")

    # Check inherited Version 1.0.0 8-module byte identity list
    inh = se.get("inherited_v1_modules_byte_identical", [])
    need(len(inh) == 8, f"expected 8 byte-identical Version 1.0.0 modules, got {len(inh)}")
    for rel in inh:
        need(rel in unch, f"inherited Version 1.0.0 module {rel} missing from unchanged map")

    cur_sums = lean_sums_digest(v)
    need(se.get("reference_archive", {}).get("sources_sha256_of_sums_after") == cur_sums,
         "source_edits.json sources_sha256_of_sums_after mismatch")
    mv = se.get("post_edit_x86_64_multikernel", {})
    need(mv.get("nanoda_type_errors") == 0 and isinstance(mv.get("nanoda_declarations"), int) and mv["nanoda_declarations"] > 0,
         "post_edit_x86_64_multikernel nanoda record invalid")
    return {
        "edited_theorem_type_lines": 0,
        "edited_proof_lines": proof_lines_verified,
        "edited_import_lines": import_lines_verified,
        "edited_comment_lines": comment_lines_verified,
        "sources_sha256_of_sums": cur_sums,
        "leanexport_sha256": mv["export_sha256"],
    }


# ---------------------------------------------------------------------------
# 2. Static Lean Hygiene, Audit.lean 1:1 Parity, and Receipt/Mutants Checks
# ---------------------------------------------------------------------------

def scan_lean_forbidden(src: str, rel: str = "") -> list[str]:
    code = strip_lean_comments(src, strip_strings=True)
    hits = [name for name, pat in FORBIDDEN_LEAN if pat.search(code)]
    if rel and rel not in CERT_RESOURCE_OPT_FILES and re.search(r"\bset_option\b", code):
        hits.append("set_option_outside_cert_data")
    return hits


def check_lean_hygiene(v: FileView) -> dict:
    lean_files = [f[len("lean/"):] for f in v.list_files("lean")]
    need(lean_files == EXPECTED_LEAN_FILES, f"unexpected lean/ inventory: {lean_files}")
    tc = v.read_text("lean/lean-toolchain").strip()
    need(tc == "leanprover/lean4:v4.37.0", f"unexpected lean-toolchain: {tc!r}")
    mf = v.read_json("lean/lake-manifest.json")
    need(mf.get("packages") == [], f"lake-manifest.json must have packages=[], got {mf.get('packages')!r}")

    pub_thms_all: list[str] = []
    per_mod: dict[str, int] = {}
    priv_thms = 0
    pub_defs = 0
    priv_defs = 0

    for rel in EXPECTED_LEAN_FILES:
        if not rel.endswith(".lean"):
            continue
        raw = v.read_text("lean/" + rel)
        hits = scan_lean_forbidden(raw, rel=rel)
        need(not hits, f"forbidden Lean tokens in {rel}: {hits}")
        if rel in ("Audit.lean", "HypercubeAltitude.lean"):
            continue
        code = strip_lean_comments(raw, strip_strings=False)
        ns_stack: list[str] = []
        mod_pub = 0
        for ln in code.splitlines():
            s = ln.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if m_ns:
                ns_stack.extend(m_ns.group(1).split("."))
                continue
            m_end = re.match(r"^end\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if m_end:
                parts = m_end.group(1).split(".")
                if ns_stack[-len(parts):] == parts:
                    del ns_stack[-len(parts):]
                continue
            m_decl = re.match(r"^(private\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if not m_decl:
                continue
            is_priv = bool(m_decl.group(1))
            kind = m_decl.group(2)
            name = m_decl.group(3)
            if kind in ("theorem", "lemma"):
                if is_priv:
                    priv_thms += 1
                else:
                    mod_pub += 1
                    pub_thms_all.append(".".join(ns_stack + [name]) if ns_stack else name)
            else:
                if is_priv:
                    priv_defs += 1
                else:
                    pub_defs += 1
        per_mod[rel] = mod_pub

    need(per_mod == EXPECTED_THEOREMS_BY_MODULE, f"per-module theorem count mismatch: {per_mod}")
    need(len(pub_thms_all) == 192, f"expected 192 public theorems, got {len(pub_thms_all)}")
    need(priv_thms == 181 and pub_defs == 226 and priv_defs == 29,
         f"declaration count drift: priv_thms={priv_thms}, pub_defs={pub_defs}, priv_defs={priv_defs}")
    total_named = len(pub_thms_all) + priv_thms + pub_defs + priv_defs
    need(total_named == 628, f"expected 628 total named declarations, got {total_named}")

    pub_set = set(pub_thms_all)
    for ht in HEADLINE_THEOREMS:
        need(ht in pub_set, f"missing headline theorem: {ht}")

    # 1:1 Audit.lean parity
    audit_code = strip_lean_comments(v.read_text("lean/Audit.lean"), strip_strings=False)
    audited = re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", audit_code)
    need(len(audited) == len(set(audited)), "duplicate #print axioms in Audit.lean")
    need(set(audited) == pub_set, f"Audit.lean parity mismatch: diff={set(audited) ^ pub_set}")

    # Root umbrella imports all top-level library modules
    root_code = strip_lean_comments(v.read_text("lean/HypercubeAltitude.lean"), strip_strings=False)
    for mod_name in UMBRELLA_IMPORTS:
        need(f"import {mod_name}" in root_code, f"HypercubeAltitude.lean missing import {mod_name}")

    return {
        "toolchain": tc,
        "public_theorems": len(pub_thms_all),
        "inherited_v1_theorems": 152,
        "farkas_library_theorems": 11,
        "new_followup_theorems": 29,
        "private_theorems": priv_thms,
        "total_theorems_incl_private": len(pub_thms_all) + priv_thms,
        "public_definitions": pub_defs,
        "private_definitions": priv_defs,
        "total_named_declarations": total_named,
        "audited_in_audit_lean": len(audited),
    }


def _contains_pending(obj) -> bool:
    if isinstance(obj, str):
        return "pending" in obj.lower()
    if isinstance(obj, list):
        return any(_contains_pending(x) for x in obj)
    if isinstance(obj, dict):
        return any(_contains_pending(k) or _contains_pending(val) for k, val in obj.items())
    return False


def check_mutants_and_receipt(v: FileView) -> dict:
    rec = v.read_json("lean_verification_receipt.json")
    need(not _contains_pending(rec), "lean_verification_receipt.json must contain zero 'pending' fields")
    need(rec.get("disposition") == "VERIFIED" and rec.get("verdict") == "PASS", "invalid receipt disposition/verdict")
    need(rec.get("exit_code") == 0 and rec.get("complete") is True and rec.get("status") == "complete",
         "receipt incomplete or nonzero exit")
    need(rec.get("total_theorems") == 192 and rec.get("audited_count") == 192 and rec.get("total_named_declarations") == 628,
         "receipt theorem/declaration count mismatch")
    need(rec.get("inherited_v1_theorems") == 152 and rec.get("farkas_library_theorems") == 11 and rec.get("new_followup_theorems") == 29,
         "receipt theorem split mismatch")
    need(rec.get("nonstandard_axioms") == [] and rec.get("forbidden_tokens_in_code") == [],
         "receipt reports nonstandard axioms or forbidden tokens")
    need(rec.get("leanchecker_fresh_pass") is True, "receipt leanchecker_fresh_pass != True")
    cur_sums = lean_sums_digest(v)
    need(rec.get("sources_sha256_of_sums") == cur_sums, "receipt sources_sha256_of_sums mismatch")
    src_map = rec.get("sources_sha256", {})
    need(sorted(src_map.keys()) == EXPECTED_LEAN_FILES, "receipt sources_sha256 file inventory mismatch")
    for rel, want in src_map.items():
        need(v.sha256("lean/" + rel) == want, f"receipt sources_sha256 mismatch for {rel}")

    # Verify settled pre-edit Dual-ISA suite matches across x86_64 & aarch64
    pre_runs = rec.get("pre_edit_dual_isa_runs", [])
    need(len(pre_runs) == 2 and {r["isa"] for r in pre_runs} == {"x86_64", "aarch64"},
         "pre_edit_dual_isa_runs must cover x86_64 and aarch64")
    need(pre_runs[0]["cross_isa_digest"] == pre_runs[1]["cross_isa_digest"],
         "pre-edit Dual-ISA cross_isa_digest mismatch")
    need(pre_runs[0]["axioms_sha256"] == pre_runs[1]["axioms_sha256"],
         "pre-edit Dual-ISA axioms_sha256 mismatch")

    # Verify post-edit x86_64 multi-kernel check (leanchecker --fresh Audit + leanexport + nanoda)
    mk = rec.get("v2_post_edit_x86_64_multikernel", {})
    need(mk.get("isa") == "x86_64" and mk.get("leanchecker_fresh_pass") is True,
         "post-edit x86_64 multi-kernel check incomplete")
    need(mk.get("sources_sha256_of_sums") == cur_sums,
         "post-edit multi-kernel sources_sha256_of_sums mismatch")
    le = mk.get("leanexport", {})
    need(le.get("roots") == 192 and isinstance(le.get("bytes"), int) and le["bytes"] > 0
         and re.fullmatch(r"[0-9a-f]{64}", str(le.get("sha256", ""))) is not None,
         "post-edit leanexport metadata invalid")
    nan = mk.get("second_kernel", {})
    need(nan.get("name") == "nanoda" and nan.get("version") == "0.4.31"
         and nan.get("type_errors") == 0 and isinstance(nan.get("declarations"), int) and nan["declarations"] > 0,
         "post-edit nanoda check mismatch")

    # Cross-check source_edits.json leanexport SHA against receipt
    se = v.read_json("source_edits.json")
    need(se.get("post_edit_x86_64_multikernel", {}).get("export_sha256") == le["sha256"],
         "source_edits.json export_sha256 disagrees with lean_verification_receipt.json")

    rep = rec.get("replay_of_these_files", {})
    need(rep.get("status") == "complete" and len(rep.get("runs", [])) >= 1,
         "replay_of_these_files incomplete")
    r0 = rep["runs"][0]
    need(r0.get("verdict") == "PASS" and r0.get("sources_sha256_of_sums") == cur_sums,
         "replay_of_these_files sources_sha256_of_sums mismatch")

    # Check 192 axioms map
    ax_map = rec.get("axioms", {})
    need(len(ax_map) == 192, f"expected 192 axioms in receipt, got {len(ax_map)}")
    for name, axs in ax_map.items():
        need(set(axs) <= AXIOMS, f"nonstandard axiom for {name}: {axs}")

    # Validate lean_mutants.json
    muts = v.read_json("lean_mutants.json")
    mlist = muts.get("mutants", [])
    paired = [m for m in mlist if "text" in m]
    src_m = [m for m in mlist if "file" in m]
    need(len(paired) >= 12 and len(src_m) >= 8 and len(mlist) == len(paired) + len(src_m),
         f"expected >= 12 paired probes and >= 8 source mutants, got {len(paired)} + {len(src_m)}")
    for m in paired:
        need("<?>" in m["text"] and m["accepted_with"] != m["refused_with"],
             f"malformed paired probe {m.get('id')}")
        need(m.get("probe_kind") in ("false_proposition", "altered_proof_attempt"),
             f"missing/invalid probe_kind on {m.get('id')}")
    for m in src_m:
        stxt = v.read_text("lean/" + m["file"])
        cnt = stxt.count(m["old"])
        need(cnt == 1, f"source mutant {m['id']} anchor count={cnt} in lean/{m['file']}")

    return {
        "paired_twins": len(paired),
        "source_mutants": len(src_m),
        "total_mutants": len(mlist),
        "nanoda_declarations": nan["declarations"],
        "pre_edit_dual_isa_digest": pre_runs[0]["cross_isa_digest"],
        "v2_leanexport_sha256": le["sha256"],
    }


# ---------------------------------------------------------------------------
# 3. Independent Zero-Float Combinatorial Verifiers
# ---------------------------------------------------------------------------

def harper_zeta(n: int) -> int:
    return sum(i.bit_count() for i in range(n))


def ceil_d_div_log2_d(d: int) -> int:
    """Exact integer ceil(d / log2(d)) via 2^d <= d^m (zero floating-point arithmetic)."""
    if d <= 1:
        return d
    m = 1
    lhs = 1 << d
    while lhs > (d ** m):
        m += 1
    return m


def verify_hart_superadd(limit: int = 64) -> int:
    z = [harper_zeta(i) for i in range(2 * limit + 1)]
    pairs = 0
    for a in range(limit + 1):
        for b in range(limit + 1):
            need(z[a] + z[b] + min(a, b) <= z[a + b], f"Hart superadditivity failed at ({a}, {b})")
            pairs += 1
    return pairs


def verify_last_edge_arithmetic() -> list[dict]:
    # Verify zeta(k+1) - zeta(k) == popcount(k) and popcount(k) >= 2 => B(k) + 3 <= B(k+1) for k = 1..64
    for k in range(1, 65):
        zk = harper_zeta(k)
        zk1 = harper_zeta(k + 1)
        jump = zk1 - zk
        need(jump == k.bit_count(), f"zeta jump != popcount at k={k}")
        if jump >= 2:
            need((2 * zk - (k - 1)) + 3 <= (2 * zk1 - k), f"last-edge deficit < 3 at k={k}")
    # Verify infinite family k = 4n + 3 has popcount(k) >= 2 for n = 0..32
    for n in range(0, 33):
        k = 4 * n + 3
        need(harper_zeta(k) + 2 <= harper_zeta(k + 1), f"4n+3 jump < 2 at n={n}")
    rows = []
    for k in (3, 4, 5, 6, 7, 8, 9, 10):
        zk = harper_zeta(k)
        zk1 = harper_zeta(k + 1)
        jump = zk1 - zk
        rows.append({
            "k": k,
            "popcount_k": jump,
            "zeta_k": zk,
            "zeta_k_plus_1": zk1,
            "B_k": 2 * zk - (k - 1),
            "B_k_plus_1": 2 * zk1 - k,
            "applies_last_edge": jump >= 2,
            "implied_lb": (k + 1) if jump >= 2 else None,
        })
    return rows


def build_altitude_table_d0_22() -> list[dict]:
    rows = []
    for d in range(0, 23):
        ub = d if d <= 3 else (3 * d + 3) // 4
        ds5 = ceil_d_div_log2_d(d)
        kul_t1_lb = d if d <= 3 else (3 if d == 4 else (4 if d <= 16 else ds5))
        hlb = 0
        for k in range(1, d + 2):
            if 2 * harper_zeta(k) - (k - 1) < d:
                hlb = k
        v1_lb = hlb
        if d == 5:
            v1_lb = max(v1_lb, 4)
        if d >= 6:
            v1_lb = max(v1_lb, 5)
        if d >= 9:
            v1_lb = max(v1_lb, 6)
        v2_lb = v1_lb
        if d >= 8:
            v2_lb = max(v2_lb, 6)
        for k in range(1, d + 2):
            if k.bit_count() >= 2 and 2 * harper_zeta(k + 1) - k <= d:
                v2_lb = max(v2_lb, k + 1)
        zwall = None
        for k in range(1, 15):
            if 2 * harper_zeta(k) - (k - 1) == d:
                zwall = k
        rows.append({
            "d": d,
            "kulamarva_table1_lb": kul_t1_lb,
            "kulamarva_ub": ub,
            "desilva_thm5_lb": ds5,
            "desilva_harper_exact_lb": hlb,
            "v1_lb": v1_lb,
            "our_lb": v2_lb,
            "our_ub": ub,
            "exact": v2_lb == ub,
            "zero_slack_k": zwall,
        })
    return rows


# --- Exact Centred-Word & Port-Charge Replay directly against ForkNumbers.lean ---

def fork_sig(xs: list[int]) -> int:
    acc = 0
    for x in xs:
        acc = acc * 12 + (xs.index(x) + 1)
    return acc


def parse_fork_numbers_from_lean(src: str) -> tuple[list[list[int]], int, int, int]:
    mw = re.search(r"def words8 : List \(List Nat\) := (\[.*\])", src)
    mi = re.search(r"def wordId \(x : Nat\) : Nat := \((0x[0-9a-fA-F]+) >>> \(8 \* \(x % 467\)\)\) % 256", src)
    mc = re.search(r"def charge8 \(x i : Nat\) : Nat := \((0x[0-9a-fA-F]+) >>> \(8 \* \(10 \* wordId x \+ i\)\)\) % 256", src)
    mx = re.search(r"def cross8 \(x y : Nat\) : Bool := \(\((0x[0-9a-fA-F]+) >>> \(77 \* wordId x \+ wordId y\)\) % 2 == 1\)", src)
    need(all(m is not None for m in (mw, mi, mc, mx)), "could not parse ForkNumbers.lean tables")
    words8 = ast.literal_eval(mw.group(1))
    return words8, int(mi.group(1), 16), int(mc.group(1), 16), int(mx.group(1), 16)


def canonical_word_tuple(w: tuple[int, ...]) -> tuple[int, ...]:
    mp: dict[int, int] = {}
    out: list[int] = []
    for c in w:
        if c not in mp:
            mp[c] = len(mp)
        out.append(mp[c])
    return tuple(out)


def enum_centred_catalogue() -> tuple[set[tuple[int, ...]], set[tuple[tuple[int, ...], tuple[int, ...]]], list[int]]:
    language: set[tuple[int, ...]] = set()
    relation: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    scanned = [0, 0]

    def dfs(cur: int, word: tuple[int, ...], phase: int | None, edges: frozenset[tuple[int, int]], reach: dict[int, set[int]]) -> None:
        if phase is None:
            language.add(word)
        else:
            relation.add((word[:phase + 1], canonical_word_tuple(word[phase:])))
        scanned[1 if phase is not None else 0] += 1
        max_slot = len(set(word))
        for c in range(max_slot + 1):
            nxt = cur ^ (1 << c)
            key = (cur, nxt) if cur < nxt else (nxt, cur)
            if key in edges:
                continue
            branch = reach.copy()
            prune = False
            for x, y in ((cur, nxt), (nxt, cur)):
                dest = reach.get(y, {1 << y}).copy()
                for mask in reach.get(x, {1 << x}):
                    if (mask >> y) & 1:
                        continue
                    new_m = mask | (1 << y)
                    if new_m.bit_count() >= 7:
                        prune = True
                        break
                    dest.add(new_m)
                if prune:
                    break
                branch[y] = dest
            if prune:
                continue
            w2 = word + (c,)
            es2 = edges | {key}
            dfs(nxt, w2, phase, es2, branch)
            if phase is None:
                dfs(cur, w2, len(word), es2, branch)

    dfs(0, (), None, frozenset(), {})
    return language, relation, scanned


def verify_centred_charge_table(
    words_list: list[list[int]],
    word_id_hex: int,
    charge_hex: int,
    cross_hex: int,
    dp_language: set[tuple[int, ...]],
    dp_relation: set[tuple[tuple[int, ...], tuple[int, ...]]],
    budget_top: int = 255,
    pair_floor: int = 64,
) -> tuple[int, int, int, int, int]:
    def word_id(x: int) -> int:
        return (word_id_hex >> (8 * (x % 467))) & 0xFF

    def charge8(x: int, i: int) -> int:
        return (charge_hex >> (8 * (10 * word_id(x) + i))) & 0xFF

    def cross8(x: int, y: int) -> bool:
        return ((cross_hex >> (77 * word_id(x) + word_id(y))) & 1) == 1

    lean_lang = {tuple(w) for w in words_list}
    need(lean_lang == dp_language, "ForkNumbers words8 differs from independent centred-word DP language")

    # Verify cross8 covers every realizable DP centred-trace pair
    for lhs_w, rhs_w in dp_relation:
        need(cross8(fork_sig(list(lhs_w)), fork_sig(list(rhs_w))),
             "cross8 bitset misses a realizable DP centred-trace pair")

    ports: list[tuple[int, int, int]] = []
    max_word_cost = 0
    for w in words_list:
        need(len(w) <= 9, f"word length > 9: {w}")
        sw = fork_sig(w)
        prices = [charge8(sw, i) for i in range(len(w))]
        s = sum(prices)
        if s > max_word_cost:
            max_word_cost = s
        need(s <= budget_top, f"word overspend {s} > {budget_top} on {w}")
        for i, val in enumerate(prices):
            ports.append((fork_sig(w[:i + 1]), fork_sig(w[i:]), val))

    # Pre-group by (lhs, rhs) or check all ordered port pairs cleanly via cross8
    compat_pairs = 0
    tight_pairs = 0
    min_pair = 10 ** 9
    # Cache cross8 on distinct signatures (at most 77 x 77)
    sigs = sorted({p[0] for p in ports} | {p[1] for p in ports})
    wid_map = {s: word_id(s) for s in sigs}
    cross_ok = {
        (a, b): (((cross_hex >> (77 * wid_map[a] + wid_map[b])) & 1) == 1)
        for a in sigs for b in sigs
    }
    for la, ra, va in ports:
        for lb, rb, vb in ports:
            if cross_ok[(la, rb)] and cross_ok[(lb, ra)]:
                compat_pairs += 1
                tot = va + vb
                if tot < min_pair:
                    min_pair = tot
                if tot == pair_floor:
                    tight_pairs += 1
                need(tot >= pair_floor, f"port pair undercharge {tot} < {pair_floor}")
    return len(ports), compat_pairs, tight_pairs, min_pair, max_word_cost


def verify_farkas_exact(step_a: int, budget_top: int, d_min: int, y0: int, y1: int) -> bool:
    """Exact integer Farkas refutation of (step_a * d <= budget_top, -d <= -d_min)."""
    if y0 < 0 or y1 < 0:
        return False
    if y0 * step_a + y1 * (-1) != 0:
        return False
    return (y0 * budget_top + y1 * (-d_min)) < 0


def enum_bipartite_trails(L: int, require_k23_free: bool = True) -> list[list[int]]:
    valid: list[list[int]] = []

    def dfs(verts: list[int], edges: set[tuple[int, int]]) -> None:
        t = len(verts) - 1
        if t == L:
            if require_k23_free:
                adj: dict[int, set[int]] = {}
                for u, w in edges:
                    adj.setdefault(u, set()).add(w)
                    adj.setdefault(w, set()).add(u)
                for par in (0, 1):
                    side = [u for u in adj if u % 2 == par]
                    for i in range(len(side)):
                        for j in range(i + 1, len(side)):
                            if len(adj[side[i]] & adj[side[j]]) >= 3:
                                return
            valid.append(verts[:])
            return
        cur = verts[-1]
        par = (t + 1) % 2
        existing = sorted({u for u in verts if u % 2 == par})
        fresh = max(existing) + 2 if existing else par
        for nxt in existing + [fresh]:
            e = (cur, nxt) if cur < nxt else (nxt, cur)
            if e in edges:
                continue
            if t + 1 >= 5 and len(set(verts[t + 1 - 5:] + [nxt])) == 6:
                continue
            verts.append(nxt)
            edges.add(e)
            dfs(verts, edges)
            edges.remove(e)
            verts.pop()

    dfs([0], set())
    return valid


def has_inc_6_path_undir(edge_times: dict[tuple[int, int], int]) -> bool:
    adj: dict[int, list[tuple[int, int]]] = {}
    for (u, w), t in edge_times.items():
        adj.setdefault(u, []).append((t, w))
        adj.setdefault(w, []).append((t, u))

    def go(u: int, lt: int, seen: set[int], length: int) -> bool:
        if length == 6:
            return True
        for t, w in adj.get(u, ()):
            if t > lt and w not in seen:
                seen.add(w)
                if go(w, t, seen, length + 1):
                    return True
                seen.remove(w)
        return False

    return any(go(u, -1, {u}, 0) for u in adj)


def enum_qinf_trails_no_6path() -> tuple[list[dict], int]:
    trails9: list[tuple[list[int], list[int]]] = []
    trails10 = 0

    def dfs(verts: list[int], edges: dict[tuple[int, int], int], dirs: list[int], max_d: int) -> None:
        nonlocal trails10
        L = len(dirs)
        if L == 9:
            trails9.append((dirs[:], verts[:]))
        if L == 10:
            trails10 += 1
            return
        cur = verts[-1]
        for d in range(max_d + 2):
            nxt = cur ^ (1 << d)
            e = (cur, nxt) if cur < nxt else (nxt, cur)
            if e in edges:
                continue
            edges[e] = L
            if L + 1 < 6 or not has_inc_6_path_undir(edges):
                verts.append(nxt)
                dirs.append(d)
                dfs(verts, edges, dirs, max(max_d, d))
                dirs.pop()
                verts.pop()
            del edges[e]

    dfs([0], {}, [], -1)
    summary9 = []
    for dirs, verts in trails9:
        s = next(j for j in range(1, 10) if verts[j] in verts[:j])
        et_base = {(min(verts[t], verts[t + 1]), max(verts[t], verts[t + 1])): t for t in range(s)}
        u_pos = verts[s - 1]
        md = max(dirs[:s])
        max_surv = [0]

        def dfs_fut(u: int, t: int, et: dict[tuple[int, int], int], maxd: int, depth: int) -> None:
            if depth > max_surv[0]:
                max_surv[0] = depth
            if depth == 4:
                return
            for d in range(maxd + 2):
                w = u ^ (1 << d)
                e = (u, w) if u < w else (w, u)
                if e in et:
                    continue
                et[e] = t
                if not has_inc_6_path_undir(et):
                    dfs_fut(w, t + 1, et, max(maxd, d), depth + 1)
                del et[e]

        dfs_fut(u_pos, s, dict(et_base), md, 0)
        summary9.append({"dirs": dirs, "first_repeat": s, "max_surv_future": max_surv[0]})
    return summary9, trails10


def parse_q9cert_from_lean(src: str):
    m = re.search(r"def q9CertData : Q9Cert :=\s*\n\s*(.+?)\n\n/--", src, re.S)
    need(m is not None, "could not locate q9CertData in ZeroSlackQ9.lean")
    tokens = re.findall(r"L9|K|B|\d+|\[|\]|\(|\)|,", m.group(1).strip())
    pos = [0]

    def peek():
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def consume(expected=None):
        tok = tokens[pos[0]]
        if expected is not None:
            need(tok == expected, f"q9CertData parse error: expected {expected}, got {tok}")
        pos[0] += 1
        return tok

    def parse_nat_list():
        consume("[")
        items = []
        if peek() != "]":
            items.append(int(consume()))
            while peek() == ",":
                consume(",")
                items.append(int(consume()))
        consume("]")
        return items

    def parse_branch_list():
        consume("[")
        items = []
        if peek() != "]":
            while True:
                consume("(")
                c = int(consume())
                consume(",")
                ch = parse_cert()
                consume(")")
                items.append((c, ch))
                if peek() == ",":
                    consume(",")
                else:
                    break
        consume("]")
        return items

    def parse_cert():
        if peek() == "(":
            consume("(")
            res = parse_cert()
            consume(")")
            return res
        tag = consume()
        if tag == "K":
            return ("K", parse_nat_list(), parse_nat_list())
        if tag == "B":
            return ("B", parse_branch_list())
        if tag == "L9":
            return ("L9", int(consume()), int(consume()), parse_cert(), parse_branch_list())
        raise Failed(f"unexpected Q9Cert tag: {tag}")

    tree = parse_cert()
    need(pos[0] == len(tokens), "unparsed trailing tokens in q9CertData")
    return tree


def count_q9cert_detail(node, in_fut: bool = False) -> dict[str, int]:
    c = {"main_K": 0, "main_B": 0, "main_L9": 0, "fut_K": 0, "fut_B": 0}
    tag = node[0]
    if tag == "K":
        c["fut_K" if in_fut else "main_K"] += 1
    elif tag == "B":
        c["fut_B" if in_fut else "main_B"] += 1
        for _, ch in node[1]:
            sub = count_q9cert_detail(ch, in_fut)
            for k in c:
                c[k] += sub[k]
    elif tag == "L9":
        need(not in_fut, "nested L9 inside future subtree")
        c["main_L9"] += 1
        sub_f = count_q9cert_detail(node[3], True)
        for k in c:
            c[k] += sub_f[k]
        for _, ch in node[4]:
            sub_e = count_q9cert_detail(ch, False)
            for k in c:
                c[k] += sub_e[k]
    return c


def py_edge_used(edges, u: int, w: int) -> bool:
    return any((a == u and b == w) or (a == w and b == u) for a, b in edges)


def py_check_edge_match(edges, t: int, u: int, w: int) -> bool:
    if t < 0 or t >= len(edges):
        return False
    a, b = edges[t]
    return (a == u and b == w) or (a == w and b == u)


def py_check_kill(num_slots: int, edges, vs: list[int], ts: list[int]) -> bool:
    if len(vs) != 7 or len(ts) != 6:
        return False
    bound = 1 << num_slots
    if any(x >= bound for x in vs) or len(set(vs)) != 7:
        return False
    if any(not (ts[i] < ts[i + 1]) for i in range(5)) or not (ts[5] < len(edges)):
        return False
    return all(py_check_edge_match(edges, ts[i], vs[i], vs[i + 1]) for i in range(6))


def py_check_fut(fuel: int, cur: int, num_slots: int, edges, cert) -> bool:
    if fuel == 0:
        return False
    if cert[0] == "K":
        return py_check_kill(num_slots, edges, cert[1], cert[2])
    if cert[0] == "B":
        cmap = dict(cert[1])
        for c in range(num_slots + 1):
            nxt = cur ^ (1 << c)
            if py_edge_used(edges, cur, nxt):
                continue
            if c not in cmap:
                return False
            ns2 = num_slots + 1 if c == num_slots else num_slots
            if not py_check_fut(fuel - 1, nxt, ns2, edges + [(cur, nxt)], cmap[c]):
                return False
        return True
    return False


def py_check_main(fuel: int, verts: list[int], num_slots: int, edges, cert) -> bool:
    if fuel == 0:
        return False
    if cert[0] == "K":
        return py_check_kill(num_slots, edges, cert[1], cert[2])
    cur = verts[-1]
    if cert[0] == "L9":
        _, s, ns_pref, fut, ext = cert
        if len(edges) != 9 or len(verts) != 10 or s not in (5, 6) or ns_pref > num_slots:
            return False
        b_pref = 1 << ns_pref
        if any(m >= b_pref for m in verts[:s + 1]):
            return False
        if any(a >= b_pref or b >= b_pref for a, b in edges[:s]):
            return False
        if len(set(verts[:s])) != s or verts[s] not in verts[:s]:
            return False
        if not py_check_edge_match(edges, s - 1, verts[s - 1], verts[s]):
            return False
        if not py_check_fut(4, verts[s - 1], ns_pref, edges[:s], fut):
            return False
        emap = dict(ext)
        for c in range(num_slots + 1):
            nxt = cur ^ (1 << c)
            if py_edge_used(edges, cur, nxt):
                continue
            if c not in emap:
                return False
            ns2 = num_slots + 1 if c == num_slots else num_slots
            if not py_check_main(fuel - 1, verts + [nxt], ns2, edges + [(cur, nxt)], emap[c]):
                return False
        return True
    if cert[0] == "B":
        if len(edges) >= 9:
            return False
        cmap = dict(cert[1])
        for c in range(num_slots + 1):
            nxt = cur ^ (1 << c)
            if py_edge_used(edges, cur, nxt):
                continue
            if c not in cmap:
                return False
            ns2 = num_slots + 1 if c == num_slots else num_slots
            if not py_check_main(fuel - 1, verts + [nxt], ns2, edges + [(cur, nxt)], cmap[c]):
                return False
        return True
    return False


def state_q4(x: int) -> int:
    return ((x & 1) ^ ((x >> 2) & 1)) + 2 * (((x >> 1) & 1) ^ ((x >> 3) & 1))


def check_q4_table(tbl: dict[tuple[int, int], int]) -> tuple[bool, bool, int]:
    def rho(u: int, w: int) -> int:
        xr = u ^ w
        for d in range(4):
            if xr == (1 << d):
                return tbl[(d, state_q4(u))]
        raise Failed("non-edge in Q_4")

    symmetric, proper = True, True
    for u in range(16):
        vals = []
        for d in range(4):
            w = u ^ (1 << d)
            if rho(u, w) != rho(w, u):
                symmetric = False
            vals.append(rho(u, w))
        if len(set(vals)) != 4:
            proper = False

    max_len = [0]

    def dfs(u: int, lr: int, seen: set[int], length: int) -> None:
        if length > max_len[0]:
            max_len[0] = length
        for d in range(4):
            w = u ^ (1 << d)
            r = rho(u, w)
            if r > lr and w not in seen:
                seen.add(w)
                dfs(w, r, seen, length + 1)
                seen.remove(w)

    for s in range(16):
        dfs(s, -1, {s}, 0)
    return symmetric, proper, max_len[0]


def flower_edges(m: int) -> tuple[list[int], dict[int, set[int]]]:
    adj: dict[int, set[int]] = {}
    walk = [0]
    for j in range(m):
        a = 1 << (2 * j)
        b = 1 << (2 * j + 1)
        for u, w in ((0, a), (a, a + b), (a + b, b), (b, 0)):
            adj.setdefault(u, set()).add(w)
            adj.setdefault(w, set()).add(u)
        walk.extend([a, a + b, b, 0])
    return walk, adj


def walk_step_keys(walk: list[int]) -> list[tuple[int, int]]:
    return [(min(walk[i], walk[i + 1]), max(walk[i], walk[i + 1])) for i in range(len(walk) - 1)]


def max_simple_path_len(adj: dict[int, set[int]]) -> int:
    best = [0]

    def dfs(u: int, seen: set[int], length: int) -> None:
        if length > best[0]:
            best[0] = length
        for w in adj.get(u, ()):
            if w not in seen:
                seen.add(w)
                dfs(w, seen, length + 1)
                seen.remove(w)

    for s in sorted(adj):
        dfs(s, {s}, 0)
    return best[0]


def check_class_ordering_barrier(a: int, b: int, seed: int) -> int:
    classes = (
        [("WX", i) for i in range(a)]
        + [("ZY", i) for i in range(a)]
        + [("WZ", j) for j in range(b)]
        + [("XY", j) for j in range(b)]
    )
    st = seed
    for idx in range(len(classes) - 1, 0, -1):
        st = (1103515245 * st + 12345) & 0x7FFFFFFF
        j = st % (idx + 1)
        classes[idx], classes[j] = classes[j], classes[idx]
    rk = {c: pos for pos, c in enumerate(classes)}
    if a > b:
        dirs = [i for _, i in sorted([("WX", i) for i in range(a)], key=lambda c: rk[c])]
        w0 = 0
    elif b > a:
        dirs = [a + j for _, j in sorted([("WZ", j) for j in range(b)], key=lambda c: rk[c])]
        w0 = 0
    else:
        side, idx0 = classes[0]
        if side in ("WX", "ZY"):
            w0 = 0 if side == "WX" else (1 << a)
            w1 = w0 ^ (1 << idx0)
            s2 = "XY" if ((w1 % (1 << a)).bit_count() % 2) == 1 else "WZ"
            dirs = [idx0] + [a + j for _, j in sorted([(s2, j) for j in range(b)], key=lambda c: rk[c])]
        else:
            w0 = 0 if side == "WZ" else 1
            w1 = w0 ^ (1 << (a + idx0))
            s2 = "ZY" if ((w1 // (1 << a)).bit_count() % 2) == 1 else "WX"
            dirs = [a + idx0] + [i for _, i in sorted([(s2, i) for i in range(a)], key=lambda c: rk[c])]
    verts = [w0]
    cranks = []
    cur = w0
    for d in dirs:
        if d < a:
            cr = rk[("ZY" if ((cur // (1 << a)).bit_count() % 2) == 1 else "WX", d)]
        else:
            cr = rk[("XY" if ((cur % (1 << a)).bit_count() % 2) == 1 else "WZ", d - a)]
        cranks.append(cr)
        cur ^= 1 << d
        verts.append(cur)
    need(len(set(verts)) == len(verts), "barrier path repeated vertex")
    need(all(cranks[i] < cranks[i + 1] for i in range(len(cranks) - 1)), "barrier ranks not strictly increasing")
    need(len(dirs) >= (a + b) // 2 + 1, "barrier path shorter than floor((a+b)/2)+1")
    return len(dirs)


def check_exact_math(v: FileView) -> tuple[dict, tuple]:
    exp = v.read_json("expected_output.json")

    pairs = verify_hart_superadd(64)
    need(pairs == exp["hart_superadd_0_to_64"]["pairs_checked"] == 4225, "Hart pairs mismatch")
    need([harper_zeta(k) for k in range(13)] == exp["hart_superadd_0_to_64"]["zeta_0_to_12"], "zeta table mismatch")
    need([2 * harper_zeta(k) - (k - 1) for k in range(1, 13)] == exp["hart_superadd_0_to_64"]["rhs_2zeta_sub_k_minus_1_k1_to_12"],
         "Harper-Hart RHS table mismatch")

    le_rows = verify_last_edge_arithmetic()
    need(le_rows == exp["last_edge_thresholds_k3_to_10"], "LastEdge threshold table mismatch")

    table = build_altitude_table_d0_22()
    need(table == exp["altitude_table_d0_to_22"], "altitude table d=0..22 mismatch")

    # Centred-word DP + direct ForkNumbers.lean port-charge replay + exact Farkas elimination
    dp_lang, dp_rel, scanned = enum_centred_catalogue()
    need(scanned == [77, 907] and len(dp_lang) == 77 and len(dp_rel) == 538,
         f"centred-word DP profile mismatch: scanned={scanned}, rel={len(dp_rel)}")
    fn_src = v.read_text("lean/HypercubeAltitude/ForkNumbers.lean")
    words8, wid_hex, chg_hex, crs_hex = parse_fork_numbers_from_lean(fn_src)
    n_ports, n_compat, n_tight, min_pair, max_word = verify_centred_charge_table(
        words8, wid_hex, chg_hex, crs_hex, dp_lang, dp_rel, budget_top=255, pair_floor=64
    )
    cc = exp["centred_charge_q8"]
    need((n_ports, n_compat, n_tight, min_pair, max_word) == (500, 77972, 6897, 64, 255),
         f"centred charge profile mismatch: {(n_ports, n_compat, n_tight, min_pair, max_word)}")
    need((n_ports, n_compat, n_tight, min_pair, max_word)
         == (cc["ports"], cc["compatible_ordered_pairs"], cc["tight_pairs_at_64"], cc["min_compatible_pair_charge"], cc["max_word_charge"]),
         "centred_charge_q8 expected_output mismatch")
    need(verify_farkas_exact(32, 255, 8, 1, 32) is True, "exact Farkas elimination of 32d <= 255 at d >= 8 failed")

    bip5 = enum_bipartite_trails(5, True)
    bip6 = enum_bipartite_trails(6, True)
    bip7 = enum_bipartite_trails(7, True)
    need(len(bip5) == exp["bipartite_k23free_trail_rigidity"]["L5_count"] == 2, "L5 count mismatch")
    need(len(bip6) == exp["bipartite_k23free_trail_rigidity"]["L6_count"] == 1
         and bip6[0] == exp["bipartite_k23free_trail_rigidity"]["L6_unique_pattern"], "L6 rigidity mismatch")
    need(len(bip7) == exp["bipartite_k23free_trail_rigidity"]["L7_count"] == 0, "L7 count mismatch")

    q9_trails9, q9_trails10 = enum_qinf_trails_no_6path()
    need(len(q9_trails9) == exp["qinf_6path_free_trails"]["L9_count"] == 10 and q9_trails10 == 0,
         "Q_inf trail counts mismatch")
    need(q9_trails9 == exp["qinf_6path_free_trails"]["trails_len9"], "Q_inf 10 trails mismatch")

    q9_src = v.read_text("lean/HypercubeAltitude/ZeroSlackQ9.lean")
    q9_tree = parse_q9cert_from_lean(q9_src)
    cd = count_q9cert_detail(q9_tree)
    tot_nodes = cd["main_K"] + cd["main_B"] + cd["main_L9"] + cd["fut_K"] + cd["fut_B"]
    main_nodes = cd["main_K"] + cd["main_B"] + cd["main_L9"]
    fut_nodes = cd["fut_K"] + cd["fut_B"]
    tot_kills = cd["main_K"] + cd["fut_K"]
    need((tot_nodes, main_nodes, fut_nodes, tot_kills, cd["main_K"], cd["main_B"], cd["main_L9"], cd["fut_K"], cd["fut_B"])
         == (310, 258, 52, 216, 181, 67, 10, 35, 17), f"q9CertData AST count mismatch: {cd}")
    need(tot_nodes == exp["q9cert_ast"]["total_nodes"] and tot_kills == exp["q9cert_ast"]["total_kill_leaves"],
         "q9CertData expected_output mismatch")
    need(py_check_main(12, [0], 0, [], q9_tree) is True, "Python mirror verification of q9CertData failed")

    q4_symm, q4_prop, q4_mp = check_q4_table(Q4_TABLE)
    need((q4_symm, q4_prop, q4_mp) == (True, True, 3) and q4_mp == exp["q4_witness_ordering"]["max_inc_path"],
         "Q_4 witness ordering check failed")

    fl_got = []
    for m in range(1, 7):
        walk, adj = flower_edges(m)
        sk = walk_step_keys(walk)
        need(len(sk) == 4 * m and len(set(sk)) == 4 * m, f"flower stepKeys not nodup at m={m}")
        mp = max_simple_path_len(adj)
        fl_got.append({
            "m": m,
            "walk_vertices": len(walk),
            "trail_edges": 4 * m,
            "distinct_unoriented_edges": len(set(sk)),
            "initial_ranks": [0, 4 * m - 1],
            "max_simple_path_initial_segment": mp,
        })
    need(fl_got == exp["ordered_flower_m1_to_6"], "ordered flower barrier checks mismatch")

    cb_got = []
    for a, b in ((2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 4), (5, 5)):
        lens = [check_class_ordering_barrier(a, b, seed) for seed in range(1, 9)]
        cb_got.append({"a": a, "b": b, "guaranteed_lb": (a + b) // 2 + 1, "min_witness_len": min(lens)})
    need(cb_got == exp["class_ordering_barrier_checks"], "class ordering barrier checks mismatch")

    summary = {
        "hart_pairs_verified": pairs,
        "last_edge_cases_verified": len(le_rows),
        "altitude_table_rows": len(table),
        "centred_charge_profile": [n_ports, n_compat, n_tight, min_pair, max_word],
        "centred_dp_scanned": scanned,
        "centred_relation_pairs": len(dp_rel),
        "bipartite_L5_L6_L7": [len(bip5), len(bip6), len(bip7)],
        "q9_cert_nodes_kills_L9": [tot_nodes, tot_kills, cd["main_L9"]],
        "q4_max_inc_path": q4_mp,
        "ordered_flower_m_verified": 6,
        "class_barrier_pairs_verified": len(cb_got),
    }
    return summary, (words8, wid_hex, chg_hex, crs_hex, dp_lang, dp_rel, q9_tree)


# ---------------------------------------------------------------------------
# 4. 38 Offline Fail-Closed Controls (22 Repository/Hygiene + 16 Combinatorial)
# ---------------------------------------------------------------------------

def run_in_memory_controls(base: FileView, cached_math: tuple) -> tuple[list[str], dict[str, int]]:
    words8, wid_hex, chg_hex, crs_hex, dp_lang, dp_rel, q9_tree = cached_math
    repo_refused: list[str] = []
    comb_refused: list[str] = []

    def must_refuse(name: str, fn, overrides: dict[str, bytes | None], want_exc: type[Exception] = Failed) -> None:
        v = FileView(base.root, overrides)
        try:
            fn(v)
        except want_exc:
            repo_refused.append(name)
            return
        except Exception as exc:
            raise Failed(f"control {name} raised {type(exc).__name__} instead of {want_exc.__name__}: {exc}") from exc
        raise Failed(f"NEGATIVE CONTROL MISSED: {name} was accepted")

    def mutate_text(rel: str, fn) -> dict[str, bytes]:
        old = base.read_text(rel)
        new = fn(old)
        need(new != old, f"control did not mutate {rel}")
        return {rel: new.encode("utf-8")}

    def mutate_json(rel: str, fn) -> dict[str, bytes]:
        obj = base.read_json(rel)
        fn(obj)
        return {rel: (json.dumps(obj, indent=1) + "\n").encode("utf-8")}

    # 1-4: SHA256SUMS integrity controls (missing file -> Missing exit 2; rest -> Failed exit 1)
    must_refuse("sha256sums_missing_file", check_sha256sums, {"LICENSE": None}, Missing)
    must_refuse("sha256sums_corrupted_byte", check_sha256sums, {"LICENSE": base.read_bytes("LICENSE") + b"X"})
    must_refuse("sha256sums_unhashed_stray", check_sha256sums, {"stray_unhashed.txt": b"extra\n"})
    must_refuse("sha256sums_malformed_line", check_sha256sums, {"SHA256SUMS": b"badhash  LICENSE\n" + base.read_bytes("SHA256SUMS")})

    # 5-15: Static Lean hygiene, set_option boundary, umbrella import, Audit.lean parity & provenance controls
    must_refuse("lean_sorry_injected", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/ExactQ8.lean", lambda s: s + "\ntheorem bad : False := by sorry\n"))
    must_refuse("lean_custom_axiom", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/LastEdge.lean", lambda s: s + "\naxiom badAx : False\n"))
    must_refuse("lean_native_decide", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/OrderedFlower.lean", lambda s: s + "\ntheorem badND : true = true := by native_decide\n"))
    must_refuse("lean_by_decide", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/ExactQ8.lean", lambda s: s + "\ntheorem badDec : 1 = 1 := by decide\n"))
    must_refuse("lean_unsafe_set_option", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/ForkData.lean", lambda s: "set_option debug.skipKernelTC true\n" + s))
    must_refuse("lean_set_option_outside_cert", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/Charge.lean", lambda s: "set_option maxHeartbeats 0\n" + s))
    must_refuse("lean_mathlib_import", check_lean_hygiene, mutate_text("lean/HypercubeAltitude/Graph.lean", lambda s: "import Mathlib\n" + s))
    must_refuse("lean_external_pkg_manifest", check_lean_hygiene, mutate_json("lean/lake-manifest.json", lambda d: d["packages"].append({"name": "mathlib"})))
    must_refuse("lean_wrong_toolchain", check_lean_hygiene, {"lean/lean-toolchain": b"leanprover/lean4:v4.36.0\n"})
    must_refuse("lean_audit_missing_theorem", check_lean_hygiene, mutate_text("lean/Audit.lean", lambda s: "\n".join(s.splitlines()[:-1]) + "\n"))
    must_refuse("lean_umbrella_missing_exactq8", check_lean_hygiene, mutate_text("lean/HypercubeAltitude.lean", lambda s: s.replace("import HypercubeAltitude.ExactQ8\n", "")))

    # 16-22: Provenance, receipt, mutant manifest, and expected_output controls
    must_refuse("source_edits_tampered_file", check_source_edits, mutate_text("lean/HypercubeAltitude/ExactQ8.lean", lambda s: s + "\ndef extraCode : Nat := 0\n"))
    must_refuse("receipt_nonstandard_axiom", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["nonstandard_axioms"].append("badAx")))
    must_refuse("receipt_bad_theorem_count", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d.__setitem__("total_theorems", 191)))
    must_refuse("receipt_pending_status", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["replay_of_these_files"].__setitem__("status", "pending")))
    must_refuse("receipt_pre_edit_dual_isa_mismatch", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["pre_edit_dual_isa_runs"][1].__setitem__("cross_isa_digest", "0" * 64)))
    must_refuse("receipt_export_sha_mismatch", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["v2_post_edit_x86_64_multikernel"]["leanexport"].__setitem__("sha256", "0" * 64)))
    must_refuse("mutants_broken_source_anchor", check_mutants_and_receipt, mutate_json("lean_mutants.json", lambda d: d["mutants"][-1].__setitem__("old", "NONEXISTENT_ANCHOR_XYZ")))

    # 23-38: 16 genuine mutated-input combinatorial negative controls
    def check_raises(fn) -> bool:
        try:
            fn()
        except Failed:
            return True
        return False

    bad_q4_1 = dict(Q4_TABLE)
    bad_q4_1[(1, 0)] = bad_q4_1[(1, 2)] = 4
    bad_q4_1[(1, 1)] = bad_q4_1[(1, 3)] = 0
    _, _, bad_mp = check_q4_table(bad_q4_1)

    bad_q4_2 = dict(Q4_TABLE)
    bad_q4_2[(0, 0)] = bad_q4_2[(0, 1)] = 0
    _, bad_prop, _ = check_q4_table(bad_q4_2)

    sub_b = q9_tree[1][0][1][1][0][1]
    bad_tree_drop = ("B", [(0, ("B", [(1, ("B", sub_b[1][1:]))]))])

    def mutate_first_kill(t, mode: str):
        done = [False]

        def rec(node):
            if done[0]:
                return node
            if node[0] == "K":
                done[0] = True
                vs, ts = list(node[1]), list(node[2])
                if mode == "ts":
                    ts[0], ts[1] = ts[1], ts[0]
                elif mode == "dup":
                    vs[6] = vs[0]
                elif mode == "edge":
                    vs[0] = vs[0] ^ 1
                return ("K", vs, ts)
            if node[0] == "B":
                return ("B", [(c, rec(ch)) for c, ch in node[1]])
            if node[0] == "L9":
                return ("L9", node[1], node[2], rec(node[3]), [(c, rec(ch)) for c, ch in node[4]])
            return node

        res = rec(t)
        need(done[0], "failed to mutate kill leaf")
        return res

    walk2, adj2 = flower_edges(2)
    bad_flower_sk = walk_step_keys(walk2 + [8])

    _, adj3 = flower_edges(3)
    adj3[1].add(4)
    adj3[4].add(1)
    chord_mp = max_simple_path_len(adj3)

    _, _, q4_exact_mp = check_q4_table(Q4_TABLE)

    math_neg_checks = [
        ("comb_centred_missing_word", check_raises(lambda: verify_centred_charge_table(words8[:-1], wid_hex, chg_hex, crs_hex, dp_lang, dp_rel))),
        ("comb_centred_undercharge_65", check_raises(lambda: verify_centred_charge_table(words8, wid_hex, chg_hex, crs_hex, dp_lang, dp_rel, budget_top=255, pair_floor=65))),
        ("comb_centred_overspend_254", check_raises(lambda: verify_centred_charge_table(words8, wid_hex, chg_hex, crs_hex, dp_lang, dp_rel, budget_top=254, pair_floor=64))),
        ("comb_farkas_rhs_256_refused", verify_farkas_exact(32, 256, 8, 1, 32) is False),
        ("comb_farkas_d7_not_refuted", verify_farkas_exact(32, 255, 7, 1, 32) is False),
        ("comb_last_edge_popcount1_k4_excluded", (harper_zeta(5) - harper_zeta(4)) == 1 and not ((2 * harper_zeta(4) - 3) + 3 <= (2 * harper_zeta(5) - 4))),
        ("comb_last_edge_popcount1_k8_excluded", (harper_zeta(9) - harper_zeta(8)) == 1 and not ((2 * harper_zeta(8) - 7) + 3 <= (2 * harper_zeta(9) - 8))),
        ("comb_ordered_flower_reversed_dup_edge", len(set(bad_flower_sk)) < len(bad_flower_sk)),
        ("comb_ordered_flower_chord_creates_7path", chord_mp >= 7),
        ("comb_q4_swap_creates_4path", bad_mp >= 4),
        ("comb_q4_merge_breaks_properness", bad_prop is False),
        ("comb_q9cert_missing_child", py_check_main(12, [0], 0, [], bad_tree_drop) is False),
        ("comb_q9cert_bad_timestamp", py_check_main(12, [0], 0, [], mutate_first_kill(q9_tree, "ts")) is False),
        ("comb_q9cert_repeated_vertex", py_check_main(12, [0], 0, [], mutate_first_kill(q9_tree, "dup")) is False),
        ("comb_hart_superadd_plus1_fails", not (harper_zeta(1) + harper_zeta(1) + min(1, 1) + 1 <= harper_zeta(2))),
        ("comb_k23free_dropped_admits_len7", len(enum_bipartite_trails(7, require_k23_free=False)) > 0 and q4_exact_mp < (4 // 2) + 2),
    ]
    for name, ok_refused in math_neg_checks:
        need(ok_refused, f"NEGATIVE CONTROL MISSED: {name} was not rejected")
        comb_refused.append(name)

    all_refused = repo_refused + comb_refused
    need(len(all_refused) >= 32, f"expected >= 32 refused controls, got {len(all_refused)}")
    split = {
        "repository_hygiene_receipt_controls": len(repo_refused),
        "combinatorial_mutated_input_controls": len(comb_refused),
        "total": len(all_refused),
    }
    return all_refused, split


def run_all(root: Path = ROOT, verbose: bool = True) -> dict:
    t0_ns = time.monotonic_ns()
    v = FileView(root)
    listed = check_sha256sums(v)
    se = check_source_edits(v)
    lean = check_lean_hygiene(v)
    mr = check_mutants_and_receipt(v)
    math_res, cached_math = check_exact_math(v)
    refused, control_split = run_in_memory_controls(v, cached_math)
    wall_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    summary = {
        "verdict": "PASS",
        "sha256sums_files": len(listed),
        "source_edits": se,
        "lean": lean,
        "receipt_and_mutants": mr,
        "exact_math": math_res,
        "offline_controls_refused": len(refused),
        "offline_controls_split": control_split,
        "refused_controls": refused,
        "wall_ms": wall_ms,
    }
    if verbose:
        print(
            f"PASS verify_all.py: {len(listed)} hashed files, "
            f"{lean['public_theorems']} public Lean theorems (152+11+29; {lean['total_named_declarations']} named decls), "
            f"{mr['paired_twins']} paired proofs / {mr['total_mutants']} mutants validated, "
            f"Dual-ISA pre-edit + x86_64 nanoda ({mr['nanoda_declarations']} decls) verified, "
            f"{len(refused)}/{len(refused)} offline controls refused "
            f"({control_split['repository_hygiene_receipt_controls']} repo/hygiene + {control_split['combinatorial_mutated_input_controls']} combinatorial) "
            f"in {wall_ms} ms",
            flush=True,
        )
    return summary


class _StrictParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        hint = ""
        if any(flag in sys.argv[1:] for flag in ("--with-lean", "--toolchain")):
            hint = "\nHint: for Lean 4.37.0 builds and mutant checks, run: python3 -I -B verify.py --with-lean [--toolchain DIR]"
        self.print_usage(sys.stderr)
        self.exit(2, f"{self.prog}: error: {message}{hint}\n")


def main() -> int:
    ap = _StrictParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", metavar="FILE", type=Path, help="optional JSON report output path")
    args = ap.parse_args()
    if args.out is not None and not args.out.expanduser().resolve().parent.is_dir():
        print(f"ERROR: --out parent directory does not exist: {args.out.parent}", file=sys.stderr)
        return 2
    try:
        summary = run_all(ROOT, verbose=True)
        if args.out is not None:
            args.out.expanduser().resolve().write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
        print("VERDICT: PASS", flush=True)
        return 0
    except Missing as exc:
        print(f"MISSING: {exc}", file=sys.stderr)
        return 2
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
