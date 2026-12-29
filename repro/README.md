# Exact Altitude of the Six-Dimensional Hypercube, Zero-Slack Pedestrian Breaking for Q_9, and Structural Barriers in Pure-Init Lean 4

Version `1.0.0` (2026-12-29, Apache-2.0, Copyright 2026 Keven Crick).
Version DOI: `10.5281/zenodo.25772110` | Concept DOI: `10.5281/zenodo.25772109`
Repository: `https://github.com/Keven-Crick/hypercube-altitude-exact-q6-and-q9-bounds`

Reproducibility repository for **hypercube-altitude-exact-q6-and-q9-bounds**. Contains a zero-dependency pure-`Init` Lean `4.37.0` proof package (`lean/`, `HypercubeAltitude`, `152` public theorems and `293` total named declarations across `8` library modules plus root umbrella and `Audit.lean`), `20` genuine fail-closed semantic and proof-module Lean mutants (`lean_mutants.json`), complete Dual-ISA pre-scrub and `x86_64` post-comment-scrub (`leanexport`, Rust `nanoda`, and `verify.py --with-lean`) receipts (`lean_verification_receipt.json`), exact provenance (`source_edits.json`), and read-only offline verifiers (`verify_all.py` and `verify.py`).

## Contribution Classification and Compounding Leverage

Following a four-category contribution classification (*Original Discovery*, *Formalization*, *Independent Verification*, *Rediscovery + Extension*), with a dated bounded public literature check on 2026-12-29 (arXiv, Crossref, Zenodo, GitHub; paywalled venues not exhaustively audited):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Theorem 1: `f(G) >= 5` for every nonempty 6-regular `K_{2,3}`-free bipartite graph `G`, hence exact `f(Q_6) = 5` (`bipartite_k23free_6reg_altitude_ge_5`, `altitude_q6_exact`) | **Original Discovery**, **Formalization** | Settles the `Q_6` half of Section 6 Open Problem 2 of Kulamarva (`arXiv:2612.43876v1`, 27 Dec 2026); `f(Q_7) in {5, 6}` remains open. Pure conceptual proof with zero external certificates. |
| Theorem 2: Zero-slack pedestrian breaking `f(Q_9) >= 6` and `6 <= f(Q_9) <= 7` (`q9Cert_valid`, `cube_trail_q9_properties`, `altitude_q9_ge_6`, `altitude_q9_bracket`) | **Original Discovery**, **Formalization** | Breaks the second zero-slack Harper-Hart boundary (`2*zeta_6 - 5 = 9`), tightening `Q_9` from Kulamarva Table 1 `[4, 7]` and from the derived De Silva Lemma 3 + Harper `[5, 7]` baseline to `[6, 7]`. The `310`-node pure-data tree `q9CertData` (`258` main + `52` future, `216` kill leaves, `10` `L9` trails) is verified inside the Lean kernel by `rfl` with pure-`Init` soundness; the Python DFS generator sits outside the TCB. |
| Theorem 3: Exact Hart superadditivity, Harper-Lindsey-Hart upper bound, enhanced double-blocking pedestrian inequality, and exact discrete bounds `f(Q_13) >= 7`, `f(Q_18) >= 8`, `f(Q_19) >= 9`, `f(Q_22) >= 10` (`hart_superadd`, `harper_edge_isoperimetric`, `pedestrian_double_blocked_ineq`, `altitude_qd_harper_lb`) | **Rediscovery + Extension**, **Formalization** | Extends the swap-unless-blocked pedestrian method of Lavrov and Loh (2016, `arXiv:1403.0948v1`; crediting Friedgut/Winkler) and De Silva, Molla, Pfender, Retter, and Tait (2016, EJC 23(2) #P2.15, Lemma 3) with the exact `+ 2 * B_2` double-blocking bonus, paired with separate formalizations of Harper (1964), Lindsey (1964), and Hart (1976). Scope boundary: `harper_edge_isoperimetric` proves the upper inequality `e(S) <= zeta(card(S))` only (initial-segment attainment is an informal corollary). |
| Theorem 4: Cartesian-product subadditivity `f(G box H) <= f(G) + f(H)`, `f(Q_4) = 3`, `f(Q_d) <= ceil(3d/4)`, and exact small values `f(Q_0)..f(Q_6)` (`altitude_cartesian_subadd`, `checkQ4SymmProp_valid`, `checkQ4NoPath4_valid`, `altitude_q4_le_3`, `altitude_qd_le_three_quarters`, `altitude_q0_exact`..`altitude_q6_exact`) | **Formalization**, **Independent Verification** | Mechanizes Kulamarva (`arXiv:2612.43876v1`) Theorem 3(a)/(b), Theorem 4 (`G box H`), Lemma 18, Corollary 19, Theorem 5 (`ceil(3d/4)` and `Q_5 = 4`), and Theorem 15 (`Q_4 = 3`) in pure-`Init` Lean 4.37.0. |
| Theorem 5: Two sharp structural barriers: 4-cycle flower single-trail wall `T_inc(7) = inf` (`flowerWalkNat`, `isFlowerEdge`, `flower_no_simple_7path`, `single_trail_wall_k7`) and 2-part class-ordering linear floor `>= floor((a+b)/2) + 1` (`class_ordering_linear_barrier`) | **Original Discovery**, **Formalization** | Explains why this single-trail length-cap argument does not settle `Q_12` (`k = 7`, `2*zeta_7 - 6 = 12`) and why no 2-part class ordering `O(A, B, <)` can reach `<= d/2` or `o(d)` (unrestricted `Theta(d)` vs. `o(d)` growth in Section 6 Open Problem 1 stays open). Scope boundary: `single_trail_wall_k7` formalizes walk length, vertex range, cube/flower steps, and the `<= 7`-vertex cap on `isFlowerEdge m`; pairwise edge distinctness and ordering extension to `Q_{2m}` are 2-line informal steps outside that signature. |

**Compounding leverage:** (1) `Graph`, `Hypercube`, and `Harper` provide a standalone zero-dependency pure-`Init` Lean 4 library for finite simple graphs, hypercube bit-flip geometry, and exact Harper-Lindsey-Hart isoperimetric bounds; (2) `Pedestrian` provides reusable Graham-Kleitman runner and swap-unless-blocked pedestrian invariants with exact prefix coupling and the `+ 2 * B_2` double-blocking bonus; (3) `ZeroSlackQ9` demonstrates a compact `310`-node kernel-`rfl` DFS certificate architecture over canonical direction slots (`evalMask`) transferable to higher-dimensional cube trail problems; and (4) `Barriers` provides sharp negative templates delineating single-trail walls and 2-part quotient orderings.

## Hypercube Altitude Bounds (`d = 0..22`)

Kulamarva (`arXiv:2612.43876v1`) Table 1 groups all `6 <= d <= 16` into `4 <= f(Q_d) <= ceil(3d/4)` (so Table 1 gives `[4, 7]` at `Q_9` and `[4, 8]` at `Q_10`), while combining De Silva et al. (2016) Lemma 3 with exact Harper-Lindsey-Hart `zeta_k` yields the intermediate discrete staircase `2*zeta_k - (k - 1) < d`:

| `d` | Kulamarva Table 1 | De Silva Lem. 3 + Harper `zeta_k` | This Work (`HypercubeAltitude`) | Status |
|---:|---|---|---|---|
| `0..3` | `d` | `d` | `d` (`altitude_q0_exact`..`altitude_q3_exact`) | Exact |
| `4` | `3` (Thm 3(b), Thm 15) | `3` | `3` (`altitude_q4_exact`) | Exact |
| `5` | `4` (Thm 5) | `3` | `4` (`altitude_q5_exact`) | Exact |
| `6` | `[4, 5]` (Open Prob. 2) | `4` (zero slack `k=5`) | **`5`** (`altitude_q6_exact`) | **Exact (Theorem 1)** |
| `7, 8` | `[4, 6]` | `5` | `[5, 6]` (`altitude_q7_bracket`, `altitude_q8_bracket`) | Open (`Q_7` in Open Prob. 2) |
| `9` | `[4, 7]` | `5` (zero slack `k=6`) | **`[6, 7]`** (`altitude_q9_bracket`) | **Tightened (Theorem 2)** |
| `10` | `[4, 8]` | `6` | `[6, 8]` (`altitude_qd_ge_6_of_ge_9`) | Open |
| `11, 12` | `[4, 9]` | `6` (`Q_12` zero slack `k=7`) | `[6, 9]` | Open (next wall `Q_12`) |
| `13` | `[4, 10]` | `7` (`2*zeta_7 - 6 = 12 < 13`) | `[7, 10]` (`altitude_q13_ge_7`) | Open |
| `18` | `[5, 14]` | `8` (`2*zeta_8 - 7 = 17 < 18`) | `[8, 14]` (`altitude_q18_ge_8`) | Open |
| `19` | `[5, 15]` | `9` (`2*zeta_9 - 8 = 18 < 19`) | `[9, 15]` (`altitude_q19_ge_9`) | Open |
| `22` | `[5, 17]` | `10` (`2*zeta_10 - 9 = 21 < 22`) | `[10, 17]` (`altitude_q22_ge_10`) | Open |

## Lean 4.37.0 Verification and Provenance

- **Pure-`Init` zero-dependency build:** `lean/lean-toolchain` pins `leanprover/lean4:v4.37.0`, `lean/lake-manifest.json` has `"packages": []`, zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `by decide`, zero `unsafe`, zero `partial`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.
- **Complete inventory:** `152` public theorems (`100%` audited in `lean/Audit.lean`), `61` private lemmas (`213` total theorems), `74` public definitions/structures/inductives, and `6` private definitions = **`293` total named declarations** across `8` library modules (`Graph`, `Hypercube`, `Harper`, `Pedestrian`, `ExactQ6`, `ZeroSlackQ9`, `UpperBounds`, `Barriers`), root `HypercubeAltitude.lean`, and `Audit.lean`.
- **Dual-ISA pre-scrub settlement:** Two independent Dual-ISA (`x86_64` and `aarch64`) suites verified the reference archive (`1f18157d...`) with `lake --wfail build HypercubeAltitude Audit` and `lake env leanchecker -v --fresh Audit`, producing byte-identical cross-architecture digests across both ISAs: author replay digest `8e791f79...` (`152` public theorems) and independent hostile audit digest `a6bd31e2...` (all `293` named declarations under `-DElab.async=false`).
- **Comment-only public hygiene provenance (`source_edits.json`, `x86_64`-only post-scrub verification):** Zero Lean code, definition, theorem statement, proof, import, or option lines were altered (`edited_lean_code_lines = 0`). Strictly `32` comment lines across `10` `.lean` files were updated for public release (removing pre-publication internal tags and correcting stale paper locators, docstring identifiers, and mechanization-boundary notes). On `x86_64` only, independent `leanexport` dumps of all `152` public theorems before and after those `32` comment edits are `100%` byte-for-byte identical (`35,383,483` bytes, `707,539` lines, SHA-256 `5b2e4304...`), the `293`-declaration axiom digest remains byte-identical (`a6bd31e2...`), and the independent Rust kernel `nanoda` verified all `4,283` exported declarations with `0` typechecker errors using only `{Classical.choice, Quot.sound, propext}`. Full `verify.py --with-lean` additionally verified the exact files of `lean/` on `x86_64` only.

## Repository Layout

- `lean/` - Pure-`Init` Lean `4.37.0` package (`HypercubeAltitude`, `13` files).
- `lean_mutants.json` - `12` genuine paired accepted-twin / refused-false-mutant semantic probes (`M01`-`M12`) plus `8` deep source-module proof/hypothesis/certificate mutations (`S01`-`S08`) = `20` genuine fail-closed Lean mutants (zero signature-mismatch checks).
- `lean_verification_receipt.json` - Complete Dual-ISA pre-scrub receipts plus explicitly qualified `x86_64`-only post-comment-scrub `leanexport`, `nanoda`, and `verify.py --with-lean` receipts, including the full `152`-theorem axiom table.
- `expected_output.json` - Deterministic exact-integer targets for all Python combinatorial cross-checks.
- `source_edits.json` - Exact file-by-file and comment-line provenance with `sha256_without_comments` invariants.
- `verify_all.py` - Fast (`< 10 s`) Python `3.11+` stdlib-only, zero-float, read-only offline verifier (integrity, static Lean hygiene, comment-only provenance, independent zero-float combinatorial cross-checks, and `32/32` refused offline controls: `20` in-memory single-fault damaged-copy/integrity/hygiene/receipt controls plus `12` mutated-input combinatorial negative controls).
- `verify.py` - Full read-only offline verifier adding live Lean `4.37.0` build (`-DElab.async=false`, `lake --wfail build HypercubeAltitude Audit`), `152/152` `#print axioms`, `lake env leanchecker -v --fresh Audit`, planted-false and corrupted-`.olean` refusals, and all `12` paired twins + `20` mutants.
- `ATTRIBUTION.md` - Complete prior-art citations (`32`-entry parity with `latex/references.bib`), companion DOIs, and license disclosures.
- `LICENSE` - Apache License, Version 2.0.
- `SHA256SUMS` - SHA-256 checksum manifest for all files in this directory.

## Verification Commands

All commands require Python `3.11+` (standard library only), are strictly read-only safe (this directory may be `0555`/`0444` and commands may be run from `/`), and write no `__pycache__` or residual temporary files.

```bash
# 1. Fast pure-stdlib verification (< 10 s, no Lean toolchain required)
python3 -I -B verify_all.py

# 2. Full verification including Lean 4.37.0 build, --fresh leanchecker, and all 20 mutants
python3 -I -B verify.py --with-lean

# 3. Full verification with an explicit Lean 4.37.0 release or elan shim directory
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0

# 4. Write deterministic JSON summary of full Lean verification
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0 --out /tmp/repro_summary.json
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant check failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unknown CLI flag (for example passing `--with-lean` to `verify_all.py`, which directs users to `verify.py --with-lean`).

## License

Apache License, Version 2.0 (`LICENSE`). See `ATTRIBUTION.md` for prior-art citations and companion release DOIs. No GitHub Actions workflows are included.
