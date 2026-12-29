import HypercubeAltitude.ExactQ6

/-!
# Zero-Slack Pedestrian Breaking `f(Q_9) ≥ 6` (`ZeroSlackQ9`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves our **Theorem 2**, breaking De Silva–Molla–Pfender–Retter–Tait's second zero-slack
Harper–Hart pedestrian boundary (`2 * harperZeta 6 - (6 - 1) = 9`, which alone only yields
`f(Q_10) ≥ 6`):
- `evalMask`: canonical coordinate-slot bijection for arbitrary trails in `Q_d`.
- `Q9Cert`: 310-node pure-data certificate tree with 216 explicit `6`-path kill witnesses and all
  10 canonical length-`9` trails + their 35-leaf Case-1 future-walk kill witnesses, kernel-checked
  by `rfl` (`q9Cert_valid`) with 100% pure-`Init` soundness proofs (`checkKill_sound`,
  `checkFutCert_sound`, `checkMainCert_walk`).
- `cube_trail_q9_properties`: for every `d` and `(Q_d, φ)` avoiding `6`-paths, every increasing
  trail has `≤ 9` edges, and every length-`9` trail has its first repeat at `s ∈ {5, 6}` with NO
  surviving strictly later `3`-edge increasing walk from `w_{s - 1}`.
- `altitude_q9_ge_6` & `altitude_qd_ge_6_of_ge_9`: `f(Q_9) ≥ 6` and `f(Q_d) ≥ 6` for all `d ≥ 9`!
-/

namespace HypercubeAltitude

/-! ## Canonical Direction-Slot Coordinate Map (`evalMask`) -/

/-- Apply bit flips at directions `slots[j]` for every set bit `j` of mask `m`, starting from `w0`. -/
def evalMask (w0 : Nat) : List Nat → Nat → Nat
  | [], _ => w0
  | dir :: rest, m =>
    let cur := if m % 2 = 1 then flipBit w0 dir else w0
    evalMask cur rest (m / 2)

theorem evalMask_zero (w0 : Nat) (slots : List Nat) : evalMask w0 slots 0 = w0 := by
  induction slots generalizing w0 with
  | nil => rfl
  | cons dir rest ih =>
    unfold evalMask
    simp only [Nat.zero_mod, show ¬ (0 = 1) by omega, ↓reduceIte, Nat.zero_div]
    exact ih w0

theorem evalMask_lt {d w0 : Nat} {slots : List Nat} (hw0 : w0 < 2 ^ d)
    (hsl : ∀ dir ∈ slots, dir < d) (m : Nat) : evalMask w0 slots m < 2 ^ d := by
  induction slots generalizing w0 m with
  | nil => exact hw0
  | cons dir rest ih =>
    unfold evalMask
    have hdir : dir < d := hsl dir (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < d := fun x hx => hsl x (List.mem_cons_of_mem dir hx)
    by_cases hm : m % 2 = 1
    · simp only [hm, ↓reduceIte]; exact ih (flipBit_lt hw0 hdir) hrest (m / 2)
    · simp only [hm, ↓reduceIte]; exact ih hw0 hrest (m / 2)

theorem evalMask_flipBit_outside (w0 : Nat) (slots : List Nat) (m : Nat)
    {dir : Nat} (hnot : dir ∉ slots) :
    evalMask (flipBit w0 dir) slots m = flipBit (evalMask w0 slots m) dir := by
  induction slots generalizing w0 m with
  | nil => rfl
  | cons s rest ih =>
    unfold evalMask
    have hne : dir ≠ s := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : dir ∉ rest := fun h => hnot (List.mem_cons_of_mem s h)
    by_cases hm : m % 2 = 1
    · simp only [hm, ↓reduceIte]
      rw [flipBit_comm w0 dir s]
      exact ih (flipBit w0 s) (m / 2) hnot'
    · simp only [hm, ↓reduceIte]
      exact ih w0 (m / 2) hnot'

theorem evalMask_take_of_lt (w0 : Nat) (slots : List Nat) {k m : Nat} (hm : m < 2 ^ k) :
    evalMask w0 slots m = evalMask w0 (slots.take k) m := by
  induction k generalizing w0 slots m with
  | zero =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simp [List.take, evalMask_zero]
  | succ k ih =>
    cases slots with
    | nil => rfl
    | cons s rest =>
      simp only [List.take, evalMask]
      have hm2 : m / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      exact ih _ rest hm2

theorem evalMask_append_of_lt (w0 : Nat) (slots : List Nat) (dir : Nat) {m : Nat}
    (hm : m < 2 ^ slots.length) :
    evalMask w0 (slots ++ [dir]) m = evalMask w0 slots m := by
  rw [evalMask_take_of_lt w0 (slots ++ [dir]) hm]
  have htk : (slots ++ [dir]).take slots.length = slots := by
    rw [List.take_append, List.take_of_length_le (Nat.le_refl _)]
    simp
  rw [htk]

theorem evalMask_flipBit_in (w0 : Nat) {slots : List Nat} (hnd : slots.Nodup)
    {j : Nat} (hj : j < slots.length) (m : Nat) :
    evalMask w0 slots (flipBit m j) = flipBit (evalMask w0 slots m) (slots[j]'hj) := by
  induction slots generalizing w0 j m with
  | nil => simp at hj
  | cons s rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hns, hnd_rest⟩
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      unfold evalMask
      have hdiv : flipBit m 0 / 2 = m / 2 := by
        unfold flipBit bitAt; simp only [Nat.pow_zero, Nat.div_one]
        by_cases hm : m % 2 = 1
        · simp only [hm, beq_self_eq_true, ↓reduceIte]; omega
        · have hm0 : m % 2 = 0 := by omega
          simp only [hm0, beq_iff_eq, show ¬ (0 = 1) by omega, ↓reduceIte]; omega
      have hmod : flipBit m 0 % 2 = 1 ↔ m % 2 ≠ 1 := by
        unfold flipBit bitAt; simp only [Nat.pow_zero, Nat.div_one]
        by_cases hm : m % 2 = 1
        · simp only [hm, beq_self_eq_true, ↓reduceIte]; omega
        · have hm0 : m % 2 = 0 := by omega
          simp only [hm0, beq_iff_eq, show ¬ (0 = 1) by omega, ↓reduceIte]; omega
      rw [hdiv]
      by_cases hm : m % 2 = 1
      · have hm' : ¬ (flipBit m 0 % 2 = 1) := fun h => (hmod.mp h) hm
        simp only [hm, hm', ↓reduceIte]
        rw [evalMask_flipBit_outside w0 rest (m / 2) hns, flipBit_flipBit]
      · have hm' : flipBit m 0 % 2 = 1 := hmod.mpr hm
        simp only [hm, hm', ↓reduceIte]
        exact evalMask_flipBit_outside w0 rest (m / 2) hns
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have hbit : bitAt m (j' + 1) = bitAt (m / 2) j' := by
        unfold bitAt; rw [Nat.pow_succ, Nat.mul_comm (2 ^ j') 2, ← Nat.div_div_eq_div_mul]
      have hfl : flipBit m (j' + 1) = 2 * flipBit (m / 2) j' + m % 2 := by
        unfold flipBit; rw [hbit]
        cases hb : bitAt (m / 2) j' with
        | true =>
          have hle := bitAt_true_le (m / 2) j' hb
          simp only [↓reduceIte, Nat.pow_succ]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]; omega
      have hmod : flipBit m (j' + 1) % 2 = m % 2 := by rw [hfl]; omega
      have hdiv : flipBit m (j' + 1) / 2 = flipBit (m / 2) j' := by rw [hfl]; omega
      unfold evalMask
      rw [hmod, hdiv]
      exact ih _ hnd_rest (by simp at hj; omega) (m / 2)

theorem evalMask_flipBit_fresh (w0 : Nat) {slots : List Nat} (hnd : slots.Nodup)
    {dir : Nat} (hnot : dir ∉ slots) {m : Nat} (hm : m < 2 ^ slots.length) :
    evalMask w0 (slots ++ [dir]) (flipBit m slots.length) = flipBit (evalMask w0 slots m) dir := by
  have hnd' : (slots ++ [dir]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy heq => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx
  have hj : slots.length < (slots ++ [dir]).length := by simp
  have hget : (slots ++ [dir])[slots.length]'hj = dir := by simp
  rw [evalMask_flipBit_in w0 hnd' hj m, hget, evalMask_append_of_lt w0 slots dir hm]

theorem bitAt_evalMask_not_mem (w0 : Nat) (slots : List Nat) (m : Nat)
    {k : Nat} (hnot : k ∉ slots) :
    bitAt (evalMask w0 slots m) k = bitAt w0 k := by
  induction slots generalizing w0 m with
  | nil => rfl
  | cons s rest ih =>
    unfold evalMask
    have hne : k ≠ s := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : k ∉ rest := fun h => hnot (List.mem_cons_of_mem s h)
    by_cases hm : m % 2 = 1
    · simp only [hm, ↓reduceIte]
      rw [ih (flipBit w0 s) (m / 2) hnot', bitAt_flipBit_ne hne]
    · simp only [hm, ↓reduceIte]
      exact ih w0 (m / 2) hnot'

theorem evalMask_inj (w0 : Nat) {slots : List Nat} (hnd : slots.Nodup) :
    ∀ {m1 m2 : Nat}, m1 < 2 ^ slots.length → m2 < 2 ^ slots.length →
      evalMask w0 slots m1 = evalMask w0 slots m2 → m1 = m2 := by
  induction slots generalizing w0 with
  | nil =>
    intro m1 m2 h1 h2 _; simp at h1 h2; omega
  | cons s rest ih =>
    intro m1 m2 h1 h2 heq
    rcases List.nodup_cons.mp hnd with ⟨hns, hnd_rest⟩
    have hbit_eq : bitAt (evalMask w0 (s :: rest) m1) s = bitAt (evalMask w0 (s :: rest) m2) s := by
      rw [heq]
    unfold evalMask at hbit_eq heq
    rw [bitAt_evalMask_not_mem _ rest _ hns, bitAt_evalMask_not_mem _ rest _ hns] at hbit_eq
    have hmod_eq : m1 % 2 = m2 % 2 := by
      by_cases hm1 : m1 % 2 = 1 <;> by_cases hm2 : m2 % 2 = 1
      · omega
      · simp only [hm1, hm2, ↓reduceIte, bitAt_flipBit_self] at hbit_eq
        cases h : bitAt w0 s <;> simp [h] at hbit_eq
      · simp only [hm1, hm2, ↓reduceIte, bitAt_flipBit_self] at hbit_eq
        cases h : bitAt w0 s <;> simp [h] at hbit_eq
      · omega
    have h1' : m1 / 2 < 2 ^ rest.length := by simp [Nat.pow_succ] at h1; omega
    have h2' : m2 / 2 < 2 ^ rest.length := by simp [Nat.pow_succ] at h2; omega
    have hdiv_eq : m1 / 2 = m2 / 2 := by
      by_cases hm1 : m1 % 2 = 1
      · have hm2 : m2 % 2 = 1 := by omega
        simp only [hm1, hm2, ↓reduceIte] at heq
        exact ih _ hnd_rest h1' h2' heq
      · have hm2 : ¬ (m2 % 2 = 1) := by omega
        simp only [hm1, hm2, ↓reduceIte] at heq
        exact ih _ hnd_rest h1' h2' heq
    omega

/-! ## Compact Pure-Data Certificate Tree `Q9Cert` and Bool Verifiers -/

inductive Q9Cert where
  | K (vs : List Nat) (ts : List Nat)
  | L9 (s nsPref : Nat) (fut : Q9Cert) (ext : List (Nat × Q9Cert))
  | B (cs : List (Nat × Q9Cert))

def nodupNatBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && nodupNatBool xs

def edgeUsedBool (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

def lookupCert : List (Nat × Q9Cert) → Nat → Option Q9Cert
  | [], _ => none
  | (c, ch) :: rest, k => if c == k then some ch else lookupCert rest k

def checkEdgeMatch (edges : List (Nat × Nat)) (t u v : Nat) : Bool :=
  match edges[t]? with
  | some (a, b) => (a == u && b == v) || (a == v && b == u)
  | none => false

def checkKill (numSlots : Nat) (edges : List (Nat × Nat)) (vs ts : List Nat) : Bool :=
  match vs, ts with
  | [v0, v1, v2, v3, v4, v5, v6], [t0, t1, t2, t3, t4, t5] =>
    let bound := 2 ^ numSlots
    decide (v0 < bound) && decide (v1 < bound) && decide (v2 < bound) &&
    decide (v3 < bound) && decide (v4 < bound) && decide (v5 < bound) && decide (v6 < bound) &&
    nodupNatBool [v0, v1, v2, v3, v4, v5, v6] &&
    decide (t0 < t1) && decide (t1 < t2) && decide (t2 < t3) &&
    decide (t3 < t4) && decide (t4 < t5) && decide (t5 < edges.length) &&
    checkEdgeMatch edges t0 v0 v1 &&
    checkEdgeMatch edges t1 v1 v2 &&
    checkEdgeMatch edges t2 v2 v3 &&
    checkEdgeMatch edges t3 v3 v4 &&
    checkEdgeMatch edges t4 v4 v5 &&
    checkEdgeMatch edges t5 v5 v6
  | _, _ => false

def checkFutCert : Nat → Nat → Nat → List (Nat × Nat) → Q9Cert → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, numSlots, edges, Q9Cert.K vs ts =>
    checkKill numSlots edges vs ts
  | fuel + 1, cur, numSlots, edges, Q9Cert.B cs =>
    (List.range (numSlots + 1)).all (fun c =>
      let nxt := flipBit cur c
      if edgeUsedBool edges cur nxt then true
      else match lookupCert cs c with
        | some ch =>
          let ns' := if c == numSlots then numSlots + 1 else numSlots
          checkFutCert fuel nxt ns' (edges ++ [(cur, nxt)]) ch
        | none => false)
  | _ + 1, _, _, _, Q9Cert.L9 _ _ _ _ => false

def checkMainCert : Nat → List Nat → Nat → List (Nat × Nat) → Q9Cert → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, numSlots, edges, Q9Cert.K vs ts =>
    checkKill numSlots edges vs ts
  | fuel + 1, verts, numSlots, edges, Q9Cert.L9 s nsPref fut ext =>
    let cur := verts.getLastD 0
    decide (edges.length = 9) && decide (verts.length = 10) &&
    (decide (s = 5) || decide (s = 6)) &&
    decide (nsPref ≤ numSlots) &&
    (verts.take (s + 1)).all (fun m => decide (m < 2 ^ nsPref)) &&
    (edges.take s).all (fun e => decide (e.1 < 2 ^ nsPref) && decide (e.2 < 2 ^ nsPref)) &&
    nodupNatBool (verts.take s) &&
    (match verts[s - 1]?, verts[s]? with
     | some u, some vs =>
       (verts.take s).any (fun x => x == vs) &&
       checkEdgeMatch edges (s - 1) u vs &&
       checkFutCert 4 u nsPref (edges.take s) fut
     | _, _ => false) &&
    (List.range (numSlots + 1)).all (fun c =>
      let nxt := flipBit cur c
      if edgeUsedBool edges cur nxt then true
      else match lookupCert ext c with
        | some ch =>
          let ns' := if c == numSlots then numSlots + 1 else numSlots
          checkMainCert fuel (verts ++ [nxt]) ns' (edges ++ [(cur, nxt)]) ch
        | none => false)
  | fuel + 1, verts, numSlots, edges, Q9Cert.B cs =>
    let cur := verts.getLastD 0
    decide (edges.length < 9) &&
    (List.range (numSlots + 1)).all (fun c =>
      let nxt := flipBit cur c
      if edgeUsedBool edges cur nxt then true
      else match lookupCert cs c with
        | some ch =>
          let ns' := if c == numSlots then numSlots + 1 else numSlots
          checkMainCert fuel (verts ++ [nxt]) ns' (edges ++ [(cur, nxt)]) ch
        | none => false)

/-! ## The Compact 310-Node `Q_9` Certificate (`q9CertData`) & Kernel `rfl` Check -/

open Q9Cert in
def q9CertData : Q9Cert :=
  B [(0,B [(1,B [(0,B [(1,B [(2,B [(0,B [(1,K [1,3,2,0,4,5,7] [1,2,3,4,5,6]),(2,B [(3,K [3,2,0,4,5,1,9] [2,3,4,5,6,7])]),(3,K [1,3,2,0,4,5,13] [1,2,3,4,5,6])]),(1,B [(0,K [1,3,2,0,4,6,7] [1,2,3,4,5,6]),(2,B [(3,B [(0,K [1,0,4,6,2,10,11] [0,4,5,6,7,8]),(1,K [1,0,4,6,2,10,8] [0,4,5,6,7,8]),(2,K [1,0,4,6,2,10,14] [0,4,5,6,7,8]),(4,K [1,0,4,6,2,10,26] [0,4,5,6,7,8])])]),(3,K [1,3,2,0,4,6,14] [1,2,3,4,5,6])]),(3,B [(0,K [1,3,2,0,4,12,13] [1,2,3,4,5,6]),(1,K [1,3,2,0,4,12,14] [1,2,3,4,5,6]),(2,K [1,3,2,0,4,12,8] [1,2,3,4,5,6]),(4,K [1,3,2,0,4,12,28] [1,2,3,4,5,6])])])]),(2,B [(0,B [(1,K [0,1,3,2,6,7,5] [0,1,2,3,4,5]),(2,B [(3,B [(0,B [(1,K [2,6,7,3,11,10,8] [3,4,5,6,7,8]),(2,K [2,6,7,3,11,10,14] [3,4,5,6,7,8]),(3,L9 6 3 (B [(1,K [0,1,3,2,6,7,5] [0,1,2,3,4,6]),(3,K [0,1,3,2,6,7,15] [0,1,2,3,4,6])]) [(1,K [6,7,3,11,10,2,0] [4,5,6,7,8,9]),(4,K [0,1,3,11,10,2,18] [0,1,6,7,8,9])]),(4,K [2,6,7,3,11,10,26] [3,4,5,6,7,8])]),(1,B [(0,K [2,6,7,3,11,9,8] [3,4,5,6,7,8]),(2,K [2,6,7,3,11,9,13] [3,4,5,6,7,8]),(3,K [2,6,7,3,11,9,1] [3,4,5,6,7,8]),(4,K [2,6,7,3,11,9,25] [3,4,5,6,7,8])]),(2,B [(0,K [2,6,7,3,11,15,14] [3,4,5,6,7,8]),(1,K [2,6,7,3,11,15,13] [3,4,5,6,7,8]),(3,K [0,1,3,2,6,7,15] [0,1,2,3,4,8]),(4,K [2,6,7,3,11,15,31] [3,4,5,6,7,8])]),(4,B [(0,K [2,6,7,3,11,27,26] [3,4,5,6,7,8]),(1,K [2,6,7,3,11,27,25] [3,4,5,6,7,8]),(2,K [2,6,7,3,11,27,31] [3,4,5,6,7,8]),(3,K [2,6,7,3,11,27,19] [3,4,5,6,7,8]),(5,K [2,6,7,3,11,27,59] [3,4,5,6,7,8])])])]),(3,K [0,1,3,2,6,7,15] [0,1,2,3,4,5])]),(1,B [(0,K [0,1,3,2,6,4,5] [0,1,2,3,4,5]),(2,B [(1,B [(3,B [(0,L9 6 3 (B [(0,K [0,1,3,2,6,4,5] [0,1,2,3,4,6]),(3,K [0,1,3,2,6,4,12] [0,1,2,3,4,6])]) [(1,K [0,1,3,2,10,11,9] [0,1,2,7,8,9]),(2,K [0,1,3,2,10,11,15] [0,1,2,7,8,9]),(3,K [6,4,0,2,10,11,3] [4,5,6,7,8,9]),(4,K [0,1,3,2,10,11,27] [0,1,2,7,8,9])]),(1,L9 6 3 (B [(0,K [0,1,3,2,6,4,5] [0,1,2,3,4,6]),(3,K [0,1,3,2,6,4,12] [0,1,2,3,4,6])]) [(0,K [0,1,3,2,10,8,9] [0,1,2,7,8,9]),(2,K [0,1,3,2,10,8,12] [0,1,2,7,8,9]),(3,K [1,3,2,6,4,0,8] [1,2,3,4,5,9]),(4,K [0,1,3,2,10,8,24] [0,1,2,7,8,9])]),(2,L9 6 3 (B [(0,K [0,1,3,2,6,4,5] [0,1,2,3,4,6]),(3,K [0,1,3,2,6,4,12] [0,1,2,3,4,6])]) [(0,K [0,1,3,2,10,14,15] [0,1,2,7,8,9]),(1,K [0,1,3,2,10,14,12] [0,1,2,7,8,9]),(3,K [0,1,3,2,10,14,6] [0,1,2,7,8,9]),(4,K [0,1,3,2,10,14,30] [0,1,2,7,8,9])]),(4,L9 6 3 (B [(0,K [0,1,3,2,6,4,5] [0,1,2,3,4,6]),(3,K [0,1,3,2,6,4,12] [0,1,2,3,4,6])]) [(0,K [0,1,3,2,10,26,27] [0,1,2,7,8,9]),(1,K [0,1,3,2,10,26,24] [0,1,2,7,8,9]),(2,K [0,1,3,2,10,26,30] [0,1,2,7,8,9]),(3,K [0,1,3,2,10,26,18] [0,1,2,7,8,9]),(5,K [0,1,3,2,10,26,58] [0,1,2,7,8,9])])])]),(3,K [1,3,2,6,4,0,8] [1,2,3,4,5,6])]),(3,K [0,1,3,2,6,4,12] [0,1,2,3,4,5])]),(3,B [(0,K [0,1,3,2,6,14,15] [0,1,2,3,4,5]),(1,K [0,1,3,2,6,14,12] [0,1,2,3,4,5]),(2,K [0,1,3,2,6,14,10] [0,1,2,3,4,5]),(4,K [0,1,3,2,6,14,30] [0,1,2,3,4,5])])])]),(2,B [(0,B [(1,B [(0,K [0,1,3,7,6,4,5] [0,1,2,3,4,5]),(2,B [(1,K [1,3,7,6,4,0,2] [1,2,3,4,5,6]),(3,K [1,3,7,6,4,0,8] [1,2,3,4,5,6])]),(3,K [0,1,3,7,6,4,12] [0,1,2,3,4,5])]),(2,B [(0,B [(3,B [(0,B [(1,K [7,6,2,3,11,10,8] [3,4,5,6,7,8]),(2,K [7,6,2,3,11,10,14] [3,4,5,6,7,8]),(3,K [0,1,3,7,6,2,10] [0,1,2,3,4,8]),(4,K [7,6,2,3,11,10,26] [3,4,5,6,7,8])]),(1,B [(0,K [7,6,2,3,11,9,8] [3,4,5,6,7,8]),(2,K [7,6,2,3,11,9,13] [3,4,5,6,7,8]),(3,K [7,6,2,3,11,9,1] [3,4,5,6,7,8]),(4,K [7,6,2,3,11,9,25] [3,4,5,6,7,8])]),(2,B [(0,K [7,6,2,3,11,15,14] [3,4,5,6,7,8]),(1,K [7,6,2,3,11,15,13] [3,4,5,6,7,8]),(3,L9 6 3 (B [(1,B [(2,K [1,3,7,6,2,0,4] [1,2,3,4,6,7]),(3,K [1,3,7,6,2,0,8] [1,2,3,4,6,7])]),(3,K [0,1,3,7,6,2,10] [0,1,2,3,4,6])]) [(1,K [0,1,3,11,15,7,5] [0,1,6,7,8,9]),(4,K [0,1,3,11,15,7,23] [0,1,6,7,8,9])]),(4,K [7,6,2,3,11,15,31] [3,4,5,6,7,8])]),(4,B [(0,K [7,6,2,3,11,27,26] [3,4,5,6,7,8]),(1,K [7,6,2,3,11,27,25] [3,4,5,6,7,8]),(2,K [7,6,2,3,11,27,31] [3,4,5,6,7,8]),(3,K [7,6,2,3,11,27,19] [3,4,5,6,7,8]),(5,K [7,6,2,3,11,27,59] [3,4,5,6,7,8])])])]),(1,B [(2,K [1,3,7,6,2,0,4] [1,2,3,4,5,6]),(3,K [1,3,7,6,2,0,8] [1,2,3,4,5,6])]),(3,K [0,1,3,7,6,2,10] [0,1,2,3,4,5])]),(3,B [(0,K [0,1,3,7,6,14,15] [0,1,2,3,4,5]),(1,K [0,1,3,7,6,14,12] [0,1,2,3,4,5]),(2,K [0,1,3,7,6,14,10] [0,1,2,3,4,5]),(4,K [0,1,3,7,6,14,30] [0,1,2,3,4,5])])]),(1,B [(0,B [(1,K [0,1,3,7,5,4,6] [0,1,2,3,4,5]),(2,B [(1,K [1,3,7,5,4,0,2] [1,2,3,4,5,6]),(3,K [1,3,7,5,4,0,8] [1,2,3,4,5,6])]),(3,K [0,1,3,7,5,4,12] [0,1,2,3,4,5])]),(2,B [(3,B [(0,B [(1,K [3,7,5,1,9,8,10] [2,3,4,5,6,7]),(2,K [3,7,5,1,9,8,12] [2,3,4,5,6,7]),(3,K [3,7,5,1,9,8,0] [2,3,4,5,6,7]),(4,K [3,7,5,1,9,8,24] [2,3,4,5,6,7])]),(1,B [(0,K [3,7,5,1,9,11,10] [2,3,4,5,6,7]),(2,K [3,7,5,1,9,11,15] [2,3,4,5,6,7]),(3,B [(0,K [7,5,1,9,11,3,2] [3,4,5,6,7,8]),(4,K [7,5,1,9,11,3,19] [3,4,5,6,7,8])]),(4,K [3,7,5,1,9,11,27] [2,3,4,5,6,7])]),(2,B [(0,K [3,7,5,1,9,13,12] [2,3,4,5,6,7]),(1,K [3,7,5,1,9,13,15] [2,3,4,5,6,7]),(3,B [(0,L9 5 3 (B [(0,B [(1,K [0,1,3,7,5,4,6] [0,1,2,3,5,6]),(2,B [(1,K [1,3,7,5,4,0,2] [1,2,3,5,6,7]),(3,K [1,3,7,5,4,0,8] [1,2,3,5,6,7])]),(3,K [0,1,3,7,5,4,12] [0,1,2,3,5,6])]),(3,B [(0,K [0,1,3,7,5,13,12] [0,1,2,3,5,6]),(1,K [0,1,3,7,5,13,15] [0,1,2,3,5,6]),(2,K [0,1,3,7,5,13,9] [0,1,2,3,5,6]),(4,K [0,1,3,7,5,13,29] [0,1,2,3,5,6])])]) [(1,K [0,1,3,7,5,4,6] [0,1,2,3,8,9]),(2,K [3,1,9,13,5,4,0] [1,5,6,7,8,9]),(3,K [0,1,3,7,5,4,12] [0,1,2,3,8,9]),(4,K [0,1,3,7,5,4,20] [0,1,2,3,8,9])]),(4,L9 5 3 (B [(0,B [(1,K [0,1,3,7,5,4,6] [0,1,2,3,5,6]),(2,B [(1,K [1,3,7,5,4,0,2] [1,2,3,5,6,7]),(3,K [1,3,7,5,4,0,8] [1,2,3,5,6,7])]),(3,K [0,1,3,7,5,4,12] [0,1,2,3,5,6])]),(3,B [(0,K [0,1,3,7,5,13,12] [0,1,2,3,5,6]),(1,K [0,1,3,7,5,13,15] [0,1,2,3,5,6]),(2,K [0,1,3,7,5,13,9] [0,1,2,3,5,6]),(4,K [0,1,3,7,5,13,29] [0,1,2,3,5,6])])]) [(0,K [0,1,3,7,5,21,20] [0,1,2,3,8,9]),(1,K [0,1,3,7,5,21,23] [0,1,2,3,8,9]),(2,K [0,1,3,7,5,21,17] [0,1,2,3,8,9]),(3,K [0,1,3,7,5,21,29] [0,1,2,3,8,9]),(5,K [0,1,3,7,5,21,53] [0,1,2,3,8,9])])]),(4,K [3,7,5,1,9,13,29] [2,3,4,5,6,7])]),(4,B [(0,K [3,7,5,1,9,25,24] [2,3,4,5,6,7]),(1,K [3,7,5,1,9,25,27] [2,3,4,5,6,7]),(2,K [3,7,5,1,9,25,29] [2,3,4,5,6,7]),(3,K [3,7,5,1,9,25,17] [2,3,4,5,6,7]),(5,K [3,7,5,1,9,25,57] [2,3,4,5,6,7])])])]),(3,B [(0,K [0,1,3,7,5,13,12] [0,1,2,3,4,5]),(1,K [0,1,3,7,5,13,15] [0,1,2,3,4,5]),(2,K [0,1,3,7,5,13,9] [0,1,2,3,4,5]),(4,K [0,1,3,7,5,13,29] [0,1,2,3,4,5])])]),(3,B [(0,B [(1,K [0,1,3,7,15,14,12] [0,1,2,3,4,5]),(2,K [0,1,3,7,15,14,10] [0,1,2,3,4,5]),(3,K [0,1,3,7,15,14,6] [0,1,2,3,4,5]),(4,K [0,1,3,7,15,14,30] [0,1,2,3,4,5])]),(1,B [(0,K [0,1,3,7,15,13,12] [0,1,2,3,4,5]),(2,K [0,1,3,7,15,13,9] [0,1,2,3,4,5]),(3,K [0,1,3,7,15,13,5] [0,1,2,3,4,5]),(4,K [0,1,3,7,15,13,29] [0,1,2,3,4,5])]),(2,B [(0,K [0,1,3,7,15,11,10] [0,1,2,3,4,5]),(1,K [0,1,3,7,15,11,9] [0,1,2,3,4,5]),(3,B [(0,B [(1,B [(2,K [7,15,11,3,2,0,4] [3,4,5,6,7,8]),(3,K [7,15,11,3,2,0,8] [3,4,5,6,7,8]),(4,K [7,15,11,3,2,0,16] [3,4,5,6,7,8])]),(2,B [(0,L9 6 4 (B [(0,K [0,1,3,7,15,11,10] [0,1,2,3,4,6]),(1,K [0,1,3,7,15,11,9] [0,1,2,3,4,6]),(4,K [0,1,3,7,15,11,27] [0,1,2,3,4,6])]) [(1,K [0,1,3,2,6,7,5] [0,1,6,7,8,9]),(4,K [0,1,3,2,6,7,23] [0,1,6,7,8,9])]),(1,K [7,15,11,3,2,6,4] [3,4,5,6,7,8]),(3,K [7,15,11,3,2,6,14] [3,4,5,6,7,8]),(4,K [7,15,11,3,2,6,22] [3,4,5,6,7,8])]),(3,B [(0,K [0,1,3,7,15,11,10] [0,1,2,3,4,8]),(1,K [7,15,11,3,2,10,8] [3,4,5,6,7,8]),(2,K [7,15,11,3,2,10,14] [3,4,5,6,7,8]),(4,K [7,15,11,3,2,10,26] [3,4,5,6,7,8])]),(4,B [(0,K [7,15,11,3,2,18,19] [3,4,5,6,7,8]),(1,K [7,15,11,3,2,18,16] [3,4,5,6,7,8]),(2,K [7,15,11,3,2,18,22] [3,4,5,6,7,8]),(3,K [7,15,11,3,2,18,26] [3,4,5,6,7,8]),(5,K [7,15,11,3,2,18,50] [3,4,5,6,7,8])])]),(4,B [(0,B [(1,K [7,15,11,3,19,18,16] [3,4,5,6,7,8]),(2,K [7,15,11,3,19,18,22] [3,4,5,6,7,8]),(3,K [7,15,11,3,19,18,26] [3,4,5,6,7,8]),(4,K [7,15,11,3,19,18,2] [3,4,5,6,7,8]),(5,K [7,15,11,3,19,18,50] [3,4,5,6,7,8])]),(1,B [(0,K [7,15,11,3,19,17,16] [3,4,5,6,7,8]),(2,K [7,15,11,3,19,17,21] [3,4,5,6,7,8]),(3,K [7,15,11,3,19,17,25] [3,4,5,6,7,8]),(4,K [7,15,11,3,19,17,1] [3,4,5,6,7,8]),(5,K [7,15,11,3,19,17,49] [3,4,5,6,7,8])]),(2,B [(0,K [7,15,11,3,19,23,22] [3,4,5,6,7,8]),(1,K [7,15,11,3,19,23,21] [3,4,5,6,7,8]),(3,K [7,15,11,3,19,23,31] [3,4,5,6,7,8]),(4,L9 6 4 (B [(0,K [0,1,3,7,15,11,10] [0,1,2,3,4,6]),(1,K [0,1,3,7,15,11,9] [0,1,2,3,4,6]),(4,K [0,1,3,7,15,11,27] [0,1,2,3,4,6])]) [(0,K [0,1,3,19,23,7,6] [0,1,6,7,8,9]),(1,K [0,1,3,19,23,7,5] [0,1,6,7,8,9]),(5,K [0,1,3,19,23,7,39] [0,1,6,7,8,9])]),(5,K [7,15,11,3,19,23,55] [3,4,5,6,7,8])]),(3,B [(0,K [7,15,11,3,19,27,26] [3,4,5,6,7,8]),(1,K [7,15,11,3,19,27,25] [3,4,5,6,7,8]),(2,K [7,15,11,3,19,27,31] [3,4,5,6,7,8]),(4,K [0,1,3,7,15,11,27] [0,1,2,3,4,8]),(5,K [7,15,11,3,19,27,59] [3,4,5,6,7,8])]),(5,B [(0,K [7,15,11,3,19,51,50] [3,4,5,6,7,8]),(1,K [7,15,11,3,19,51,49] [3,4,5,6,7,8]),(2,K [7,15,11,3,19,51,55] [3,4,5,6,7,8]),(3,K [7,15,11,3,19,51,59] [3,4,5,6,7,8]),(4,K [7,15,11,3,19,51,35] [3,4,5,6,7,8]),(6,K [7,15,11,3,19,51,115] [3,4,5,6,7,8])])])]),(4,K [0,1,3,7,15,11,27] [0,1,2,3,4,5])]),(4,B [(0,K [0,1,3,7,15,31,30] [0,1,2,3,4,5]),(1,K [0,1,3,7,15,31,29] [0,1,2,3,4,5]),(2,K [0,1,3,7,15,31,27] [0,1,2,3,4,5]),(3,K [0,1,3,7,15,31,23] [0,1,2,3,4,5]),(5,K [0,1,3,7,15,31,63] [0,1,2,3,4,5])])])])])])]

/-- 100% pure-`Init` kernel-verified `rfl` check of the entire 310-node `Q_9` certificate tree! -/
theorem q9Cert_valid : checkMainCert 12 [0] 0 [] q9CertData = true := rfl

/-! ## Soundness Proofs: `checkKill`, `checkFutCert`, and `checkMainCert` -/

private theorem mem_exists_getElem {α : Type} {l : List α} {x : α} (h : x ∈ l) :
    ∃ (i : Nat) (hi : i < l.length), l[i]'hi = x := by
  induction l with
  | nil => simp at h
  | cons a tl ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, by simp, rfl⟩
    · rcases ih h' with ⟨i, hi, hg⟩
      exact ⟨i + 1, by simp; omega, hg⟩

private theorem nodup_of_nodupNatBool {l : List Nat} (h : nodupNatBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold nodupNatBool at h
    have h1 := (Bool.and_eq_true _ _).mp h
    rw [List.nodup_cons]
    refine ⟨?_, ih h1.2⟩
    intro hmem
    have hany : xs.any (fun y => y == x) = true :=
      List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [hany] at h1; simp at h1

/-- Semantic realization of a canonical edge trace `(edges, ranks)` inside `(cubeGraph d, φ)`. -/
structure TraceRealized {d : Nat} (φ : EdgeOrdering (cubeGraph d)) (w0 : Nat)
    (slots : List Nat) (edges : List (Nat × Nat)) (ranks : List Nat) : Prop where
  w0_lt : w0 < 2 ^ d
  slots_lt : ∀ dir ∈ slots, dir < d
  slots_nodup : slots.Nodup
  len_eq : ranks.length = edges.length
  ranks_inc : List.Pairwise (· < ·) ranks
  edges_valid : ∀ (t : Nat) (ht : t < edges.length),
    let a := (edges[t]'ht).1
    let b := (edges[t]'ht).2
    let ea : Fin (2 ^ d) := ⟨evalMask w0 slots a, evalMask_lt w0_lt slots_lt a⟩
    let eb : Fin (2 ^ d) := ⟨evalMask w0 slots b, evalMask_lt w0_lt slots_lt b⟩
    a < 2 ^ slots.length ∧ b < 2 ^ slots.length ∧
    (cubeGraph d).adj ea eb = true ∧
    φ.rank ea eb = ranks[t]'(len_eq ▸ ht)

private theorem pairwise_lt_getElem {l : List Nat} (hp : List.Pairwise (· < ·) l) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi < l[j]'hj := by
  induction l with
  | nil => intro _ _ hi; simp at hi
  | cons a tl ih =>
    intro i j hi hj hij
    rcases List.pairwise_cons.mp hp with ⟨ha, htl⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ha _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih htl (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Soundness of `checkKill`: if `checkKill` passes on a realized trace, then `(Q_d, φ)` has a `6`-path! -/
theorem checkKill_sound {d : Nat} {φ : EdgeOrdering (cubeGraph d)} {w0 : Nat}
    {slots : List Nat} {edges : List (Nat × Nat)} {ranks : List Nat}
    (hreal : TraceRealized φ w0 slots edges ranks)
    {vs ts : List Nat} (hchk : checkKill slots.length edges vs ts = true) :
    HasIncPath (cubeGraph d) φ 6 := by
  unfold checkKill at hchk
  match vs, ts, hchk with
  | [v0, v1, v2, v3, v4, v5, v6], [t0, t1, t2, t3, t4, t5], hchk =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩, hnd_b⟩,
      ht01⟩, ht12⟩, ht23⟩, ht34⟩, ht45⟩, ht5_len⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩
    have hnd_nat : ([v0, v1, v2, v3, v4, v5, v6] : List Nat).Nodup := nodup_of_nodupNatBool hnd_b
    let mkV : Nat → Fin (2 ^ d) := fun m => ⟨evalMask w0 slots m, evalMask_lt hreal.w0_lt hreal.slots_lt m⟩
    have hmatch : ∀ {t u v : Nat} (ht : t < edges.length),
        checkEdgeMatch edges t u v = true →
        (cubeGraph d).adj (mkV u) (mkV v) = true ∧
        φ.rank (mkV u) (mkV v) = ranks[t]'(hreal.len_eq ▸ ht) := by
      intro t u v ht hm
      unfold checkEdgeMatch at hm
      rw [List.getElem?_eq_getElem ht] at hm
      dsimp only at hm
      have hv := hreal.edges_valid t ht
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he1 : (edges[t]'ht).1 = u := beq_iff_eq.mp h1
        have he2 : (edges[t]'ht).2 = v := beq_iff_eq.mp h2
        rw [← he1, ← he2]; exact ⟨hv.2.2.1, hv.2.2.2⟩
      · have he1 : (edges[t]'ht).1 = v := beq_iff_eq.mp h1
        have he2 : (edges[t]'ht).2 = u := beq_iff_eq.mp h2
        rw [← he1, ← he2, (cubeGraph d).symm, φ.symm]
        exact ⟨hv.2.2.1, hv.2.2.2⟩
    have ht0 : t0 < edges.length := by omega
    have ht1 : t1 < edges.length := by omega
    have ht2 : t2 < edges.length := by omega
    have ht3 : t3 < edges.length := by omega
    have ht4 : t4 < edges.length := by omega
    have ht5 : t5 < edges.length := ht5_len
    have he0 := hmatch ht0 hm0
    have he1 := hmatch ht1 hm1
    have he2 := hmatch ht2 hm2
    have he3 := hmatch ht3 hm3
    have he4 := hmatch ht4 hm4
    have he5 := hmatch ht5 hm5
    have hr01 : φ.rank (mkV v0) (mkV v1) < φ.rank (mkV v1) (mkV v2) := by
      rw [he0.2, he1.2]; exact pairwise_lt_getElem hreal.ranks_inc _ _ ht01
    have hr12 : φ.rank (mkV v1) (mkV v2) < φ.rank (mkV v2) (mkV v3) := by
      rw [he1.2, he2.2]; exact pairwise_lt_getElem hreal.ranks_inc _ _ ht12
    have hr23 : φ.rank (mkV v2) (mkV v3) < φ.rank (mkV v3) (mkV v4) := by
      rw [he2.2, he3.2]; exact pairwise_lt_getElem hreal.ranks_inc _ _ ht23
    have hr34 : φ.rank (mkV v3) (mkV v4) < φ.rank (mkV v4) (mkV v5) := by
      rw [he3.2, he4.2]; exact pairwise_lt_getElem hreal.ranks_inc _ _ ht34
    have hr45 : φ.rank (mkV v4) (mkV v5) < φ.rank (mkV v5) (mkV v6) := by
      rw [he4.2, he5.2]; exact pairwise_lt_getElem hreal.ranks_inc _ _ ht45
    have htr6 : IsIncTrail (cubeGraph d) φ [mkV v0, mkV v1, mkV v2, mkV v3, mkV v4, mkV v5, mkV v6] :=
      ⟨he0.1, hr01, he1.1, hr12, he2.1, hr23, he3.1, hr34, he4.1, hr45, he5.1⟩
    have hnd6 : ([mkV v0, mkV v1, mkV v2, mkV v3, mkV v4, mkV v5, mkV v6] : List (Fin (2 ^ d))).Nodup := by
      have hinj : ∀ {a b : Nat}, a < 2 ^ slots.length → b < 2 ^ slots.length → mkV a = mkV b → a = b :=
        fun ha hb he => evalMask_inj w0 hreal.slots_nodup ha hb (congrArg Fin.val he)
      have hne : ∀ {a b : Nat}, a < 2 ^ slots.length → b < 2 ^ slots.length → a ≠ b → mkV a ≠ mkV b :=
        fun ha hb hne' he => hne' (hinj ha hb he)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_nat ⊢
      rcases hnd_nat with ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩,
        ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56, _⟩
      exact ⟨⟨hne hv0 hv1 n01, hne hv0 hv2 n02, hne hv0 hv3 n03,
              hne hv0 hv4 n04, hne hv0 hv5 n05, hne hv0 hv6 n06⟩,
             ⟨hne hv1 hv2 n12, hne hv1 hv3 n13, hne hv1 hv4 n14,
              hne hv1 hv5 n15, hne hv1 hv6 n16⟩,
             ⟨hne hv2 hv3 n23, hne hv2 hv4 n24, hne hv2 hv5 n25,
              hne hv2 hv6 n26⟩,
             ⟨hne hv3 hv4 n34, hne hv3 hv5 n35, hne hv3 hv6 n36⟩,
             ⟨hne hv4 hv5 n45, hne hv4 hv6 n46⟩,
             hne hv5 hv6 n56, ⟨fun h => h, List.nodup_nil⟩⟩
    exact ⟨[mkV v0, mkV v1, mkV v2, mkV v3, mkV v4, mkV v5, mkV v6], ⟨htr6, hnd6⟩, rfl⟩

/-- Extend a `TraceRealized` by ONE strictly higher-rank edge `(cur, nxt)` along direction `dir < d`. -/
private theorem traceRealized_extend {d : Nat} {φ : EdgeOrdering (cubeGraph d)} {w0 : Nat}
    {slots : List Nat} {edges : List (Nat × Nat)} {ranks : List Nat}
    (hreal : TraceRealized φ w0 slots edges ranks)
    {cur : Nat} (hcur : cur < 2 ^ slots.length)
    {dir : Nat} (hdir : dir < d)
    (hgt : ∀ r ∈ ranks, r < φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                                   ⟨flipBit (evalMask w0 slots cur) dir, flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩) :
    ∃ (c : Nat) (slots' : List Nat),
      c < slots.length + 1 ∧
      slots'.length = (if c == slots.length then slots.length + 1 else slots.length) ∧
      edgeUsedBool edges cur (flipBit cur c) = false ∧
      flipBit cur c < 2 ^ slots'.length ∧
      (∀ m, m < 2 ^ slots.length → evalMask w0 slots' m = evalMask w0 slots m) ∧
      evalMask w0 slots' (flipBit cur c) = flipBit (evalMask w0 slots cur) dir ∧
      TraceRealized φ w0 slots' (edges ++ [(cur, flipBit cur c)])
        (ranks ++ [φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                          ⟨flipBit (evalMask w0 slots cur) dir, flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩]) := by
  let uFin : Fin (2 ^ d) := ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
  let vFin : Fin (2 ^ d) := ⟨flipBit (evalMask w0 slots cur) dir, flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩
  let rkNew := φ.rank uFin vFin
  have hadj_uv : (cubeGraph d).adj uFin vFin = true :=
    (cubeGraph_adj_iff d uFin vFin).mpr ⟨dir, hdir, rfl⟩
  have hranks_inc' : List.Pairwise (· < ·) (ranks ++ [rkNew]) := by
    rw [List.pairwise_append]
    refine ⟨hreal.ranks_inc, List.pairwise_singleton _ _, fun r hr y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; exact hgt r hr
  by_cases hmem : dir ∈ slots
  · rcases mem_exists_getElem hmem with ⟨j, hj, hget⟩
    have hfl_lt : flipBit cur j < 2 ^ slots.length := flipBit_lt hcur hj
    have hev_fl : evalMask w0 slots (flipBit cur j) = flipBit (evalMask w0 slots cur) dir := by
      rw [evalMask_flipBit_in w0 hreal.slots_nodup hj cur, hget]
    have hnot_used : edgeUsedBool edges cur (flipBit cur j) = false := by
      cases hu : edgeUsedBool edges cur (flipBit cur j) with
      | false => rfl
      | true =>
        exfalso
        unfold edgeUsedBool at hu
        rcases List.any_eq_true.mp hu with ⟨e, he_mem, he_eq⟩
        rcases mem_exists_getElem he_mem with ⟨t, ht, hgt_e⟩
        have hv := hreal.edges_valid t ht
        have hrk_t : ranks[t]'(hreal.len_eq ▸ ht) < rkNew := hgt _ (List.getElem_mem _)
        rw [hgt_e] at hv
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at he_eq
        have heq_rk : ranks[t]'(hreal.len_eq ▸ ht) = rkNew := by
          rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha : e.1 = cur := beq_iff_eq.mp h1
            have hb : e.2 = flipBit cur j := beq_iff_eq.mp h2
            rw [← hv.2.2.2]
            congr 1
            · apply Fin.ext; dsimp only; rw [ha]
            · apply Fin.ext; dsimp only [vFin]; rw [hb, hev_fl]
          · have ha : e.1 = flipBit cur j := beq_iff_eq.mp h1
            have hb : e.2 = cur := beq_iff_eq.mp h2
            rw [← hv.2.2.2, φ.symm]
            congr 1
            · apply Fin.ext; dsimp only; rw [hb]
            · apply Fin.ext; dsimp only [vFin]; rw [ha, hev_fl]
        omega
    refine ⟨j, slots, by omega, by simp [show ¬ (j == slots.length) = true by
      intro h; have := beq_iff_eq.mp h; omega], hnot_used, hfl_lt, fun _ _ => rfl, hev_fl, ?_⟩
    refine {
      w0_lt := hreal.w0_lt
      slots_lt := hreal.slots_lt
      slots_nodup := hreal.slots_nodup
      len_eq := by simp [hreal.len_eq]
      ranks_inc := hranks_inc'
      edges_valid := fun t ht => by
        by_cases htl : t < edges.length
        · have hv := hreal.edges_valid t htl
          have hge : (edges ++ [(cur, flipBit cur j)])[t]'ht = edges[t]'htl :=
            List.getElem_append_left htl
          have hgr : (ranks ++ [rkNew])[t]'(by simp [hreal.len_eq] at ht ⊢; exact ht) =
                     ranks[t]'(hreal.len_eq ▸ htl) :=
            List.getElem_append_left (hreal.len_eq ▸ htl)
          dsimp only; rw [hge, hgr]; exact hv
        · have hteq : t = edges.length := by simp at ht; omega
          subst hteq
          have hge : (edges ++ [(cur, flipBit cur j)])[edges.length]'ht = (cur, flipBit cur j) := by simp
          have hgr : (ranks ++ [rkNew])[edges.length]'(by simp [hreal.len_eq]) = rkNew := by
            simp [← hreal.len_eq]
          dsimp only; rw [hge, hgr]; dsimp only
          have hvfin : (⟨evalMask w0 slots (flipBit cur j), evalMask_lt hreal.w0_lt hreal.slots_lt (flipBit cur j)⟩ : Fin (2 ^ d)) = vFin :=
            Fin.ext hev_fl
          rw [hvfin]; exact ⟨hcur, hfl_lt, hadj_uv, rfl⟩
    }
  · let c := slots.length
    let slots' := slots ++ [dir]
    have hlen' : slots'.length = slots.length + 1 := by simp [slots']
    have hnd' : slots'.Nodup := by
      rw [List.nodup_append]
      refine ⟨hreal.slots_nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy heq => ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst heq; exact hmem hx
    have hsl' : ∀ x ∈ slots', x < d := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hreal.slots_lt x h1
      · rw [List.mem_singleton] at h2; subst h2; exact hdir
    have hcur_lt' : cur < 2 ^ slots'.length := by rw [hlen', Nat.pow_succ]; omega
    have hfl_lt' : flipBit cur c < 2 ^ slots'.length := flipBit_lt hcur_lt' (by rw [hlen']; omega)
    have hfl_ge : 2 ^ slots.length ≤ flipBit cur c := by
      have hbit : bitAt cur c = false := by rw [bitAt_false_iff, Nat.div_eq_of_lt hcur]
      unfold flipBit; rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [c]; omega
    have hnot_used : edgeUsedBool edges cur (flipBit cur c) = false := by
      cases hu : edgeUsedBool edges cur (flipBit cur c) with
      | false => rfl
      | true =>
        exfalso
        unfold edgeUsedBool at hu
        rcases List.any_eq_true.mp hu with ⟨e, he_mem, he_eq⟩
        rcases mem_exists_getElem he_mem with ⟨t, ht, hgt_e⟩
        have hv := hreal.edges_valid t ht
        rw [hgt_e] at hv
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at he_eq
        rcases he_eq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hb : e.2 = flipBit cur c := beq_iff_eq.mp h2
          have hlt2 : e.2 < 2 ^ slots.length := hv.2.1
          rw [hb] at hlt2; omega
        · have ha : e.1 = flipBit cur c := beq_iff_eq.mp h1
          have hlt1 : e.1 < 2 ^ slots.length := hv.1
          rw [ha] at hlt1; omega
    have hev_fl : evalMask w0 slots' (flipBit cur c) = flipBit (evalMask w0 slots cur) dir :=
      evalMask_flipBit_fresh w0 hreal.slots_nodup hmem hcur
    have hev_cur : evalMask w0 slots' cur = evalMask w0 slots cur :=
      evalMask_append_of_lt w0 slots dir hcur
    refine ⟨c, slots', by omega, by simp [c, hlen'], hnot_used, hfl_lt',
            fun _ hm => evalMask_append_of_lt w0 slots dir hm, hev_fl, ?_⟩
    refine {
      w0_lt := hreal.w0_lt
      slots_lt := hsl'
      slots_nodup := hnd'
      len_eq := by simp [hreal.len_eq]
      ranks_inc := hranks_inc'
      edges_valid := fun t ht => by
        by_cases htl : t < edges.length
        · have hv := hreal.edges_valid t htl
          have hge : (edges ++ [(cur, flipBit cur c)])[t]'ht = edges[t]'htl :=
            List.getElem_append_left htl
          have hgr : (ranks ++ [rkNew])[t]'(by simp [hreal.len_eq] at ht ⊢; exact ht) =
                     ranks[t]'(hreal.len_eq ▸ htl) :=
            List.getElem_append_left (hreal.len_eq ▸ htl)
          dsimp only; rw [hge, hgr]
          have ha' : (edges[t]'htl).1 < 2 ^ slots'.length := by rw [hlen', Nat.pow_succ]; have := hv.1; omega
          have hb' : (edges[t]'htl).2 < 2 ^ slots'.length := by rw [hlen', Nat.pow_succ]; have := hv.2.1; omega
          have hea : (⟨evalMask w0 slots' (edges[t]'htl).1, evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) =
                     ⟨evalMask w0 slots (edges[t]'htl).1, evalMask_lt hreal.w0_lt hreal.slots_lt _⟩ :=
            Fin.ext (evalMask_append_of_lt w0 slots dir hv.1)
          have heb : (⟨evalMask w0 slots' (edges[t]'htl).2, evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) =
                     ⟨evalMask w0 slots (edges[t]'htl).2, evalMask_lt hreal.w0_lt hreal.slots_lt _⟩ :=
            Fin.ext (evalMask_append_of_lt w0 slots dir hv.2.1)
          rw [hea, heb]; exact ⟨ha', hb', hv.2.2.1, hv.2.2.2⟩
        · have hteq : t = edges.length := by simp at ht; omega
          subst hteq
          have hge : (edges ++ [(cur, flipBit cur c)])[edges.length]'ht = (cur, flipBit cur c) := by simp
          have hgr : (ranks ++ [rkNew])[edges.length]'(by simp [hreal.len_eq]) = rkNew := by
            simp [← hreal.len_eq]
          dsimp only; rw [hge, hgr]; dsimp only
          have hea : (⟨evalMask w0 slots' cur, evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) = uFin :=
            Fin.ext hev_cur
          have heb : (⟨evalMask w0 slots' (flipBit cur c), evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) = vFin :=
            Fin.ext hev_fl
          rw [hea, heb]; exact ⟨hcur_lt', hfl_lt', hadj_uv, rfl⟩
    }

/-- Soundness of `checkFutCert` (`fuel = 4` matches 3 future edges, `futWs.length = 4`). -/
theorem checkFutCert_sound {d : Nat} {φ : EdgeOrdering (cubeGraph d)} {w0 : Nat}
    (fuel : Nat) :
    ∀ {slots : List Nat} {edges : List (Nat × Nat)} {ranks : List Nat}
      {cur : Nat} {cert : Q9Cert} {futWs : List (Fin (2 ^ d))},
      TraceRealized φ w0 slots edges ranks →
      cur < 2 ^ slots.length →
      checkFutCert fuel cur slots.length edges cert = true →
      IsIncTrail (cubeGraph d) φ futWs →
      fuel ≤ futWs.length →
      (match futWs with | [] => False | u :: _ => u.val = evalMask w0 slots cur) →
      (match futWs with
       | u :: v :: _ => ∀ r ∈ ranks, r < φ.rank u v
       | _ => True) →
      HasIncPath (cubeGraph d) φ 6 := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hchk; simp [checkFutCert] at hchk
  | succ fuel ih =>
    intro slots edges ranks cur cert futWs hreal hcur hchk htr hlen hhd hgt
    cases cert with
    | K vs ts =>
      unfold checkFutCert at hchk
      exact checkKill_sound hreal hchk
    | L9 _ _ _ _ => simp [checkFutCert] at hchk
    | B cs =>
      unfold checkFutCert at hchk
      match futWs, htr, hlen, hhd, hgt with
      | [], _, _, hhd', _ => exact False.elim hhd'
      | [_], _, hlen', _, _ =>
        exfalso
        have hall := List.all_eq_true.mp hchk slots.length (List.mem_range.mpr (Nat.lt_succ_self _))
        dsimp only at hall
        have hfl_ge : 2 ^ slots.length ≤ flipBit cur slots.length := by
          have hb : bitAt cur slots.length = false := by rw [bitAt_false_iff, Nat.div_eq_of_lt hcur]
          unfold flipBit; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        have hnot_u : edgeUsedBool edges cur (flipBit cur slots.length) = false := by
          cases hu : edgeUsedBool edges cur (flipBit cur slots.length) with
          | false => rfl
          | true =>
            exfalso; unfold edgeUsedBool at hu
            rcases List.any_eq_true.mp hu with ⟨e, he_mem, he_eq⟩
            rcases mem_exists_getElem he_mem with ⟨t, ht, hgt_e⟩
            have hv := hreal.edges_valid t ht; rw [hgt_e] at hv
            rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at he_eq
            rcases he_eq with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hb := beq_iff_eq.mp h2; have hlt2 := hv.2.1; rw [hb] at hlt2; omega
            · have ha := beq_iff_eq.mp h1; have hlt1 := hv.1; rw [ha] at hlt1; omega
        rw [hnot_u] at hall
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        have hf0 : fuel = 0 := by simp at hlen'; omega
        subst hf0
        cases hlu : lookupCert cs slots.length with
        | none => rw [hlu] at hall; simp at hall
        | some ch => rw [hlu] at hall; simp [checkFutCert] at hall
      | u :: v :: rest, htr', hlen', hhd', hgt' =>
        have hadj_uv : (cubeGraph d).adj u v = true := isIncTrail_head_adj htr'
        rcases (cubeGraph_adj_iff d u v).mp hadj_uv with ⟨dir, hdir, hv_eq⟩
        have hu_eq : u = ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩ :=
          Fin.ext hhd'
        have hv_eq_fin : v = ⟨flipBit (evalMask w0 slots cur) dir,
                              flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩ :=
          Fin.ext (by rw [hv_eq, hhd'])
        have hgt_ext : ∀ r ∈ ranks,
            r < φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                       ⟨flipBit (evalMask w0 slots cur) dir,
                        flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩ := by
          rw [← hu_eq, ← hv_eq_fin]; exact hgt'
        rcases traceRealized_extend hreal hcur hdir hgt_ext with
          ⟨c, slots', hc_lt, hsl_len, hnot_used, hfl_lt, _, hev_fl, hreal'⟩
        have hall := List.all_eq_true.mp hchk c (List.mem_range.mpr hc_lt)
        dsimp only at hall
        rw [hnot_used] at hall
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        cases hlu : lookupCert cs c with
        | none => rw [hlu] at hall; simp at hall
        | some ch =>
          rw [hlu, ← hsl_len] at hall
          have htr_tl : IsIncTrail (cubeGraph d) φ (v :: rest) := isIncTrail_tail htr'
          have hlen_tl : fuel ≤ (v :: rest).length := by simp at hlen' ⊢; omega
          have hhd_tl : v.val = evalMask w0 slots' (flipBit cur c) := by
            rw [hev_fl, hv_eq, hhd']
          have hgt_tl : match v :: rest with
              | a :: b :: _ => ∀ r ∈ ranks ++ [φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                                                      ⟨flipBit (evalMask w0 slots cur) dir,
                                                       flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩],
                                 r < φ.rank a b
              | _ => True := by
            cases rest with
            | nil => trivial
            | cons w tl2 =>
              intro r hr
              have hrv : φ.rank u v < φ.rank v w := htr'.2.1
              rcases List.mem_append.mp hr with h1 | h2
              · exact Nat.lt_trans (hgt' r h1) hrv
              · rw [List.mem_singleton] at h2; rw [h2, ← hu_eq, ← hv_eq_fin]; exact hrv
          exact ih hreal' hfl_lt hall htr_tl hlen_tl hhd_tl hgt_tl

private theorem getLastD_append_singleton (l : List Nat) (x : Nat) :
    (l ++ [x]).getLastD 0 = x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl2 => exact ih

private theorem isIncTrail_append_next {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {pre : List (Fin n)} {u v w : Fin n} {tl : List (Fin n)}
    (htr : IsIncTrail G φ ((pre ++ [u]) ++ v :: w :: tl)) :
    G.adj v w = true ∧ φ.rank u v < φ.rank v w := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append] at htr
    exact ⟨isIncTrail_head_adj htr.2.2, htr.2.1⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at htr
      exact ih (isIncTrail_tail htr)
    | cons b rest2 =>
      simp only [List.cons_append] at htr
      exact ih (isIncTrail_tail htr)

/-- Clean bundled conclusion property for `checkMainCert_walk` (avoids dependent `rw` motives). -/
def Q9TrailProp {d : Nat} (φ : EdgeOrdering (cubeGraph d)) (ws : List (Fin (2 ^ d))) : Prop :=
  ws.length ≤ 10 ∧
  (∀ (_h10 : ws.length = 10),
    ∃ (s : Nat) (_hs : s < 10),
      (s = 5 ∨ s = 6) ∧
      (ws.take s).Nodup ∧
      ws[s]'(by omega) ∈ ws.take s ∧
      ∀ (u1 u2 u3 : Fin (2 ^ d)),
        IsIncTrail (cubeGraph d) φ [ws[s - 1]'(by omega), u1, u2, u3] →
        φ.rank (ws[s - 1]'(by omega)) (ws[s]'(by omega)) <
        φ.rank (ws[s - 1]'(by omega)) u1 → False)

/-- Main certificate walk soundness: walking ANY increasing trail `preWs ++ sufWs` through a valid
`checkMainCert` when `(Q_d, φ)` avoids `6`-paths proves `(preWs ++ sufWs).length ≤ 10` AND gives the
full length-`9` rigidity + 3-step future-walk kill property! -/
private theorem checkMainCert_walk {d : Nat} {φ : EdgeOrdering (cubeGraph d)} {w0 : Nat}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6) (fuel : Nat) :
    ∀ {slots : List Nat} {verts : List Nat} {edges : List (Nat × Nat)} {ranks : List Nat}
      {cert : Q9Cert} {preWs sufWs : List (Fin (2 ^ d))}
      (hreal : TraceRealized φ w0 slots edges ranks)
      (_hvlen : verts.length = edges.length + 1)
      (_hvm : ∀ m ∈ verts, m < 2 ^ slots.length)
      (hplen : preWs.length = verts.length),
      (∀ (i : Nat) (hi : i < verts.length),
        (preWs[i]'(by omega)).val = evalMask w0 slots (verts[i]'hi)) →
      checkMainCert fuel verts slots.length edges cert = true →
      IsIncTrail (cubeGraph d) φ (preWs ++ sufWs) →
      (match sufWs with
       | [] => True
       | v :: _ =>
         let cur := verts.getLastD 0
         let u : Fin (2 ^ d) := ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
         (cubeGraph d).adj u v = true ∧ ∀ r ∈ ranks, r < φ.rank u v) →
      Q9TrailProp φ (preWs ++ sufWs) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hchk; simp [checkMainCert] at hchk
  | succ fuel ih =>
    intro slots verts edges ranks cert preWs sufWs hreal hvlen hvm hplen hpeq hchk htr hlink
    have hcur_eq : verts.getLastD 0 = verts[edges.length]'(by omega) := by
      have hne : verts ≠ [] := fun h => by rw [h] at hvlen; simp at hvlen
      have hgl : ∀ (l : List Nat) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
        intro l
        induction l with
        | nil => intro hl; exact absurd rfl hl
        | cons a tl ihl =>
          cases tl with
          | nil => intro _; rfl
          | cons b tl2 => intro _; exact ihl (by simp)
      rw [hgl verts hne, List.getLast_eq_getElem]
      have hidx : verts.length - 1 = edges.length := by omega
      simp only [hidx]
    have hcur_lt : verts.getLastD 0 < 2 ^ slots.length := by
      rw [hcur_eq]; exact hvm _ (List.getElem_mem _)
    have hpre_split : ∃ preInit : List (Fin (2 ^ d)),
        preWs = preInit ++ [⟨evalMask w0 slots (verts.getLastD 0),
                             evalMask_lt hreal.w0_lt hreal.slots_lt (verts.getLastD 0)⟩] := by
      have hne : preWs ≠ [] := fun h => by rw [h] at hplen; simp at hplen; omega
      cases hrev : preWs.reverse with
      | nil =>
        have : preWs = [] := by rw [← List.reverse_reverse preWs, hrev]; rfl
        exact absurd this hne
      | cons last tl =>
        refine ⟨tl.reverse, ?_⟩
        have h1 := congrArg List.reverse hrev
        rw [List.reverse_reverse, List.reverse_cons] at h1
        have hlast_eq : last = preWs[edges.length]'(by omega) := by
          have hlen_tl : tl.reverse.length = edges.length := by
            have h1l := congrArg List.length h1
            rw [List.length_append, List.length_singleton] at h1l
            omega
          have h2 := congrArg (fun l => l[edges.length]?) h1
          have hel : edges.length < preWs.length := by omega
          rw [List.getElem?_eq_getElem hel,
              List.getElem?_append_right (by omega), hlen_tl, Nat.sub_self] at h2
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
          exact h2.symm
        have hlast_fin : last = ⟨evalMask w0 slots (verts.getLastD 0),
                                 evalMask_lt hreal.w0_lt hreal.slots_lt (verts.getLastD 0)⟩ := by
          apply Fin.ext
          rw [hlast_eq, hpeq edges.length (by omega), hcur_eq]
        rw [← hlast_fin]; exact h1
    cases cert with
    | K vs ts =>
      unfold checkMainCert at hchk
      exact False.elim (hno (checkKill_sound hreal hchk))
    | L9 s nsPref fut ext =>
      unfold checkMainCert at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨he9, hv10⟩, hs56⟩, hns_le⟩, hall_pref⟩, hed_pref⟩, hnd_s_b⟩, hmatch_fut⟩, hext_chk⟩
      cases sufWs with
      | nil =>
        simp only [List.append_nil]
        refine ⟨by omega, fun _ => ?_⟩
        have hs_lt10 : s < 10 := by omega
        have hs_ltv : s < verts.length := by omega
        have hsm1_ltv : s - 1 < verts.length := by omega
        rw [List.getElem?_eq_getElem hsm1_ltv, List.getElem?_eq_getElem hs_ltv] at hmatch_fut
        dsimp only at hmatch_fut
        simp only [Bool.and_eq_true] at hmatch_fut
        rcases hmatch_fut with ⟨⟨hmem_s, hedge_last⟩, hfut_chk⟩
        have hnd_vs : (verts.take s).Nodup := nodup_of_nodupNatBool hnd_s_b
        have hpre_take : preWs.take s = (verts.take s).map (fun m =>
            (⟨evalMask w0 slots m, evalMask_lt hreal.w0_lt hreal.slots_lt m⟩ : Fin (2 ^ d))) := by
          apply List.ext_getElem
          · simp [List.length_take, hplen, hvlen]
          · intro i hi1 hi2
            rw [List.getElem_take, List.getElem_map, List.getElem_take]
            have hiv : i < verts.length := by rw [List.length_take] at hi1; omega
            exact Fin.ext (hpeq i hiv)
        have hnd_pre : (preWs.take s).Nodup := by
          rw [hpre_take]
          have hgen : ∀ l : List Nat, l.Nodup → (∀ m ∈ l, m < 2 ^ slots.length) →
              (l.map (fun m => (⟨evalMask w0 slots m, evalMask_lt hreal.w0_lt hreal.slots_lt m⟩ : Fin (2 ^ d)))).Nodup := by
            intro l hl hlt
            induction l with
            | nil => exact List.nodup_nil
            | cons a tl ih' =>
              rcases List.nodup_cons.mp hl with ⟨hna, htl⟩
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ih' htl (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
              intro hm
              rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
              have hab : b = a := evalMask_inj w0 hreal.slots_nodup
                (hlt b (List.mem_cons_of_mem a hb)) (hlt a (List.mem_cons_self ..)) (congrArg Fin.val hfb)
              exact hna (hab ▸ hb)
          exact hgen (verts.take s) hnd_vs (fun m hm => hvm m (List.mem_of_mem_take hm))
        have hmem_pre : preWs[s]'(by omega) ∈ preWs.take s := by
          rcases List.any_eq_true.mp hmem_s with ⟨x, hx_mem, hx_eq⟩
          have hxe : x = verts[s]'hs_ltv := beq_iff_eq.mp hx_eq
          rw [hpre_take, List.mem_map]
          refine ⟨x, hx_mem, ?_⟩
          apply Fin.ext; dsimp only; rw [hxe, ← hpeq s hs_ltv]
        refine ⟨s, hs_lt10, hs56, hnd_pre, hmem_pre, ?_⟩
        intro u1 u2 u3 htr_fut hrk_fut
        let slP := slots.take nsPref
        let edP := edges.take s
        let rkP := ranks.take s
        have hslP_len : slP.length = nsPref := by simp [slP, List.length_take, hns_le]
        have hslP_lt : ∀ dir ∈ slP, dir < d := fun dir hd => hreal.slots_lt dir (List.mem_of_mem_take hd)
        have hslP_nd : slP.Nodup := hreal.slots_nodup.sublist (List.take_sublist nsPref slots)
        have hedP_len : edP.length = s := by simp [edP, List.length_take, he9]; omega
        have hrkP_len : rkP.length = edP.length := by
          simp [rkP, edP, List.length_take, hreal.len_eq]
        have hrkP_inc : List.Pairwise (· < ·) rkP :=
          hreal.ranks_inc.sublist (List.take_sublist s ranks)
        have hedP_bd : ∀ (t : Nat) (ht : t < edP.length),
            (edP[t]'ht).1 < 2 ^ nsPref ∧ (edP[t]'ht).2 < 2 ^ nsPref := by
          intro t ht
          have hm := List.all_eq_true.mp hed_pref (edP[t]'ht) (List.getElem_mem _)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          exact hm
        have hrealP : TraceRealized φ w0 slP edP rkP := {
          w0_lt := hreal.w0_lt
          slots_lt := hslP_lt
          slots_nodup := hslP_nd
          len_eq := hrkP_len
          ranks_inc := hrkP_inc
          edges_valid := fun t ht => by
            have hts : t < edges.length := by omega
            have hv := hreal.edges_valid t hts
            have hbd := hedP_bd t ht
            have hge : edP[t]'ht = edges[t]'hts := List.getElem_take
            have hgr : rkP[t]'(hrkP_len ▸ ht) = ranks[t]'(hreal.len_eq ▸ hts) := List.getElem_take
            have ha_lt : (edP[t]'ht).1 < 2 ^ slP.length := by rw [hslP_len]; exact hbd.1
            have hb_lt : (edP[t]'ht).2 < 2 ^ slP.length := by rw [hslP_len]; exact hbd.2
            have hea : (⟨evalMask w0 slP (edP[t]'ht).1, evalMask_lt hreal.w0_lt hslP_lt _⟩ : Fin (2 ^ d)) =
                       ⟨evalMask w0 slots (edges[t]'hts).1, evalMask_lt hreal.w0_lt hreal.slots_lt _⟩ := by
              apply Fin.ext; dsimp only; rw [hge]
              exact (evalMask_take_of_lt w0 slots (hge ▸ hbd.1)).symm
            have heb : (⟨evalMask w0 slP (edP[t]'ht).2, evalMask_lt hreal.w0_lt hslP_lt _⟩ : Fin (2 ^ d)) =
                       ⟨evalMask w0 slots (edges[t]'hts).2, evalMask_lt hreal.w0_lt hreal.slots_lt _⟩ := by
              apply Fin.ext; dsimp only; rw [hge]
              exact (evalMask_take_of_lt w0 slots (hge ▸ hbd.2)).symm
            dsimp only; rw [hea, heb, hgr]
            exact ⟨ha_lt, hb_lt, hv.2.2.1, hv.2.2.2⟩
        }
        have hv_sm1_lt : verts[s - 1]'hsm1_ltv < 2 ^ slP.length := by
          rw [hslP_len]
          have hm : verts[s - 1]'hsm1_ltv ∈ verts.take (s + 1) := by
            have : (verts.take (s + 1))[s - 1]'(by rw [List.length_take]; omega) = verts[s - 1]'hsm1_ltv :=
              List.getElem_take
            rw [← this]; exact List.getElem_mem _
          exact of_decide_eq_true (List.all_eq_true.mp hall_pref _ hm)
        have hhd_fut : (preWs[s - 1]'(by omega)).val = evalMask w0 slP (verts[s - 1]'hsm1_ltv) := by
          rw [hpeq (s - 1) hsm1_ltv]
          exact evalMask_take_of_lt w0 slots (by rw [← hslP_len]; exact hv_sm1_lt)
        have hrk_last : ranks[s - 1]'(by rw [hreal.len_eq]; omega) =
                        φ.rank (preWs[s - 1]'(by omega)) (preWs[s]'(by omega)) := by
          have hsm1_e : s - 1 < edges.length := by omega
          unfold checkEdgeMatch at hedge_last
          rw [List.getElem?_eq_getElem hsm1_e] at hedge_last
          dsimp only at hedge_last
          have hv := hreal.edges_valid (s - 1) hsm1_e
          rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hedge_last
          rcases hedge_last with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha := beq_iff_eq.mp h1; have hb := beq_iff_eq.mp h2
            rw [← hv.2.2.2]; congr 1
            · apply Fin.ext; dsimp only; rw [ha, ← hpeq (s - 1) hsm1_ltv]
            · apply Fin.ext; dsimp only; rw [hb, ← hpeq s hs_ltv]
          · have ha := beq_iff_eq.mp h1; have hb := beq_iff_eq.mp h2
            rw [← hv.2.2.2, φ.symm]; congr 1
            · apply Fin.ext; dsimp only; rw [hb, ← hpeq (s - 1) hsm1_ltv]
            · apply Fin.ext; dsimp only; rw [ha, ← hpeq s hs_ltv]
        have hgt_fut : ∀ r ∈ rkP, r < φ.rank (preWs[s - 1]'(by omega)) u1 := by
          intro r hr
          rcases mem_exists_getElem hr with ⟨i, hi, hri⟩
          have his : i < s := by omega
          have hi_r : i < ranks.length := by rw [hreal.len_eq]; omega
          have hget : rkP[i]'hi = ranks[i]'hi_r := List.getElem_take
          rw [← hri, hget]
          by_cases heq : i = s - 1
          · subst heq; rw [hrk_last]; exact hrk_fut
          · have hlt_idx : i < s - 1 := by omega
            have hlt_r := pairwise_lt_getElem hreal.ranks_inc hi_r (by rw [hreal.len_eq]; omega) hlt_idx
            rw [hrk_last] at hlt_r
            exact Nat.lt_trans hlt_r hrk_fut
        rw [← hslP_len] at hfut_chk
        exact hno (checkFutCert_sound 4 hrealP hv_sm1_lt hfut_chk htr_fut (by simp) hhd_fut hgt_fut)
      | cons v sufTl =>
        exfalso
        rcases hlink with ⟨hadj_uv, hgt_uv⟩
        let cur := verts.getLastD 0
        rcases (cubeGraph_adj_iff d _ v).mp hadj_uv with ⟨dir, hdir, hv_eq⟩
        have hv_fin : v = ⟨flipBit (evalMask w0 slots cur) dir,
                           flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩ :=
          Fin.ext hv_eq
        have hgt_ext : ∀ r ∈ ranks,
            r < φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                       ⟨flipBit (evalMask w0 slots cur) dir,
                        flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩ := by
          rw [← hv_fin]; exact hgt_uv
        rcases traceRealized_extend hreal hcur_lt hdir hgt_ext with
          ⟨c, slots', hc_lt, hsl_len, hnot_used, hfl_lt, hpres, hev_fl, hreal'⟩
        have hall := List.all_eq_true.mp hext_chk c (List.mem_range.mpr hc_lt)
        rw [hnot_used] at hall
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        cases hlu : lookupCert ext c with
        | none => rw [hlu] at hall; simp at hall
        | some ch =>
          rw [hlu, ← hsl_len] at hall
          have hpre_eq : (preWs ++ [v]) ++ sufTl = preWs ++ (v :: sufTl) := by simp [List.append_assoc]
          have htr' : IsIncTrail (cubeGraph d) φ ((preWs ++ [v]) ++ sufTl) := by rw [hpre_eq]; exact htr
          have hvm' : ∀ m ∈ verts ++ [flipBit cur c], m < 2 ^ slots'.length := by
            intro m hm
            rcases List.mem_append.mp hm with h1 | h2
            · have hle_sl : slots.length ≤ slots'.length := by
                rw [hsl_len]; by_cases hc : (c == slots.length) = true <;> simp [hc]
              exact Nat.lt_of_lt_of_le (hvm m h1) (Nat.pow_le_pow_right (by omega) hle_sl)
            · rw [List.mem_singleton] at h2; subst h2; exact hfl_lt
          have hpeq' : ∀ (i : Nat) (hi : i < (verts ++ [flipBit cur c]).length),
              ((preWs ++ [v])[i]'(by simp [hplen] at hi ⊢; omega)).val =
              evalMask w0 slots' ((verts ++ [flipBit cur c])[i]'hi) := by
            intro i hi
            by_cases hil : i < verts.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hil,
                  hpeq i hil, hpres _ (hvm _ (List.getElem_mem _))]
            · have hieq : i = verts.length := by simp at hi; omega
              subst hieq
              have h1 : (preWs ++ [v])[verts.length]'(by simp [hplen]) = v := by simp [← hplen]
              have h2 : (verts ++ [flipBit cur c])[verts.length]'hi = flipBit cur c := by simp
              rw [h1, h2, hev_fl, hv_eq]
          have hlast_c : (verts ++ [flipBit cur c]).getLastD 0 = flipBit cur c :=
            getLastD_append_singleton verts (flipBit cur c)
          cases sufTl with
          | nil =>
            have hres := (ih hreal' (by simp [hvlen]) hvm' (by simp [hplen]) hpeq' hall htr' trivial).1
            rw [hpre_eq, List.length_append, List.length_cons] at hres
            omega
          | cons w tl2 =>
            have hlink' :
                let cur' := (verts ++ [flipBit cur c]).getLastD 0
                let u' : Fin (2 ^ d) := ⟨evalMask w0 slots' cur', evalMask_lt hreal'.w0_lt hreal'.slots_lt cur'⟩
                (cubeGraph d).adj u' w = true ∧
                ∀ r ∈ ranks ++ [φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                                       ⟨flipBit (evalMask w0 slots cur) dir,
                                        flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩],
                  r < φ.rank u' w := by
              dsimp only
              have hu'_eq : (⟨evalMask w0 slots' ((verts ++ [flipBit cur c]).getLastD 0),
                              evalMask_lt hreal'.w0_lt hreal'.slots_lt _⟩ : Fin (2 ^ d)) = v :=
                Fin.ext (by dsimp only; rw [hlast_c, hev_fl, hv_eq])
              rw [hu'_eq]
              rcases hpre_split with ⟨preInit, hpi⟩
              rw [hpi] at htr
              have hnext := isIncTrail_append_next htr
              refine ⟨hnext.1, fun r hr => ?_⟩
              rcases List.mem_append.mp hr with h1 | h2
              · exact Nat.lt_trans (hgt_uv r h1) hnext.2
              · rw [List.mem_singleton] at h2; rw [h2, ← hv_fin]; exact hnext.2
            have hres := (ih hreal' (by simp [hvlen]) hvm' (by simp [hplen]) hpeq' hall htr' hlink').1
            rw [hpre_eq, List.length_append, List.length_cons] at hres
            omega
    | B cs =>
      unfold checkMainCert at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨he_lt9, hcs_chk⟩
      cases sufWs with
      | nil =>
        simp only [List.append_nil]
        exact ⟨by omega, fun h10 => by omega⟩
      | cons v sufTl =>
        rcases hlink with ⟨hadj_uv, hgt_uv⟩
        let cur := verts.getLastD 0
        rcases (cubeGraph_adj_iff d _ v).mp hadj_uv with ⟨dir, hdir, hv_eq⟩
        have hv_fin : v = ⟨flipBit (evalMask w0 slots cur) dir,
                           flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩ :=
          Fin.ext hv_eq
        have hgt_ext : ∀ r ∈ ranks,
            r < φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                       ⟨flipBit (evalMask w0 slots cur) dir,
                        flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩ := by
          rw [← hv_fin]; exact hgt_uv
        rcases traceRealized_extend hreal hcur_lt hdir hgt_ext with
          ⟨c, slots', hc_lt, hsl_len, hnot_used, hfl_lt, hpres, hev_fl, hreal'⟩
        have hall := List.all_eq_true.mp hcs_chk c (List.mem_range.mpr hc_lt)
        rw [hnot_used] at hall
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        cases hlu : lookupCert cs c with
        | none => rw [hlu] at hall; simp at hall
        | some ch =>
          rw [hlu, ← hsl_len] at hall
          have hpre_eq : (preWs ++ [v]) ++ sufTl = preWs ++ (v :: sufTl) := by simp [List.append_assoc]
          have htr' : IsIncTrail (cubeGraph d) φ ((preWs ++ [v]) ++ sufTl) := by rw [hpre_eq]; exact htr
          have hvm' : ∀ m ∈ verts ++ [flipBit cur c], m < 2 ^ slots'.length := by
            intro m hm
            rcases List.mem_append.mp hm with h1 | h2
            · have hle_sl : slots.length ≤ slots'.length := by
                rw [hsl_len]; by_cases hc : (c == slots.length) = true <;> simp [hc]
              exact Nat.lt_of_lt_of_le (hvm m h1) (Nat.pow_le_pow_right (by omega) hle_sl)
            · rw [List.mem_singleton] at h2; subst h2; exact hfl_lt
          have hpeq' : ∀ (i : Nat) (hi : i < (verts ++ [flipBit cur c]).length),
              ((preWs ++ [v])[i]'(by simp [hplen] at hi ⊢; omega)).val =
              evalMask w0 slots' ((verts ++ [flipBit cur c])[i]'hi) := by
            intro i hi
            by_cases hil : i < verts.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hil,
                  hpeq i hil, hpres _ (hvm _ (List.getElem_mem _))]
            · have hieq : i = verts.length := by simp at hi; omega
              subst hieq
              have h1 : (preWs ++ [v])[verts.length]'(by simp [hplen]) = v := by simp [← hplen]
              have h2 : (verts ++ [flipBit cur c])[verts.length]'hi = flipBit cur c := by simp
              rw [h1, h2, hev_fl, hv_eq]
          have hlast_c : (verts ++ [flipBit cur c]).getLastD 0 = flipBit cur c :=
            getLastD_append_singleton verts (flipBit cur c)
          cases sufTl with
          | nil =>
            have hres := ih hreal' (by simp [hvlen]) hvm' (by simp [hplen]) hpeq' hall htr' trivial
            rw [hpre_eq] at hres; exact hres
          | cons w tl2 =>
            have hlink' :
                let cur' := (verts ++ [flipBit cur c]).getLastD 0
                let u' : Fin (2 ^ d) := ⟨evalMask w0 slots' cur', evalMask_lt hreal'.w0_lt hreal'.slots_lt cur'⟩
                (cubeGraph d).adj u' w = true ∧
                ∀ r ∈ ranks ++ [φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                                       ⟨flipBit (evalMask w0 slots cur) dir,
                                        flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩],
                  r < φ.rank u' w := by
              dsimp only
              have hu'_eq : (⟨evalMask w0 slots' ((verts ++ [flipBit cur c]).getLastD 0),
                              evalMask_lt hreal'.w0_lt hreal'.slots_lt _⟩ : Fin (2 ^ d)) = v :=
                Fin.ext (by dsimp only; rw [hlast_c, hev_fl, hv_eq])
              rw [hu'_eq]
              rcases hpre_split with ⟨preInit, hpi⟩
              rw [hpi] at htr
              have hnext := isIncTrail_append_next htr
              refine ⟨hnext.1, fun r hr => ?_⟩
              rcases List.mem_append.mp hr with h1 | h2
              · exact Nat.lt_trans (hgt_uv r h1) hnext.2
              · rw [List.mem_singleton] at h2; rw [h2, ← hv_fin]; exact hnext.2
            have hres := ih hreal' (by simp [hvlen]) hvm' (by simp [hplen]) hpeq' hall htr' hlink'
            rw [hpre_eq] at hres; exact hres

/-- Top-level specialization of `checkMainCert_walk` to ANY increasing trail `ws` in `(cubeGraph d, φ)`! -/
theorem cube_trail_q9_properties {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6) {ws : List (Fin (2 ^ d))}
    (htr : IsIncTrail (cubeGraph d) φ ws) :
    ws.length ≤ 10 ∧
    (∀ (h10 : ws.length = 10),
      ∃ (s : Nat) (_hs : s < 10),
        (s = 5 ∨ s = 6) ∧
        (ws.take s).Nodup ∧
        ws[s]'(by omega) ∈ ws.take s ∧
        ∀ (u1 u2 u3 : Fin (2 ^ d)),
          IsIncTrail (cubeGraph d) φ [ws[s - 1]'(by omega), u1, u2, u3] →
          φ.rank (ws[s - 1]'(by omega)) (ws[s]'(by omega)) <
          φ.rank (ws[s - 1]'(by omega)) u1 → False) := by
  cases ws with
  | nil => exact False.elim htr
  | cons u tl =>
    have hreal0 : TraceRealized φ u.val [] [] [] := {
      w0_lt := u.isLt
      slots_lt := fun _ h => by simp at h
      slots_nodup := List.nodup_nil
      len_eq := rfl
      ranks_inc := List.Pairwise.nil
      edges_valid := fun _ h => by simp at h
    }
    have hpeq0 : ∀ (i : Nat) (hi : i < ([0] : List Nat).length),
        (([u] : List (Fin (2 ^ d)))[i]'(by simpa using hi)).val =
        evalMask u.val [] (([0] : List Nat)[i]'hi) := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rfl
    cases tl with
    | nil =>
      exact ⟨by simp, fun h => by simp at h⟩
    | cons v tl2 =>
      have hlink0 :
          let cur := ([0] : List Nat).getLastD 0
          let u0 : Fin (2 ^ d) := ⟨evalMask u.val [] cur, evalMask_lt hreal0.w0_lt hreal0.slots_lt cur⟩
          (cubeGraph d).adj u0 v = true ∧ ∀ r ∈ ([] : List Nat), r < φ.rank u0 v := by
        dsimp only
        have hu0 : (⟨evalMask u.val [] (([0] : List Nat).getLastD 0),
                     evalMask_lt hreal0.w0_lt hreal0.slots_lt _⟩ : Fin (2 ^ d)) = u := Fin.ext rfl
        rw [hu0]
        exact ⟨isIncTrail_head_adj htr, fun _ h => by simp at h⟩
      have hres := checkMainCert_walk hno 12 hreal0 rfl (by simp) rfl hpeq0 q9Cert_valid
        (by simpa using htr) hlink0
      exact hres

/-! ## Extracting 3 Future Steps After `e_*` and Closing `f(Q_9) ≥ 6`! -/

private theorem isRevIncTrail_next3_after_step {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ex : List (Fin n)} {b a : Fin n} {rest : List (Fin n)}
    (htr : IsRevIncTrail G φ (ex ++ b :: a :: rest)) (hlen : 3 ≤ ex.length) :
    ∃ u1 u2 u3 : Fin n,
      IsIncTrail G φ [b, u1, u2, u3] ∧ φ.rank a b < φ.rank b u1 := by
  induction ex with
  | nil => simp at hlen
  | cons x tl ih =>
    cases tl with
    | nil => simp at hlen
    | cons y tl2 =>
      cases tl2 with
      | nil => simp at hlen
      | cons z tl3 =>
        cases tl3 with
        | nil =>
          simp only [List.cons_append, List.nil_append] at htr
          rcases htr with ⟨a23, r23, a12, r12, a01, r01, _⟩
          exact ⟨z, y, x, ⟨a01, r12, a12, r23, a23⟩, r01⟩
        | cons w tl4 =>
          simp only [List.cons_append] at htr
          exact ih htr.2.2 (by simp)

private theorem nodup_rev_iff {α : Type} (l : List α) : l.reverse.Nodup ↔ l.Nodup := by
  have hfwd : ∀ (xs : List α), xs.Nodup → xs.reverse.Nodup := by
    intro xs h
    induction xs with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
      rcases List.nodup_cons.mp h with ⟨hna, htl⟩
      rw [List.reverse_cons, List.nodup_append]
      refine ⟨ih htl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy heq => ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst heq
      exact hna (List.mem_reverse.mp hx)
  exact ⟨fun h => by have := hfwd l.reverse h; rwa [List.reverse_reverse] at this, hfwd l⟩

private theorem not_nodup_take_succ_of_mem_take {α : Type} {l : List α} {s : Nat}
    (hs : s < l.length) (hmem : l[s]'hs ∈ l.take s) :
    ¬ (l.take (s + 1)).Nodup := by
  intro hnd
  have htk : l.take (s + 1) = l.take s ++ [l[s]'hs] := List.take_succ_eq_append_getElem hs
  rw [htk, List.nodup_append] at hnd
  exact hnd.2.2 (l[s]'hs) hmem (l[s]'hs) (List.mem_singleton_self _) rfl

private theorem prefix_take_of_le {α : Type} {p l : List α} {k : Nat}
    (hpref : p <+: l) (hle : p.length ≤ k) : p <+: l.take k := by
  rcases hpref with ⟨suf, hsuf⟩
  refine ⟨suf.take (k - p.length), ?_⟩
  have htk := congrArg (List.take k) hsuf
  rw [List.take_append, List.take_of_length_le hle] at htk
  exact htk

private theorem take_prefix_of_ge {α : Type} {p l : List α} {k : Nat}
    (hpref : p <+: l) (hge : k ≤ p.length) : l.take k <+: p := by
  rcases hpref with ⟨suf, hsuf⟩
  rw [← hsuf, List.take_append_of_le_length hge]
  exact List.take_prefix k p

/-- Partner runner at the minimum-rank repeat edge `e_*` in any `Q_d` where all GK trails have
length `9` MUST ALSO repeat (double-blocked)! Parameterized by abstract `d : Nat` to keep
`sortedEdges (cubeGraph d)` completely symbolic during elaboration. -/
theorem partner_must_also_repeat_q9 {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6)
    {pre post : List (Fin (2 ^ d) × Fin (2 ^ d))} {e : Fin (2 ^ d) × Fin (2 ^ d)}
    (hsplit : sortedEdges (cubeGraph d) φ = pre ++ e :: post)
    (hnd_pre : ∀ r : Fin (2 ^ d), ((gkRun pre).revTrail r).Nodup)
    (hlen_all : ∀ r : Fin (2 ^ d), ((gkRun (sortedEdges (cubeGraph d) φ)).revTrail r).length = 10)
    {u v : Fin (2 ^ d)} (he_eq : (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1))
    (hvp : v ∈ (gkRun pre).revTrail ((gkRun pre).atVert u)) :
    u ∈ (gkRun pre).revTrail ((gkRun pre).atVert v) := by
  have hsort_all := sortedEdges_isSortedByRank (cubeGraph d) φ
  rw [hsplit] at hsort_all
  have hsort_pre : IsSortedByRank (cubeGraph d) φ pre :=
    ⟨fun x hx => hsort_all.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp hsort_all.2).1⟩
  have hpinv_pre := gkRun_inv hsort_pre
  have hginv_all := gkRun_inv (sortedEdges_isSortedByRank (cubeGraph d) φ)
  have he_lt : e.1.val < e.2.val := (hsort_all.1 e (by simp)).1
  have huv : u ≠ v := by
    rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h; have := congrArg Fin.val h; omega
    · intro h; have := congrArg Fin.val h; omega
  let st := gkRun pre
  let p := st.atVert u
  let q := st.atVert v
  have hpq : p ≠ q := fun h => huv (by
    have h1 := hpinv_pre.loc_atVert u; have h2 := hpinv_pre.loc_atVert v
    change st.loc p = u at h1; change st.loc q = v at h2; rw [h] at h1; exact h1.symm.trans h2)
  have hstep_p : (gkStep st e).revTrail p = v :: st.revTrail p := by
    unfold gkStep; dsimp only
    rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [upd2_eq1]
    · rw [upd2_eq2 _ hpq.symm]
  have hstep_q : (gkStep st e).revTrail q = u :: st.revTrail q := by
    unfold gkStep; dsimp only
    rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [upd2_eq2 _ hpq]
    · rw [upd2_eq1]
  have hfold : gkRun (sortedEdges (cubeGraph d) φ) = post.foldl gkStep (gkStep st e) := by
    unfold gkRun; rw [hsplit, List.foldl_append, List.foldl_cons]; rfl
  rcases gkRun_foldl_suffix post (gkStep st e) p with ⟨ex_p, hex_p⟩
  rw [← hfold, hstep_p] at hex_p
  let wsp := ((gkRun (sortedEdges (cubeGraph d) φ)).revTrail p).reverse
  have hwsp_len : wsp.length = 10 := by dsimp only [wsp]; rw [List.length_reverse]; exact hlen_all p
  have hwsp_tr : IsIncTrail (cubeGraph d) φ wsp :=
    isIncTrail_reverse_of_isRevIncTrail (hginv_all.isRevTrail p)
  rcases (cube_trail_q9_properties hno hwsp_tr).2 hwsp_len with ⟨sp, hsp_lt, hsp56, hsp_nd, hsp_mem, hsp_kill⟩
  have hpref_vp : (v :: st.revTrail p).reverse <+: wsp := by
    dsimp only [wsp]; rw [hex_p, List.reverse_append]; exact List.prefix_append _ _
  have hpref_p : (st.revTrail p).reverse <+: wsp := by
    have h1 : (st.revTrail p).reverse <+: (v :: st.revTrail p).reverse := by
      rw [List.reverse_cons]; exact List.prefix_append _ _
    exact h1.trans hpref_vp
  have hlen_stp : (st.revTrail p).length = sp := by
    have hge : sp ≤ (st.revTrail p).length := by
      by_cases hc : sp ≤ (st.revTrail p).length
      · exact hc
      · exfalso
        have hle_vp : (v :: st.revTrail p).reverse.length ≤ sp := by rw [List.length_reverse]; simp; omega
        have hsub := prefix_take_of_le hpref_vp hle_vp
        have hnd_vp : (v :: st.revTrail p).Nodup := (nodup_rev_iff _).mp (hsp_nd.sublist hsub.sublist)
        exact (List.nodup_cons.mp hnd_vp).1 hvp
    have hle : (st.revTrail p).length ≤ sp := by
      by_cases hc : (st.revTrail p).length ≤ sp
      · exact hc
      · exfalso
        have hge_p : sp + 1 ≤ (st.revTrail p).reverse.length := by rw [List.length_reverse]; omega
        have hsub := take_prefix_of_ge hpref_p hge_p
        have hnd_tk : (wsp.take (sp + 1)).Nodup :=
          ((nodup_rev_iff _).mpr (hnd_pre p)).sublist hsub.sublist
        exact not_nodup_take_succ_of_mem_take (by omega) hsp_mem hnd_tk
    omega
  have hvp_eq_take : (v :: st.revTrail p).reverse = wsp.take (sp + 1) := by
    rcases hpref_vp with ⟨suf, hsuf⟩
    have hl : (v :: st.revTrail p).reverse.length = sp + 1 := by rw [List.length_reverse]; simp [hlen_stp]
    rw [← hsuf, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hv_eq_wsp : v = wsp[sp]'(by omega) := by
    have h1 := congrArg (fun l => l[sp]?) hvp_eq_take
    rw [List.reverse_cons, List.getElem?_append_right (by rw [List.length_reverse]; omega),
        List.length_reverse, hlen_stp, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega : sp < wsp.length)] at h1
    simp only [Option.some.injEq] at h1; exact h1
  have hu_eq_wsp : u = wsp[sp - 1]'(by omega) := by
    have hhd : ∃ rp, st.revTrail p = u :: rp := by
      cases h : st.revTrail p with
      | nil => have := hpinv_pre.head_eq_loc p; rw [h] at this; simp at this
      | cons x tl =>
        have := hpinv_pre.head_eq_loc p; rw [h, hpinv_pre.loc_atVert u] at this
        simp only [List.head?_cons, Option.some.injEq] at this
        exact ⟨tl, by rw [this]⟩
    rcases hhd with ⟨rp, hrp⟩
    have hrp_len : rp.length = sp - 1 := by have := congrArg List.length hrp; simp at this; omega
    have h1 := congrArg (fun l => l[sp - 1]?) hvp_eq_take
    rw [List.reverse_cons, hrp, List.reverse_cons, List.append_assoc,
        List.getElem?_append_right (by rw [List.length_reverse, hrp_len]; omega),
        List.length_reverse, hrp_len, Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega : sp - 1 < wsp.length)] at h1
    simp only [Option.some.injEq] at h1; exact h1
  rcases gkRun_foldl_suffix post (gkStep st e) q with ⟨ex_q, hex_q⟩
  rw [← hfold, hstep_q] at hex_q
  let wsq := ((gkRun (sortedEdges (cubeGraph d) φ)).revTrail q).reverse
  have hwsq_len : wsq.length = 10 := by dsimp only [wsq]; rw [List.length_reverse]; exact hlen_all q
  have hwsq_tr : IsIncTrail (cubeGraph d) φ wsq :=
    isIncTrail_reverse_of_isRevIncTrail (hginv_all.isRevTrail q)
  rcases (cube_trail_q9_properties hno hwsq_tr).2 hwsq_len with ⟨sq, hsq_lt, hsq56, _, hsq_mem, _⟩
  by_cases huq : u ∈ st.revTrail q
  · exact huq
  · exfalso
    have hnd_uq : (u :: st.revTrail q).Nodup := List.nodup_cons.mpr ⟨huq, hnd_pre q⟩
    have hpref_uq : (u :: st.revTrail q).reverse <+: wsq := by
      dsimp only [wsq]; rw [hex_q, List.reverse_append]; exact List.prefix_append _ _
    have hlen_uq : (u :: st.revTrail q).length ≤ sq := by
      by_cases hc : (u :: st.revTrail q).length ≤ sq
      · exact hc
      · exfalso
        have hge_q : sq + 1 ≤ (u :: st.revTrail q).reverse.length := by rw [List.length_reverse]; omega
        have hsub := take_prefix_of_ge hpref_uq hge_q
        have hnd_tk : (wsq.take (sq + 1)).Nodup :=
          ((nodup_rev_iff _).mpr hnd_uq).sublist hsub.sublist
        exact not_nodup_take_succ_of_mem_take (by omega) hsq_mem hnd_tk
    have hex_q_ge3 : 3 ≤ ex_q.length := by
      have hl := congrArg List.length hex_q
      rw [hlen_all q, List.length_append] at hl
      omega
    have hstq_hd : ∃ rq, st.revTrail q = v :: rq := by
      cases h : st.revTrail q with
      | nil => have := hpinv_pre.head_eq_loc q; rw [h] at this; simp at this
      | cons x tl =>
        have := hpinv_pre.head_eq_loc q; rw [h, hpinv_pre.loc_atVert v] at this
        simp only [List.head?_cons, Option.some.injEq] at this
        exact ⟨tl, by rw [this]⟩
    rcases hstq_hd with ⟨rq, hrq⟩
    have htr_q_rev := hginv_all.isRevTrail q
    rw [hex_q, hrq] at htr_q_rev
    rcases isRevIncTrail_next3_after_step htr_q_rev hex_q_ge3 with ⟨u1, u2, u3, htr3, hrk3⟩
    rw [hu_eq_wsp] at htr3 hrk3
    rw [hv_eq_wsp, φ.symm] at hrk3
    exact hsp_kill u1 u2 u3 htr3 hrk3

/-! ## Main Theorem 2: Exact Zero-Slack Breaking `f(Q_9) ≥ 6` and `f(Q_d) ≥ 6` (`d ≥ 9`)! -/

private theorem altitude_cube_ge_6_of_eq9 {d : Nat} (hd : d = 9) :
    HasAltitudeGe (cubeGraph d) 6 := by
  intro φ
  by_cases hhas : HasIncPath (cubeGraph d) φ 6
  · exact hhas
  · exfalso
    let gkF := gkRun (sortedEdges (cubeGraph d) φ)
    have hginv := gkRun_inv (sortedEdges_isSortedByRank (cubeGraph d) φ)
    have hle9 : ∀ r : Fin (2 ^ d), (gkF.revTrail r).length - 1 ≤ 9 := fun r => by
      have htr : IsIncTrail (cubeGraph d) φ (gkF.revTrail r).reverse :=
        isIncTrail_reverse_of_isRevIncTrail (hginv.isRevTrail r)
      have hlen : (gkF.revTrail r).reverse.length ≤ 10 :=
        (cube_trail_q9_properties hhas htr).1
      rw [List.length_reverse] at hlen; omega
    have hsum9 : sumFin (2 ^ d) (fun r => (gkF.revTrail r).length - 1) = 2 ^ d * 9 := by
      rw [hginv.sum_len, sortedEdges_length, SimpleGraph.two_edgeCount_of_regular (cubeGraph_regular d), hd]
    have hall9 : ∀ r : Fin (2 ^ d), (gkF.revTrail r).length - 1 = 9 :=
      sumFin_le_of_eq_all hle9 hsum9
    have hall10 : ∀ r : Fin (2 ^ d), (gkF.revTrail r).length = 10 := fun r => by
      have := hall9 r; omega
    have hfail : ¬ ∀ r : Fin (2 ^ d), (gkF.revTrail r).Nodup := by
      intro hnd
      let r0 : Fin (2 ^ d) := ⟨0, pow2_pos d⟩
      have htr0 : IsIncTrail (cubeGraph d) φ (gkF.revTrail r0).reverse :=
        isIncTrail_reverse_of_isRevIncTrail (hginv.isRevTrail r0)
      have hlen0 : (gkF.revTrail r0).reverse.length = 10 := by rw [List.length_reverse]; exact hall10 r0
      rcases (cube_trail_q9_properties hhas htr0).2 hlen0 with ⟨s, hs, _, _, hmem, _⟩
      have hnd_r0 : (gkF.revTrail r0).reverse.Nodup := (nodup_rev_iff _).mpr (hnd r0)
      have hnd_tk : ((gkF.revTrail r0).reverse.take (s + 1)).Nodup :=
        hnd_r0.sublist (List.take_sublist _ _)
      exact not_nodup_take_succ_of_mem_take (by omega) hmem hnd_tk
    rcases exists_first_non_nodup_split (sortedEdges (cubeGraph d) φ) hfail with
      ⟨pre, post, e, hsplit, hnd_pre, hrep⟩
    have hboth : e.2 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.1) ∧
                 e.1 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.2) := by
      rcases hrep with h1 | h2
      · exact ⟨h1, partner_must_also_repeat_q9 hhas hsplit hnd_pre hall10 (Or.inl ⟨rfl, rfl⟩) h1⟩
      · exact ⟨partner_must_also_repeat_q9 hhas hsplit hnd_pre hall10 (Or.inr ⟨rfl, rfl⟩) h2, h2⟩
    have hdb : 1 ≤ (pedRun (sortedEdges (cubeGraph d) φ)).doubleBlk :=
      double_blocked_at_mutual_first_repeat hsplit hnd_pre hboth.1 hboth.2
    have hbd9 : 2 * harperZeta 6 - (6 - 1) ≤ d := by
      have : 2 * harperZeta 6 - (6 - 1) = 9 := rfl
      omega
    exact zero_slack_double_blocked_contradiction (by omega) hbd9 hhas hdb

/-- **Theorem 2 (`altitude_q9_ge_6`):** Every edge-ordering of the `9`-dimensional hypercube `Q_9`
contains a `6`-edge strictly increasing simple path (`f(Q_9) ≥ 6`), breaking De Silva's zero-slack
Harper–Hart pedestrian boundary `2 * harperZeta 6 - (6 - 1) = 9`! -/
theorem altitude_q9_ge_6 : HasAltitudeGe (cubeGraph 9) 6 :=
  altitude_cube_ge_6_of_eq9 rfl

/-- **Corollary (`altitude_qd_ge_6_of_ge_9`):** `f(Q_d) ≥ 6` for every `d ≥ 9`. -/
theorem altitude_qd_ge_6_of_ge_9 {d : Nat} (hd : 9 ≤ d) : HasAltitudeGe (cubeGraph d) 6 :=
  altitude_cube_mono hd altitude_q9_ge_6

end HypercubeAltitude
