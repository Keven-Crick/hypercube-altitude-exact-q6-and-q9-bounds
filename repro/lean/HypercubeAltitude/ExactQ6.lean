import HypercubeAltitude.Pedestrian

/-!
# Exact Hypercube Altitude `f(Q_6) = 5` and General `6`-Regular `K_{2,3}`-Free Bipartite Theorem (`ExactQ6`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves our **Theorem 1** (resolving the `Q_6` half of Open Problem 2 & Table 1 of Shashanka Kulamarva,
`arXiv:2612.43876v1`, Dec 27, 2026) via the **Graham–Kleitman Trail Rigidity + Zero-Slack
Pedestrian Double-Blocking Hybrid**:
- `bipartite_k23free_inducedEdges_le5`: in EVERY bipartite `K_{2,3}`-free graph `G`, every vertex
  subset `S` with `1 ≤ |S| ≤ 5` satisfies `2 * G.inducedEdges S - (|S| - 1) ≤ 6`.
- `bipartite_k23free_trail6_rigid`: in EVERY bipartite `K_{2,3}`-free edge-ordered graph `(G, φ)`
  avoiding `5`-edge increasing simple paths, every `6`-edge increasing trail `[w0, w1, w2, w3, w4, w5, w6]`
  satisfies `[w0, w1, w2, w3, w4].Nodup` and `w5 = w1`.
- `bipartite_k23free_trail_len_le6`: no `7`-edge increasing trail exists without a `5`-edge simple path.
- `bipartite_k23free_6reg_altitude_ge_5`: **Every nonempty `6`-regular `K_{2,3}`-free bipartite simple
  graph `G` has altitude `f(G) ≥ 5`!**
- `altitude_q6_ge_5` & `altitude_qd_ge_5_of_ge_6`: `f(Q_6) ≥ 5` and `f(Q_d) ≥ 5` for all `d ≥ 6`.
-/

namespace HypercubeAltitude

/-! ## Helper: Extracting Distinct Elements from Filtered Lists & Bipartite `K_{2,3}`-Free Edge Bound -/

private theorem exists_two_of_nodup_ge2 {α : Type} {l : List α} (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    ∃ a b, a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  cases l with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b tl2 =>
      rcases List.nodup_cons.mp hnd with ⟨hna, _⟩
      exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..),
             fun h => hna (h ▸ List.mem_cons_self ..)⟩

private theorem exists_three_of_nodup_ge3 {α : Type} {l : List α} (hnd : l.Nodup) (hlen : 3 ≤ l.length) :
    ∃ a b c, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  cases l with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b tl2 =>
      cases tl2 with
      | nil => simp at hlen
      | cons c tl3 =>
        rcases List.nodup_cons.mp hnd with ⟨hna, htl⟩
        rcases List.nodup_cons.mp htl with ⟨hnb, _⟩
        refine ⟨a, b, c,
          List.mem_cons_self ..,
          List.mem_cons_of_mem a (List.mem_cons_self ..),
          List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)),
          fun h => hna (h ▸ List.mem_cons_self ..),
          fun h => hna (h ▸ List.mem_cons_of_mem b (List.mem_cons_self ..)),
          fun h => hnb (h ▸ List.mem_cons_self ..)⟩

private theorem sumFin_lt_of_exists_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (k : Fin n) (hlt : f k < g k) :
    sumFin n f < sumFin n g := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    dsimp only [sumFin]
    by_cases hk : k.val < n
    · have h1 := ih (fun i => hle i.castSucc) ⟨k.val, hk⟩ (by
        have heq : (⟨k.val, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
        rw [heq]; exact hlt)
      have h2 := hle ⟨n, Nat.lt_succ_self n⟩
      omega
    · have h1 : sumFin n (fun i => f i.castSucc) ≤ sumFin n (fun i => g i.castSucc) :=
        sumFin_le (fun i => hle i.castSucc)
      have hkn : k.val = n := by have hlt' : k.val < n + 1 := k.isLt; omega
      have heq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      rw [heq] at hlt
      omega

/-- Exact bipartite edge count in any bipartite graph `G` with 2-coloring `col`:
`inducedEdges G S = ∑_{u, v} [S0 u ∧ S1 v ∧ G.adj u v]`, where `S0 := S ∧ ¬col`, `S1 := S ∧ col`. -/
theorem inducedEdges_eq_bipartite_cross {n : Nat} {G : SimpleGraph n}
    {col : Fin n → Bool} (hcol : ∀ u v, G.adj u v = true → col u ≠ col v)
    (S : Fin n → Bool) :
    let S0 : Fin n → Bool := fun x => S x && !col x
    let S1 : Fin n → Bool := fun x => S x && col x
    G.inducedEdges S =
    sumFin n (fun u => sumFin n (fun v => if S0 u && S1 v && G.adj u v then 1 else 0)) := by
  intro S0 S1
  have h2 := G.sum_induced_eq_two_inducedEdges S
  have hsplit : ∀ u v : Fin n,
      (if S u && S v && G.adj u v then 1 else 0) =
      (if S0 u && S1 v && G.adj u v then 1 else 0) +
      (if S0 v && S1 u && G.adj v u then 1 else 0) := by
    intro u v
    dsimp only [S0, S1]
    cases hadj : G.adj u v with
    | false =>
      have hadj' : G.adj v u = false := by rw [G.symm, hadj]
      simp [hadj']
    | true =>
      have hadj' : G.adj v u = true := by rw [G.symm, hadj]
      have hne := hcol u v hadj
      by_cases hcu : col u = true <;> by_cases hcv : col v = true
      · exact absurd (hcu.trans hcv.symm) hne
      · have hcv' : col v = false := by cases h : col v <;> simp_all
        by_cases hsu : S u = true <;> by_cases hsv : S v = true <;> simp [hcu, hcv', hsu, hsv, hadj']
      · have hcu' : col u = false := by cases h : col u <;> simp_all
        by_cases hsu : S u = true <;> by_cases hsv : S v = true <;> simp [hcu', hcv, hsu, hsv, hadj']
      · have hcu' : col u = false := by cases h : col u <;> simp_all
        have hcv' : col v = false := by cases h : col v <;> simp_all
        exact absurd (hcu'.trans hcv'.symm) hne
  have hsum : sumFin n (fun u => sumFin n (fun v => if S u && S v && G.adj u v then 1 else 0)) =
      sumFin n (fun u => sumFin n (fun v => if S0 u && S1 v && G.adj u v then 1 else 0)) +
      sumFin n (fun u => sumFin n (fun v => if S0 v && S1 u && G.adj v u then 1 else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    exact hsplit u v
  rw [hsum, sumFin_swap n n (fun u v => if S0 v && S1 u && G.adj v u then 1 else 0)] at h2
  omega

/-- In any bipartite `K_{2,3}`-free graph `G`, every vertex subset `S` with `1 ≤ |S| ≤ 5` satisfies
`2 * G.inducedEdges S - (|S| - 1) ≤ 6`. -/
theorem bipartite_k23free_inducedEdges_le5 {n : Nat} {G : SimpleGraph n}
    (hbip : G.IsBipartite) (hk23 : G.IsK23Free)
    (S : Fin n → Bool) (hlo : 1 ≤ countFin n S) (hhi : countFin n S ≤ 5) :
    2 * G.inducedEdges S - (countFin n S - 1) ≤ 6 := by
  rcases hbip with ⟨col, hcol⟩
  let S0 : Fin n → Bool := fun x => S x && !col x
  let S1 : Fin n → Bool := fun x => S x && col x
  let a := countFin n S0
  let b := countFin n S1
  have hab : a + b = countFin n S := by
    dsimp only [a, b]; unfold countFin
    rw [← sumFin_add]
    apply sumFin_congr; intro x; dsimp only [S0, S1]
    by_cases hs : S x = true <;> by_cases hc : col x = true <;> simp [hs, hc]
  have hcross := inducedEdges_eq_bipartite_cross hcol S
  dsimp only at hcross
  have hle_prod : G.inducedEdges S ≤ a * b := by
    rw [hcross]
    have hrow : ∀ u : Fin n,
        sumFin n (fun v => if S0 u && S1 v && G.adj u v then 1 else 0) ≤
        if S0 u then b else 0 := by
      intro u
      cases hu : S0 u with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFin_const, Nat.mul_zero]; exact Nat.le_refl 0
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        dsimp only [b]; unfold countFin
        exact sumFin_le (fun v => by cases S1 v <;> cases G.adj u v <;> simp)
    have h1 := sumFin_le hrow
    have h2 : sumFin n (fun u => if S0 u then b else 0) = a * b := by
      dsimp only [a]; unfold countFin
      have hmul : sumFin n (fun u => if S0 u then b else 0) =
                  sumFin n (fun u => b * (if S0 u then 1 else 0)) :=
        sumFin_congr (fun u => by cases S0 u <;> simp)
      rw [hmul, sumFin_mul_left, Nat.mul_comm]
    exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_refl _)
  -- Check whether `a * b ≤ 5` (all cases except `(a, b) = (2, 3)` and `(3, 2)`!)
  by_cases h23 : a = 2 ∧ b = 3
  · rcases h23 with ⟨ha2, hb3⟩
    -- Prove `G.inducedEdges S < 6` by `K_{2,3}`-freeness!
    have hlt6 : G.inducedEdges S < 6 := by
      by_cases hex : ∃ u v : Fin n, S0 u = true ∧ S1 v = true ∧ G.adj u v = false
      · rcases hex with ⟨u0, v0, hu0, hv0, hna⟩
        rw [hcross]
        have hrow_le : ∀ u : Fin n,
            sumFin n (fun v => if S0 u && S1 v && G.adj u v then 1 else 0) ≤
            (if S0 u then b else 0) := by
          intro u
          cases hu : S0 u with
          | false => simp [sumFin_const]
          | true =>
            simp only [Bool.true_and, ↓reduceIte]
            dsimp only [b]; unfold countFin
            exact sumFin_le (fun v => by cases S1 v <;> cases G.adj u v <;> simp)
        have hrow_lt : sumFin n (fun v => if S0 u0 && S1 v && G.adj u0 v then 1 else 0) <
                       (if S0 u0 then b else 0) := by
          simp only [hu0, Bool.true_and, ↓reduceIte]
          dsimp only [b]; unfold countFin
          exact sumFin_lt_of_exists_lt (fun v => by cases S1 v <;> cases G.adj u0 v <;> simp)
            v0 (by simp [hv0, hna])
        have hsum_lt := sumFin_lt_of_exists_lt hrow_le u0 hrow_lt
        have h2 : sumFin n (fun u => if S0 u then b else 0) = a * b := by
          dsimp only [a]; unfold countFin
          rw [sumFin_congr (fun u => by cases S0 u <;> simp : ∀ u, (if S0 u then b else 0) = b * (if S0 u then 1 else 0)),
              sumFin_mul_left, Nat.mul_comm]
        rw [h2, ha2, hb3] at hsum_lt; omega
      · exfalso
        have hall : ∀ u v : Fin n, S0 u = true → S1 v = true → G.adj u v = true := by
          intro u v hu hv
          cases ha : G.adj u v with
          | true => rfl
          | false => exact False.elim (hex ⟨u, v, hu, hv, ha⟩)
        have hl0 : ((finList n).filter S0).length = 2 := by rw [← countFin_eq_filter_length]; exact ha2
        have hl1 : ((finList n).filter S1).length = 3 := by rw [← countFin_eq_filter_length]; exact hb3
        rcases exists_two_of_nodup_ge2 ((finList_nodup n).filter S0) (by omega) with ⟨u1, u2, hu1, hu2, hu12⟩
        rcases exists_three_of_nodup_ge3 ((finList_nodup n).filter S1) (by omega) with ⟨v1, v2, v3, hv1, hv2, hv3, h12, h13, h23'⟩
        have su1 := (List.mem_filter.mp hu1).2
        have su2 := (List.mem_filter.mp hu2).2
        have sv1 := (List.mem_filter.mp hv1).2
        have sv2 := (List.mem_filter.mp hv2).2
        have sv3 := (List.mem_filter.mp hv3).2
        exact hk23 u1 u2 v1 v2 v3 hu12 h12 h13 h23'
          (hall u1 v1 su1 sv1) (hall u1 v2 su1 sv2) (hall u1 v3 su1 sv3)
          (hall u2 v1 su2 sv1) (hall u2 v2 su2 sv2) (hall u2 v3 su2 sv3)
    omega
  · by_cases h32 : a = 3 ∧ b = 2
    · rcases h32 with ⟨ha3, hb2⟩
      have hlt6 : G.inducedEdges S < 6 := by
        by_cases hex : ∃ u v : Fin n, S0 u = true ∧ S1 v = true ∧ G.adj u v = false
        · rcases hex with ⟨u0, v0, hu0, hv0, hna⟩
          rw [hcross]
          have hrow_le : ∀ u : Fin n,
              sumFin n (fun v => if S0 u && S1 v && G.adj u v then 1 else 0) ≤
              (if S0 u then b else 0) := by
            intro u
            cases hu : S0 u with
            | false => simp [sumFin_const]
            | true =>
              simp only [Bool.true_and, ↓reduceIte]
              dsimp only [b]; unfold countFin
              exact sumFin_le (fun v => by cases S1 v <;> cases G.adj u v <;> simp)
          have hrow_lt : sumFin n (fun v => if S0 u0 && S1 v && G.adj u0 v then 1 else 0) <
                         (if S0 u0 then b else 0) := by
            simp only [hu0, Bool.true_and, ↓reduceIte]
            dsimp only [b]; unfold countFin
            exact sumFin_lt_of_exists_lt (fun v => by cases S1 v <;> cases G.adj u0 v <;> simp)
              v0 (by simp [hv0, hna])
          have hsum_lt := sumFin_lt_of_exists_lt hrow_le u0 hrow_lt
          have h2 : sumFin n (fun u => if S0 u then b else 0) = a * b := by
            dsimp only [a]; unfold countFin
            rw [sumFin_congr (fun u => by cases S0 u <;> simp : ∀ u, (if S0 u then b else 0) = b * (if S0 u then 1 else 0)),
                sumFin_mul_left, Nat.mul_comm]
          rw [h2, ha3, hb2] at hsum_lt; omega
        · exfalso
          have hall : ∀ u v : Fin n, S0 u = true → S1 v = true → G.adj u v = true := by
            intro u v hu hv
            cases ha : G.adj u v with
            | true => rfl
            | false => exact False.elim (hex ⟨u, v, hu, hv, ha⟩)
          have hl0 : ((finList n).filter S0).length = 3 := by rw [← countFin_eq_filter_length]; exact ha3
          have hl1 : ((finList n).filter S1).length = 2 := by rw [← countFin_eq_filter_length]; exact hb2
          rcases exists_three_of_nodup_ge3 ((finList_nodup n).filter S0) (by omega) with ⟨v1, v2, v3, hv1, hv2, hv3, h12, h13, h23'⟩
          rcases exists_two_of_nodup_ge2 ((finList_nodup n).filter S1) (by omega) with ⟨u1, u2, hu1, hu2, hu12⟩
          have su1 := (List.mem_filter.mp hu1).2
          have su2 := (List.mem_filter.mp hu2).2
          have sv1 := (List.mem_filter.mp hv1).2
          have sv2 := (List.mem_filter.mp hv2).2
          have sv3 := (List.mem_filter.mp hv3).2
          exact hk23 u1 u2 v1 v2 v3 hu12 h12 h13 h23'
            ((G.symm v1 u1) ▸ hall v1 u1 sv1 su1) ((G.symm v2 u1) ▸ hall v2 u1 sv2 su1) ((G.symm v3 u1) ▸ hall v3 u1 sv3 su1)
            ((G.symm v1 u2) ▸ hall v1 u2 sv1 su2) ((G.symm v2 u2) ▸ hall v2 u2 sv2 su2) ((G.symm v3 u2) ▸ hall v3 u2 sv3 su2)
      omega
    · -- All remaining `(a, b)` with `1 ≤ a + b ≤ 5` have `2 * (a * b) - (a + b - 1) ≤ 6`!
      have hsmall : 2 * (a * b) ≤ 6 + (a + b - 1) := by
        -- Enumerate `a ∈ {0..5}` and `b ≤ 5 - a`
        match a, b, hab, hlo, hhi, h23, h32 with
        | 0, _, _, _, _, _, _ => simp
        | _, 0, _, _, _, _, _ => simp
        | 1, 1, _, _, _, _, _ => omega
        | 1, 2, _, _, _, _, _ => omega
        | 1, 3, _, _, _, _, _ => omega
        | 1, 4, _, _, _, _, _ => omega
        | 2, 1, _, _, _, _, _ => omega
        | 2, 2, _, _, _, _, _ => omega
        | 3, 1, _, _, _, _, _ => omega
        | 4, 1, _, _, _, _, _ => omega
        | 2, 3, _, _, _, h, _ => exact absurd ⟨rfl, rfl⟩ h
        | 3, 2, _, _, _, _, h => exact absurd ⟨rfl, rfl⟩ h
        | a' + 5, b' + 1, _, _, _, _, _ => omega
        | a' + 1, b' + 5, _, _, _, _, _ => omega
        | a' + 4, b' + 2, _, _, _, _, _ => omega
        | a' + 2, b' + 4, _, _, _, _, _ => omega
        | a' + 3, b' + 3, _, _, _, _, _ => omega
      omega

/-! ## Trail Rigidity in Bipartite `K_{2,3}`-Free Graphs Avoiding `5`-Paths -/

private theorem col_ne_of_adj {n : Nat} {G : SimpleGraph n} {col : Fin n → Bool}
    (hcol : ∀ u v, G.adj u v = true → col u ≠ col v) {u v : Fin n} (h : G.adj u v = true) :
    col v = !col u := by
  have hne := hcol u v h
  cases hu : col u <;> cases hv : col v <;> simp_all

/-- Length-5 trail (`6` vertices) in a bipartite graph with no `5`-path satisfies `w0 = w4 ∨ w1 = w5`. -/
theorem bipartite_trail5_repeat {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {col : Fin n → Bool} (hcol : ∀ u v, G.adj u v = true → col u ≠ col v)
    (hno : ¬ HasIncPath G φ 5)
    {w0 w1 w2 w3 w4 w5 : Fin n}
    (htr : IsIncTrail G φ [w0, w1, w2, w3, w4, w5]) :
    w0 = w4 ∨ w1 = w5 := by
  rcases htr with ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45⟩
  have hc1 : col w1 = !col w0 := col_ne_of_adj hcol a01
  have hc2 : col w2 = col w0 := by rw [col_ne_of_adj hcol a12, hc1, Bool.not_not]
  have hc3 : col w3 = !col w0 := by rw [col_ne_of_adj hcol a23, hc2]
  have hc4 : col w4 = col w0 := by rw [col_ne_of_adj hcol a34, hc3, Bool.not_not]
  have hc5 : col w5 = !col w0 := by rw [col_ne_of_adj hcol a45, hc4]
  have hne_col : ∀ {x y : Fin n}, col x = col w0 → col y = !col w0 → x ≠ y := fun hx hy h => by
    rw [h, hy] at hx; cases c : col w0 <;> simp [c] at hx
  have h01 : w0 ≠ w1 := hne_col rfl hc1
  have h03 : w0 ≠ w3 := hne_col rfl hc3
  have h05 : w0 ≠ w5 := hne_col rfl hc5
  have h12 : w1 ≠ w2 := (hne_col hc2 hc1).symm
  have h14 : w1 ≠ w4 := (hne_col hc4 hc1).symm
  have h23 : w2 ≠ w3 := hne_col hc2 hc3
  have h25 : w2 ≠ w5 := hne_col hc2 hc5
  have h34 : w3 ≠ w4 := (hne_col hc4 hc3).symm
  have h45 : w4 ≠ w5 := hne_col hc4 hc5
  have h02 : w0 ≠ w2 := fun h => by subst h; rw [φ.symm w0 w1] at r01; omega
  have h13 : w1 ≠ w3 := fun h => by subst h; rw [φ.symm w1 w2] at r12; omega
  have h24 : w2 ≠ w4 := fun h => by subst h; rw [φ.symm w2 w3] at r23; omega
  have h35 : w3 ≠ w5 := fun h => by subst h; rw [φ.symm w3 w4] at r34; omega
  by_cases h04 : w0 = w4
  · exact Or.inl h04
  · by_cases h15 : w1 = w5
    · exact Or.inr h15
    · exfalso
      have hnd : ([w0, w1, w2, w3, w4, w5] : List (Fin n)).Nodup := by
        simp [List.nodup_cons, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
      exact hno ⟨[w0, w1, w2, w3, w4, w5], ⟨⟨a01, r01, a12, r12, a23, r23, a34, r34, a45⟩, hnd⟩, rfl⟩

/-- **Trail Rigidity Lemma (`bipartite_k23free_trail6_rigid`):**
In ANY bipartite `K_{2,3}`-free edge-ordered graph `(G, φ)` with no `5`-edge simple path, EVERY `6`-edge
increasing trail `[w0, w1, w2, w3, w4, w5, w6]` satisfies `w5 = w1` AND `[w0, w1, w2, w3, w4].Nodup`! -/
theorem bipartite_k23free_trail6_rigid {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    (hbip : G.IsBipartite) (hk23 : G.IsK23Free) (hno : ¬ HasIncPath G φ 5)
    {w0 w1 w2 w3 w4 w5 w6 : Fin n}
    (htr : IsIncTrail G φ [w0, w1, w2, w3, w4, w5, w6]) :
    w5 = w1 ∧ ([w0, w1, w2, w3, w4] : List (Fin n)).Nodup := by
  rcases hbip with ⟨col, hcol⟩
  rcases htr with ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45, r45, a56⟩
  have htr0 : IsIncTrail G φ [w0, w1, w2, w3, w4, w5] := ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45⟩
  have htr1 : IsIncTrail G φ [w1, w2, w3, w4, w5, w6] := ⟨a12, r12, a23, r23, a34, r34, a45, r45, a56⟩
  have hrp0 := bipartite_trail5_repeat hcol hno htr0
  have hrp1 := bipartite_trail5_repeat hcol hno htr1
  have h02 : w0 ≠ w2 := fun h => by subst h; rw [φ.symm w0 w1] at r01; omega
  have h13 : w1 ≠ w3 := fun h => by subst h; rw [φ.symm w1 w2] at r12; omega
  have h35 : w3 ≠ w5 := fun h => by subst h; rw [φ.symm w3 w4] at r34; omega
  have h15 : w1 = w5 := by
    rcases hrp0 with h04 | h15
    · rcases hrp1 with h15 | h26
      · exact h15
      · exfalso
        -- `w0 = w4` and `w2 = w6` -> `w0 ≠ w2` share 3 common neighbors `w1, w3, w5`!
        have h15_ne : w1 ≠ w5 := fun h => by
          subst h04; subst h
          have : φ.rank w0 w1 < φ.rank w0 w1 := by omega
          exact Nat.lt_irrefl _ this
        have a03 : G.adj w0 w3 = true := by rw [h04, G.symm]; exact a34
        have a05 : G.adj w0 w5 = true := by rw [h04]; exact a45
        have a21 : G.adj w2 w1 = true := by rw [G.symm]; exact a12
        have a25 : G.adj w2 w5 = true := by rw [h26, G.symm]; exact a56
        exact hk23 w0 w2 w1 w3 w5 h02 h13 h15_ne h35 a01 a03 a05 a21 a23 a25
    · exact h15
  have h04 : w0 ≠ w4 := fun h => by
    subst h; subst h15
    have hlt : φ.rank w0 w1 < φ.rank w0 w1 := by omega
    exact Nat.lt_irrefl _ hlt
  -- Now prove `[w0, w1, w2, w3, w4].Nodup`!
  have hc1 : col w1 = !col w0 := col_ne_of_adj hcol a01
  have hc2 : col w2 = col w0 := by rw [col_ne_of_adj hcol a12, hc1, Bool.not_not]
  have hc3 : col w3 = !col w0 := by rw [col_ne_of_adj hcol a23, hc2]
  have hc4 : col w4 = col w0 := by rw [col_ne_of_adj hcol a34, hc3, Bool.not_not]
  have hne_col : ∀ {x y : Fin n}, col x = col w0 → col y = !col w0 → x ≠ y := fun hx hy h => by
    rw [h, hy] at hx; cases c : col w0 <;> simp [c] at hx
  have h01 : w0 ≠ w1 := hne_col rfl hc1
  have h03 : w0 ≠ w3 := hne_col rfl hc3
  have h12 : w1 ≠ w2 := (hne_col hc2 hc1).symm
  have h14 : w1 ≠ w4 := (hne_col hc4 hc1).symm
  have h23 : w2 ≠ w3 := hne_col hc2 hc3
  have h24 : w2 ≠ w4 := fun h => by subst h; rw [φ.symm w2 w3] at r23; omega
  have h34 : w3 ≠ w4 := (hne_col hc4 hc3).symm
  refine ⟨h15.symm, ?_⟩
  simp [List.nodup_cons, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

/-- **No Length-7 Trail Lemma (`bipartite_k23free_trail_len_le6`):**
In ANY bipartite `K_{2,3}`-free edge-ordered graph `(G, φ)` with no `5`-path, EVERY increasing trail
has at most `6` edges (`ws.length ≤ 7`)! -/
theorem bipartite_k23free_trail_len_le6 {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    (hbip : G.IsBipartite) (hk23 : G.IsK23Free) (hno : ¬ HasIncPath G φ 5)
    {ws : List (Fin n)} (htr : IsIncTrail G φ ws) :
    ws.length ≤ 7 := by
  by_cases hle : ws.length ≤ 7
  · exact hle
  · exfalso
    have htake : IsIncTrail G φ (ws.take 8) := isIncTrail_take htr 8 (by omega)
    have hlen8 : (ws.take 8).length = 8 := by rw [List.length_take]; omega
    match h8 : ws.take 8, hlen8, htake with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _, htr8 =>
      rcases htr8 with ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45, r45, a56, r56, a67⟩
      have hrigid0 := bipartite_k23free_trail6_rigid hbip hk23 hno
        ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45, r45, a56⟩
      have hrigid1 := bipartite_k23free_trail6_rigid hbip hk23 hno
        ⟨a12, r12, a23, r23, a34, r34, a45, r45, a56, r56, a67⟩
      have h51 : w5 = w1 := hrigid0.1
      have h62 : w6 = w2 := hrigid1.1
      rw [h51] at r34
      rw [h51, h62] at r45
      omega

/-! ## Finding the Minimum-Rank Repeat Edge in `gkRun` -/

/-- If some GK runner fails `Nodup` after `es`, there exists a split `es = pre ++ e :: post`
where every runner is `Nodup` on `pre`, and `e` causes the very first repeat! -/
theorem exists_first_non_nodup_split {n : Nat} (es : List (Fin n × Fin n))
    (hfail : ¬ ∀ r : Fin n, ((gkRun es).revTrail r).Nodup) :
    ∃ (pre post : List (Fin n × Fin n)) (e : Fin n × Fin n),
      es = pre ++ e :: post ∧
      (∀ r : Fin n, ((gkRun pre).revTrail r).Nodup) ∧
      (e.2 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.1) ∨
       e.1 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.2)) := by
  have hgen : ∀ (pre suf : List (Fin n × Fin n)),
      (∀ r, ((gkRun pre).revTrail r).Nodup) →
      ¬ (∀ r, ((suf.foldl gkStep (gkRun pre)).revTrail r).Nodup) →
      ∃ (p s : List (Fin n × Fin n)) (e : Fin n × Fin n),
        pre ++ suf = p ++ e :: s ∧
        (∀ r, ((gkRun p).revTrail r).Nodup) ∧
        (e.2 ∈ (gkRun p).revTrail ((gkRun p).atVert e.1) ∨
         e.1 ∈ (gkRun p).revTrail ((gkRun p).atVert e.2)) := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro hok hbad; exact absurd hok hbad
    | cons e tl ih =>
      intro hok hbad
      by_cases hrep : e.2 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.1) ∨
                      e.1 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.2)
      · exact ⟨pre, tl, e, rfl, hok, hrep⟩
      · have hnot1 : e.2 ∉ (gkRun pre).revTrail ((gkRun pre).atVert e.1) := fun h => hrep (Or.inl h)
        have hnot2 : e.1 ∉ (gkRun pre).revTrail ((gkRun pre).atVert e.2) := fun h => hrep (Or.inr h)
        have hnext_ok : ∀ r, ((gkRun (pre ++ [e])).revTrail r).Nodup := by
          intro r
          have hst : gkRun (pre ++ [e]) = gkStep (gkRun pre) e := by
            unfold gkRun; rw [List.foldl_append]; rfl
          rw [hst]; unfold gkStep; dsimp only
          by_cases hrp : r = (gkRun pre).atVert e.1
          · rw [hrp, upd2_eq1]; exact List.nodup_cons.mpr ⟨hnot1, hok _⟩
          · by_cases hrq : r = (gkRun pre).atVert e.2
            · have hpq : (gkRun pre).atVert e.1 ≠ (gkRun pre).atVert e.2 :=
                fun h => hrp (hrq.trans h.symm)
              rw [hrq, upd2_eq2 _ hpq]; exact List.nodup_cons.mpr ⟨hnot2, hok _⟩
            · rw [upd2_ne _ hrp hrq]; exact hok r
        have hbad' : ¬ ∀ r, ((tl.foldl gkStep (gkRun (pre ++ [e]))).revTrail r).Nodup := by
          have hst : gkRun (pre ++ [e]) = gkStep (gkRun pre) e := by
            unfold gkRun; rw [List.foldl_append]; rfl
          rw [hst]; simpa [List.foldl_cons] using hbad
        rcases ih (pre ++ [e]) hnext_ok hbad' with ⟨p, s, e', heq, hp, hrep'⟩
        exact ⟨p, s, e', by simpa [List.append_assoc] using heq, hp, hrep'⟩
  have h0 : ∀ r : Fin n, ((gkRun ([] : List (Fin n × Fin n))).revTrail r).Nodup := fun r =>
    List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  simpa [gkRun] using hgen [] es h0 (by simpa [gkRun] using hfail)

/-! ## Case 1 Kill: If Runner `p` Repeats at `e_* = {u, v}` and Partner `q` Has `≤ 4` Vertices Before `e_*`, Then a `5`-Path Exists! -/

/-- Clean helper: if `r`'s final `revTrail` is `ex ++ b :: a :: rest` with `ex ≠ []` and `IsRevIncTrail`,
then the last element `w` of `ex` satisfies `G.adj b w = true` and `φ.rank a b < φ.rank b w`! -/
theorem isRevIncTrail_next_after_step {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ex : List (Fin n)} {b a : Fin n} {rest : List (Fin n)}
    (htr : IsRevIncTrail G φ (ex ++ b :: a :: rest)) (hne : ex ≠ []) :
    ∃ w : Fin n, G.adj b w = true ∧ φ.rank a b < φ.rank b w := by
  induction ex with
  | nil => exact absurd rfl hne
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append] at htr
      exact ⟨x, htr.1, htr.2.1⟩
    | cons y tl2 =>
      cases tl2 with
      | nil =>
        simp only [List.cons_append, List.nil_append] at htr
        exact ih htr.2.2 (by simp)
      | cons z tl3 =>
        simp only [List.cons_append] at htr
        exact ih htr.2.2 (by simp)

/-- Symmetric Case-1/Case-2 killer at the first repeat edge `e = (u, v)`:
if `p` (at `u`) repeats (`v ∈ st.revTrail p`), and every GK runner finishes with length `6` (`7` vertices),
then `q` (at `v`) MUST ALSO repeat (`u ∈ st.revTrail q`)! Otherwise we construct an explicit `5`-path! -/
theorem partner_must_also_repeat_q6 {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    (hbip : G.IsBipartite) (hk23 : G.IsK23Free) (hno : ¬ HasIncPath G φ 5)
    {pre post : List (Fin n × Fin n)} {e : Fin n × Fin n}
    (hsplit : sortedEdges G φ = pre ++ e :: post)
    (hnd_pre : ∀ r : Fin n, ((gkRun pre).revTrail r).Nodup)
    (hlen_all : ∀ r : Fin n, ((gkRun (sortedEdges G φ)).revTrail r).length = 7)
    {u v : Fin n} (he_eq : (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1))
    (hvp : v ∈ (gkRun pre).revTrail ((gkRun pre).atVert u)) :
    u ∈ (gkRun pre).revTrail ((gkRun pre).atVert v) := by
  have hsort_all := sortedEdges_isSortedByRank G φ
  rw [hsplit] at hsort_all
  have hsort_pre : IsSortedByRank G φ pre :=
    ⟨fun x hx => hsort_all.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp hsort_all.2).1⟩
  have hpinv_pre := gkRun_inv hsort_pre
  have hginv_all := gkRun_inv (sortedEdges_isSortedByRank G φ)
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
  have hfold : gkRun (sortedEdges G φ) = post.foldl gkStep (gkStep st e) := by
    unfold gkRun; rw [hsplit, List.foldl_append, List.foldl_cons]; rfl
  -- 1. Analyze `p`'s full length-6 trail: `[p0, p1, p2, p3, p4, p5, p6]`!
  rcases gkRun_foldl_suffix post (gkStep st e) p with ⟨ex_p, hex_p⟩
  rw [← hfold, hstep_p] at hex_p
  have hlen_p := hlen_all p
  have hrev_p : ((gkRun (sortedEdges G φ)).revTrail p).reverse.length = 7 := by
    rw [List.length_reverse]; exact hlen_p
  have htr_p_fwd : IsIncTrail G φ ((gkRun (sortedEdges G φ)).revTrail p).reverse :=
    isIncTrail_reverse_of_isRevIncTrail (hginv_all.isRevTrail p)
  -- Express `p`'s full forward trail as `[p0, p1, p2, p3, p4, p5, p6]`!
  match hfp : ((gkRun (sortedEdges G φ)).revTrail p).reverse, hrev_p, htr_p_fwd with
  | [p0, p1, p2, p3, p4, p5, p6], _, htr_p7 =>
    have hrig_p := bipartite_k23free_trail6_rigid hbip hk23 hno htr_p7
    have hrev_p_eq : (gkRun (sortedEdges G φ)).revTrail p = [p6, p5, p4, p3, p2, p1, p0] := by
      have := congrArg List.reverse hfp
      rw [List.reverse_reverse] at this
      exact this
    -- Determine `(st.revTrail p).length = 5` (so `st.revTrail p = [p4, p3, p2, p1, p0]` with `p4 = u`, `p5 = p1 = v`)!
    have hlen_stp : (st.revTrail p).length = 5 := by
      have hsub_len : (st.revTrail p).length + 1 ≤ 7 := by
        have hl := congrArg List.length hex_p
        rw [hlen_p, List.length_append, List.length_cons] at hl; omega
      have hge5 : 5 ≤ (st.revTrail p).length := by
        -- If `(st.revTrail p).length ≤ 4`, then `(v :: st.revTrail p).reverse` is a prefix of `[p0, p1, p2, p3, p4]` (which is `Nodup`!), contradicting `v ∈ st.revTrail p`!
        by_cases h5 : 5 ≤ (st.revTrail p).length
        · exact h5
        · exfalso
          have hpref : (v :: st.revTrail p).reverse <+: [p0, p1, p2, p3, p4, p5, p6] := by
            rw [← hfp, hex_p, List.reverse_append]
            exact List.prefix_append _ _
          rcases hpref with ⟨suf, hsuf⟩
          have hlen_vs : (v :: st.revTrail p).reverse.length ≤ 5 := by rw [List.length_reverse]; simp; omega
          have hsub5 : (v :: st.revTrail p).reverse <+: [p0, p1, p2, p3, p4] := by
            have h5eq : ([p0, p1, p2, p3, p4, p5, p6] : List (Fin n)).take 5 = [p0, p1, p2, p3, p4] := rfl
            refine ⟨suf.take (5 - (v :: st.revTrail p).reverse.length), ?_⟩
            have htk := congrArg (List.take 5) hsuf
            rw [h5eq, List.take_append] at htk
            have htk_eq : (v :: st.revTrail p).reverse.take 5 = (v :: st.revTrail p).reverse :=
              List.take_of_length_le hlen_vs
            rw [htk_eq] at htk; exact htk
          have hnd_vs : (v :: st.revTrail p).reverse.Nodup :=
            hrig_p.2.sublist hsub5.sublist
          have hnd_vs' : (v :: st.revTrail p).Nodup := by
            have hrev_nd : ∀ {l : List (Fin n)}, l.reverse.Nodup → l.Nodup := by
              intro l hl
              have hrev2 : l.reverse.reverse.Nodup := by
                -- inline reverse nodup
                have hgen : ∀ (xs : List (Fin n)), xs.Nodup → xs.reverse.Nodup := by
                  intro xs hx
                  induction xs with
                  | nil => exact List.nodup_nil
                  | cons a tl ih =>
                    rcases List.nodup_cons.mp hx with ⟨hna, htl⟩
                    rw [List.reverse_cons, List.nodup_append]
                    refine ⟨ih htl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx' y hy heq => ?_⟩
                    rw [List.mem_singleton] at hy; subst hy; subst heq
                    exact hna (List.mem_reverse.mp hx')
                exact hgen l.reverse hl
              rwa [List.reverse_reverse] at hrev2
            exact hrev_nd hnd_vs
          exact (List.nodup_cons.mp hnd_vs').1 hvp
      have hle5 : (st.revTrail p).length ≤ 5 := by
        -- If `(st.revTrail p).length ≥ 6`, then `(st.revTrail p).reverse` is a prefix of length `≥ 6` of `[p0..p6]`,
        -- so it contains BOTH `p1` and `p5 = p1`, contradicting `hnd_pre p`!
        by_cases h5 : (st.revTrail p).length ≤ 5
        · exact h5
        · exfalso
          have h6 : (st.revTrail p).length = 6 := by omega
          have hex0 : ex_p = [] := by
            have hl := congrArg List.length hex_p
            rw [hlen_p, List.length_append, List.length_cons, h6] at hl
            cases ex_p with
            | nil => rfl
            | cons _ _ => simp at hl
          rw [hex0, List.nil_append, hrev_p_eq] at hex_p
          have hst_eq : st.revTrail p = [p5, p4, p3, p2, p1, p0] := (List.cons.inj hex_p).2.symm
          have hnd_p := hnd_pre p
          rw [hst_eq, hrig_p.1] at hnd_p
          exact (List.nodup_cons.mp hnd_p).1 (by simp)
      omega
    -- Hence `ex_p.length = 1`, so `v = p5 = p1` and `st.revTrail p = [p4, p3, p2, p1, p0]` with `u = p4`!
    have hex_p_len : ex_p.length = 1 := by
      have hl := congrArg List.length hex_p
      rw [hlen_p, List.length_append, List.length_cons, hlen_stp] at hl; omega
    have hvp_eq : v :: st.revTrail p = [p5, p4, p3, p2, p1, p0] := by
      cases ex_p with
      | nil => simp at hex_p_len
      | cons x tl =>
        cases tl with
        | nil =>
          rw [hrev_p_eq] at hex_p
          exact (List.cons.inj hex_p).2.symm
        | cons _ _ => simp at hex_p_len
    have hv_eq : v = p5 := (List.cons.inj hvp_eq).1
    have hstp_eq : st.revTrail p = [p4, p3, p2, p1, p0] := (List.cons.inj hvp_eq).2
    have hu_eq : u = p4 := by
      have hh := hpinv_pre.head_eq_loc p
      rw [hstp_eq, hpinv_pre.loc_atVert u] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact hh.symm
    -- 2. Now analyze `q`'s full length-6 trail: `[q0, q1, q2, q3, q4, q5, q6]`!
    rcases gkRun_foldl_suffix post (gkStep st e) q with ⟨ex_q, hex_q⟩
    rw [← hfold, hstep_q] at hex_q
    have hlen_q := hlen_all q
    have hrev_q : ((gkRun (sortedEdges G φ)).revTrail q).reverse.length = 7 := by
      rw [List.length_reverse]; exact hlen_q
    have htr_q_fwd : IsIncTrail G φ ((gkRun (sortedEdges G φ)).revTrail q).reverse :=
      isIncTrail_reverse_of_isRevIncTrail (hginv_all.isRevTrail q)
    match hfq : ((gkRun (sortedEdges G φ)).revTrail q).reverse, hrev_q, htr_q_fwd with
    | [q0, q1, q2, q3, q4, q5, q6], _, htr_q7 =>
      have hrig_q := bipartite_k23free_trail6_rigid hbip hk23 hno htr_q7
      have hrev_q_eq : (gkRun (sortedEdges G φ)).revTrail q = [q6, q5, q4, q3, q2, q1, q0] := by
        have := congrArg List.reverse hfq
        rw [List.reverse_reverse] at this; exact this
      -- Just like `p`, `(st.revTrail q).length ≤ 5` because `st.revTrail q` is `Nodup`!
      have hle5_q : (st.revTrail q).length ≤ 5 := by
        by_cases h5 : (st.revTrail q).length ≤ 5
        · exact h5
        · exfalso
          have h6 : (st.revTrail q).length = 6 := by
            have hl := congrArg List.length hex_q
            rw [hlen_q, List.length_append, List.length_cons] at hl; omega
          have hex0 : ex_q = [] := by
            have hl := congrArg List.length hex_q
            rw [hlen_q, List.length_append, List.length_cons, h6] at hl
            cases ex_q with
            | nil => rfl
            | cons _ _ => simp at hl
          rw [hex0, List.nil_append, hrev_q_eq] at hex_q
          have hst_eq : st.revTrail q = [q5, q4, q3, q2, q1, q0] := (List.cons.inj hex_q).2.symm
          have hnd_q := hnd_pre q
          rw [hst_eq, hrig_q.1] at hnd_q
          exact (List.nodup_cons.mp hnd_q).1 (by simp)
      by_cases h5_q : (st.revTrail q).length = 5
      · -- **Subcase B (`(st.revTrail q).length = 5`): `u = q5 = q1 ∈ st.revTrail q`!**
        have hex_q_len : ex_q.length = 1 := by
          have hl := congrArg List.length hex_q
          rw [hlen_q, List.length_append, List.length_cons, h5_q] at hl; omega
        have huq_eq : u :: st.revTrail q = [q5, q4, q3, q2, q1, q0] := by
          cases ex_q with
          | nil => simp at hex_q_len
          | cons x tl =>
            cases tl with
            | nil =>
              rw [hrev_q_eq] at hex_q
              exact (List.cons.inj hex_q).2.symm
            | cons _ _ => simp at hex_q_len
        have hu_q5 : u = q5 := (List.cons.inj huq_eq).1
        have hstq_eq : st.revTrail q = [q4, q3, q2, q1, q0] := (List.cons.inj huq_eq).2
        rw [hstq_eq, hu_q5, hrig_q.1]
        simp
      · -- **Subcase A (`(st.revTrail q).length ≤ 4`): `ex_q ≠ []` gives `w` with `[p0, p1, p2, p3, p4, w]` a 5-path!**
        exfalso
        have hex_q_ne : ex_q ≠ [] := by
          intro he
          have hl := congrArg List.length hex_q
          rw [hlen_q, he, List.nil_append, List.length_cons] at hl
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
        rcases isRevIncTrail_next_after_step htr_q_rev hex_q_ne with ⟨w, hadj_uw, hrk_uw⟩
        -- Translate `u = p4`, `v = p5 = p1`!
        rw [hu_eq] at hadj_uw hrk_uw
        rw [hv_eq, hrig_p.1] at hrk_uw
        rcases htr_p7 with ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45, _, _⟩
        rw [hrig_p.1] at r34 a45
        have hrk_34w : φ.rank p3 p4 < φ.rank p4 w := by
          rw [φ.symm p1 p4] at hrk_uw; omega
        have htr_5 : IsIncTrail G φ [p0, p1, p2, p3, p4, w] :=
          ⟨a01, r01, a12, r12, a23, r23, a34, hrk_34w, hadj_uw⟩
        -- Prove `w ∉ [p0, p1, p2, p3, p4]`!
        rcases hbip with ⟨col, hcol⟩
        have hc1 : col p1 = !col p0 := col_ne_of_adj hcol a01
        have hc2 : col p2 = col p0 := by rw [col_ne_of_adj hcol a12, hc1, Bool.not_not]
        have hc3 : col p3 = !col p0 := by rw [col_ne_of_adj hcol a23, hc2]
        have hc4 : col p4 = col p0 := by rw [col_ne_of_adj hcol a34, hc3, Bool.not_not]
        have hcw : col w = !col p0 := by rw [col_ne_of_adj hcol hadj_uw, hc4]
        have hne_col : ∀ {x y : Fin n}, col x = col p0 → col y = !col p0 → x ≠ y := fun hx hy h => by
          rw [h, hy] at hx; cases c : col p0 <;> simp [c] at hx
        have hw0 : p0 ≠ w := hne_col rfl hcw
        have hw2 : p2 ≠ w := hne_col hc2 hcw
        have hw4 : p4 ≠ w := hne_col hc4 hcw
        have hw1 : p1 ≠ w := fun h => by
          subst h; rw [φ.symm p4 p1] at hrk_uw; exact Nat.lt_irrefl _ hrk_uw
        have hw3 : p3 ≠ w := fun h => by
          subst h; rw [φ.symm p4 p3] at hrk_34w; exact Nat.lt_irrefl _ hrk_34w
        have hnd5 : ([p0, p1, p2, p3, p4, w] : List (Fin n)).Nodup := by
          have h4 := hrig_p.2
          rw [List.nodup_cons] at h4
          rcases h4 with ⟨h0n, h4'⟩
          rw [List.nodup_cons] at h4'
          rcases h4' with ⟨h1n, h4''⟩
          rw [List.nodup_cons] at h4''
          rcases h4'' with ⟨h2n, h4'''⟩
          rw [List.nodup_cons] at h4'''
          rcases h4''' with ⟨h3n, _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0n h1n h2n h3n
          simp [List.nodup_cons, h0n, h1n, h2n, h3n, hw0, hw1, hw2, hw3, hw4]
        exact hno ⟨[p0, p1, p2, p3, p4, w], ⟨htr_5, hnd5⟩, rfl⟩

/-! ## Main Theorem 1: Every Nonempty `6`-Regular `K_{2,3}`-Free Bipartite Graph Has `f(G) ≥ 5`, Hence `f(Q_6) ≥ 5`! -/

/-- **Theorem 1 (`bipartite_k23free_6reg_altitude_ge_5`):**
Every nonempty `6`-regular `K_{2,3}`-free bipartite simple graph `G` has altitude `f(G) ≥ 5`! -/
theorem bipartite_k23free_6reg_altitude_ge_5 {n : Nat} (hn : 0 < n) (G : SimpleGraph n)
    (hreg : G.IsRegular 6) (hbip : G.IsBipartite) (hk23 : G.IsK23Free) :
    HasAltitudeGe G 5 := by
  intro φ
  by_cases hhas : HasIncPath G φ 5
  · exact hhas
  · exfalso
    -- 1. Every GK runner has trail length ≤ 6, and sum of lengths = 2|E| = 6n -> ALL have length = 6!
    let gkF := gkRun (sortedEdges G φ)
    have hginv := gkRun_inv (sortedEdges_isSortedByRank G φ)
    have hle6 : ∀ r : Fin n, (gkF.revTrail r).length - 1 ≤ 6 := fun r => by
      have htr : IsIncTrail G φ (gkF.revTrail r).reverse :=
        isIncTrail_reverse_of_isRevIncTrail (hginv.isRevTrail r)
      have hlen : (gkF.revTrail r).reverse.length ≤ 7 :=
        bipartite_k23free_trail_len_le6 hbip hk23 hhas htr
      rw [List.length_reverse] at hlen; omega
    have hsum6 : sumFin n (fun r => (gkF.revTrail r).length - 1) = n * 6 := by
      rw [hginv.sum_len, sortedEdges_length, SimpleGraph.two_edgeCount_of_regular hreg]
    have hall6 : ∀ r : Fin n, (gkF.revTrail r).length - 1 = 6 :=
      sumFin_le_of_eq_all hle6 hsum6
    have hall7 : ∀ r : Fin n, (gkF.revTrail r).length = 7 := fun r => by
      have := hall6 r; omega
    -- 2. Runner `⟨0, hn⟩` has length 7 and is NOT `Nodup` (by `bipartite_k23free_trail6_rigid`)!
    have hfail : ¬ ∀ r : Fin n, (gkF.revTrail r).Nodup := by
      intro hnd
      let r0 : Fin n := ⟨0, hn⟩
      have hlen0 : (gkF.revTrail r0).reverse.length = 7 := by rw [List.length_reverse]; exact hall7 r0
      have htr0 := isIncTrail_reverse_of_isRevIncTrail (hginv.isRevTrail r0)
      match hf0 : (gkF.revTrail r0).reverse, hlen0, htr0 with
      | [w0, w1, w2, w3, w4, w5, w6], _, htr7 =>
        have hrig := bipartite_k23free_trail6_rigid hbip hk23 hhas htr7
        have hrev_eq : gkF.revTrail r0 = [w6, w5, w4, w3, w2, w1, w0] := by
          have := congrArg List.reverse hf0; rw [List.reverse_reverse] at this; exact this
        have hnd0 := hnd r0
        rw [hrev_eq, hrig.1] at hnd0
        have hnd_tl := (List.nodup_cons.mp hnd0).2
        exact (List.nodup_cons.mp hnd_tl).1 (by simp)
    -- 3. Split at the minimum-rank repeat edge `e_*`: BOTH endpoints MUST repeat -> DOUBLE-BLOCKED!
    rcases exists_first_non_nodup_split (sortedEdges G φ) hfail with ⟨pre, post, e, hsplit, hnd_pre, hrep⟩
    have hboth : e.2 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.1) ∧
                 e.1 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.2) := by
      rcases hrep with h1 | h2
      · exact ⟨h1, partner_must_also_repeat_q6 hbip hk23 hhas hsplit hnd_pre hall7 (Or.inl ⟨rfl, rfl⟩) h1⟩
      · exact ⟨partner_must_also_repeat_q6 hbip hk23 hhas hsplit hnd_pre hall7 (Or.inr ⟨rfl, rfl⟩) h2, h2⟩
    have hdb : 1 ≤ (pedRun (sortedEdges G φ)).doubleBlk :=
      double_blocked_at_mutual_first_repeat hsplit hnd_pre hboth.1 hboth.2
    -- 4. Contradict the enhanced De Silva pedestrian inequality: `6n + 2 ≤ 2|E| + 2·doubleBlk ≤ 6n`!
    let st := pedRun (sortedEdges G φ)
    have hineq := pedestrian_double_blocked_ineq G φ
    have hreg2 := SimpleGraph.two_edgeCount_of_regular hreg
    have hpoint : ∀ i : Fin n,
        2 * G.inducedEdges (st.visited i) - (countFin n (st.visited i) - 1) ≤ 6 := fun i => by
      have hbd : 1 ≤ countFin n (st.visited i) ∧ countFin n (st.visited i) ≤ 5 :=
        pedRun_visited_bounds_of_no_incPath hhas i
      exact bipartite_k23free_inducedEdges_le5 hbip hk23 (st.visited i) hbd.1 hbd.2
    have hsum_le : sumFin n (fun i =>
        2 * G.inducedEdges (st.visited i) - (countFin n (st.visited i) - 1)) ≤ n * 6 := by
      rw [← sumFin_const n 6]
      exact sumFin_le hpoint
    dsimp only [st] at hineq hsum_le
    omega

/-- **Corollary (`altitude_q6_ge_5`):** `f(Q_6) ≥ 5` (resolves the `Q_6` half of Open Problem 2 of `arXiv:2612.43876v1`; `Q_7` remains open). -/
theorem altitude_q6_ge_5 : HasAltitudeGe (cubeGraph 6) 5 :=
  bipartite_k23free_6reg_altitude_ge_5 (pow2_pos 6) (cubeGraph 6)
    (cubeGraph_regular 6) (cubeGraph_bipartite 6) (cubeGraph_k23free 6)

/-- **Corollary (`altitude_qd_ge_5_of_ge_6`):** `f(Q_d) ≥ 5` for every `d ≥ 6`. -/
theorem altitude_qd_ge_5_of_ge_6 {d : Nat} (hd : 6 ≤ d) : HasAltitudeGe (cubeGraph d) 5 :=
  altitude_cube_mono hd altitude_q6_ge_5

end HypercubeAltitude
