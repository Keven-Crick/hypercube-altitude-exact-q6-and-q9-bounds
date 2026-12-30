import HypercubeAltitude.ForkTable

/-!
# Finite Table Certification to General `Budget` (`ForkBudget`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (zero Mathlib).

Proves that equal base-12 first-occurrence signatures on words of length `≤ 9`
determine the same word length and the same pairwise equality relation, hence
the same signatures on every prefix (`take`) and suffix (`drop`), and therefore
the same `left`/`right` port codes. Concludes `budget_of_table`: `sumsOk` and
`matrixOk` on a finite canonical table imply `Budget (chooseWord words) rel cost A B`.
-/

namespace HypercubeAltitude.Fork

private def encodeDigits (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 12 + d) 0

private def decodeRev : List Nat → Nat
  | [] => 0
  | d :: ds => decodeRev ds * 12 + d

private theorem encodeDigits_append_singleton (ds : List Nat) (d : Nat) :
    encodeDigits (ds ++ [d]) = encodeDigits ds * 12 + d := by
  simp only [encodeDigits, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem encodeDigits_reverse (ds : List Nat) :
    encodeDigits ds.reverse = decodeRev ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.reverse_cons, encodeDigits_append_singleton, ih]
    rfl

private theorem decodeRev_inj {rs₁ rs₂ : List Nat}
    (h₁ : ∀ d ∈ rs₁, 1 ≤ d ∧ d < 12)
    (h₂ : ∀ d ∈ rs₂, 1 ≤ d ∧ d < 12)
    (heq : decodeRev rs₁ = decodeRev rs₂) : rs₁ = rs₂ := by
  induction rs₁ generalizing rs₂ with
  | nil =>
    cases rs₂ with
    | nil => rfl
    | cons d₂ t₂ =>
      have hd₂ := h₂ d₂ List.mem_cons_self
      simp only [decodeRev] at heq
      omega
  | cons d₁ t₁ ih =>
    cases rs₂ with
    | nil =>
      have hd₁ := h₁ d₁ List.mem_cons_self
      simp only [decodeRev] at heq
      omega
    | cons d₂ t₂ =>
      have hd₁ := h₁ d₁ List.mem_cons_self
      have hd₂ := h₂ d₂ List.mem_cons_self
      simp only [decodeRev] at heq
      have ht : decodeRev t₁ = decodeRev t₂ := by omega
      have hd : d₁ = d₂ := by omega
      have hrest : t₁ = t₂ :=
        ih (fun d h => h₁ d (List.mem_cons_of_mem d₁ h))
           (fun d h => h₂ d (List.mem_cons_of_mem d₂ h)) ht
      rw [hd, hrest]

private theorem encodeDigits_inj {ds₁ ds₂ : List Nat}
    (h₁ : ∀ d ∈ ds₁, 1 ≤ d ∧ d < 12)
    (h₂ : ∀ d ∈ ds₂, 1 ≤ d ∧ d < 12)
    (heq : encodeDigits ds₁ = encodeDigits ds₂) : ds₁ = ds₂ := by
  have hrev : decodeRev ds₁.reverse = decodeRev ds₂.reverse := by
    rw [← encodeDigits_reverse, ← encodeDigits_reverse,
      List.reverse_reverse, List.reverse_reverse]
    exact heq
  have hreq : ds₁.reverse = ds₂.reverse :=
    decodeRev_inj
      (fun d hd => h₁ d (List.mem_reverse.mp hd))
      (fun d hd => h₂ d (List.mem_reverse.mp hd))
      hrev
  calc
    ds₁ = ds₁.reverse.reverse := (List.reverse_reverse ds₁).symm
    _ = ds₂.reverse.reverse := congrArg List.reverse hreq
    _ = ds₂ := List.reverse_reverse ds₂

private def sigDigits (xs : List Nat) : List Nat :=
  xs.map (fun x => xs.idxOf x + 1)

private theorem sig_eq_encodeDigits (xs : List Nat) :
    sig xs = encodeDigits (sigDigits xs) := by
  unfold sig encodeDigits sigDigits
  rw [List.foldl_map]

private theorem sigDigits_bounds {xs : List Nat} (hlen : xs.length ≤ 11) :
    ∀ d ∈ sigDigits xs, 1 ≤ d ∧ d < 12 := by
  intro d hd
  unfold sigDigits at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hlt : xs.idxOf x < xs.length := List.idxOf_lt_length_of_mem hx
  omega

private theorem sigDigits_eq_of_sig_eq {u w : List Nat}
    (hu : u.length ≤ 11) (hw : w.length ≤ 11) (h : sig u = sig w) :
    sigDigits u = sigDigits w := by
  rw [sig_eq_encodeDigits, sig_eq_encodeDigits] at h
  exact encodeDigits_inj (sigDigits_bounds hu) (sigDigits_bounds hw) h

private def SameEq (u w : List Nat) : Prop :=
  u.length = w.length ∧
  ∀ (a b : Nat) (ha : a < u.length) (hb : b < u.length)
    (ha' : a < w.length) (hb' : b < w.length),
    u[a]'ha = u[b]'hb ↔ w[a]'ha' = w[b]'hb'

private theorem getElem_congr_idx {xs : List Nat} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  cases h
  rfl

private theorem getElem_eq_iff_idxOf_eq {xs : List Nat} {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) :
    xs[a]'ha = xs[b]'hb ↔ xs.idxOf (xs[a]'ha) = xs.idxOf (xs[b]'hb) := by
  constructor
  · intro h
    rw [h]
  · intro h
    have hma : xs.idxOf (xs[a]'ha) < xs.length :=
      List.idxOf_lt_length_of_mem (List.getElem_mem ha)
    have hmb : xs.idxOf (xs[b]'hb) < xs.length :=
      List.idxOf_lt_length_of_mem (List.getElem_mem hb)
    calc
      xs[a]'ha = xs[xs.idxOf (xs[a]'ha)]'hma := (List.getElem_idxOf hma).symm
      _ = xs[xs.idxOf (xs[b]'hb)]'hmb := getElem_congr_idx hma hmb h
      _ = xs[b]'hb := List.getElem_idxOf hmb

private theorem ne_of_lt_idxOf {xs : List Nat} {x j : Nat}
    (hj : j < xs.idxOf x) (hlen : j < xs.length) : xs[j]'hlen ≠ x := by
  change j < xs.findIdx (· == x) at hj
  exact beq_eq_false_iff_ne.mp (List.not_of_lt_findIdx hj)

private theorem sameEq_of_sigDigits_eq {u w : List Nat}
    (h : sigDigits u = sigDigits w) : SameEq u w := by
  have ⟨hml, hmget⟩ := List.ext_getElem_iff.mp h
  have hlen : u.length = w.length := by
    simp only [sigDigits, List.length_map] at hml
    exact hml
  have hidx : ∀ (k : Nat) (hk : k < u.length) (hk' : k < w.length),
      u.idxOf (u[k]'hk) = w.idxOf (w[k]'hk') := by
    intro k hk hk'
    have hk1 : k < (sigDigits u).length := by
      simp only [sigDigits, List.length_map]
      exact hk
    have hk2 : k < (sigDigits w).length := by
      simp only [sigDigits, List.length_map]
      exact hk'
    have hget := hmget k hk1 hk2
    simp only [sigDigits, List.getElem_map] at hget
    exact Nat.add_right_cancel hget
  refine ⟨hlen, fun a b ha hb ha' hb' => ?_⟩
  rw [getElem_eq_iff_idxOf_eq ha hb, getElem_eq_iff_idxOf_eq ha' hb',
    hidx a ha ha', hidx b hb hb']

private theorem idxOf_eq_of_sameEq {u w : List Nat} (h : SameEq u w)
    {k : Nat} (hk : k < u.length) (hk' : k < w.length) :
    u.idxOf (u[k]'hk) = w.idxOf (w[k]'hk') := by
  have hm1 : u.idxOf (u[k]'hk) < u.length :=
    List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  have hm2 : w.idxOf (w[k]'hk') < w.length :=
    List.idxOf_lt_length_of_mem (List.getElem_mem hk')
  have hm1' : u.idxOf (u[k]'hk) < w.length := by
    rw [← h.1]
    exact hm1
  have hm2' : w.idxOf (w[k]'hk') < u.length := by
    rw [h.1]
    exact hm2
  have hle1 : w.idxOf (w[k]'hk') ≤ u.idxOf (u[k]'hk) := by
    apply Nat.le_of_not_lt
    intro hlt
    have hu : u[u.idxOf (u[k]'hk)]'hm1 = u[k]'hk := List.getElem_idxOf hm1
    have hw : w[u.idxOf (u[k]'hk)]'hm1' = w[k]'hk' :=
      (h.2 _ _ hm1 hk hm1' hk').mp hu
    exact ne_of_lt_idxOf hlt hm1' hw
  have hle2 : u.idxOf (u[k]'hk) ≤ w.idxOf (w[k]'hk') := by
    apply Nat.le_of_not_lt
    intro hlt
    have hw : w[w.idxOf (w[k]'hk')]'hm2 = w[k]'hk' := List.getElem_idxOf hm2
    have hu : u[w.idxOf (w[k]'hk')]'hm2' = u[k]'hk :=
      (h.2 _ _ hm2' hk hm2 hk').mpr hw
    exact ne_of_lt_idxOf hlt hm2' hu
  omega

private theorem sig_eq_of_sameEq {u w : List Nat} (h : SameEq u w) :
    sig u = sig w := by
  rw [sig_eq_encodeDigits, sig_eq_encodeDigits]
  apply congrArg encodeDigits
  apply List.ext_getElem
  · simp only [sigDigits, List.length_map]
    exact h.1
  · intro k hk1 hk2
    have hk : k < u.length := by
      simp only [sigDigits, List.length_map] at hk1
      exact hk1
    have hk' : k < w.length := by
      simp only [sigDigits, List.length_map] at hk2
      exact hk2
    simp only [sigDigits, List.getElem_map]
    exact congrArg (· + 1) (idxOf_eq_of_sameEq h hk hk')

private theorem sameEq_take {u w : List Nat} (h : SameEq u w) (n : Nat) :
    SameEq (u.take n) (w.take n) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_take, h.1]
  · intro a b ha hb ha' hb'
    have hau : a < u.length := Nat.lt_of_lt_of_le ha (List.length_take_le' n u)
    have hbu : b < u.length := Nat.lt_of_lt_of_le hb (List.length_take_le' n u)
    have haw : a < w.length := Nat.lt_of_lt_of_le ha' (List.length_take_le' n w)
    have hbw : b < w.length := Nat.lt_of_lt_of_le hb' (List.length_take_le' n w)
    simp only [List.getElem_take]
    exact h.2 a b hau hbu haw hbw

private theorem sameEq_drop {u w : List Nat} (h : SameEq u w) (n : Nat) :
    SameEq (u.drop n) (w.drop n) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_drop, h.1]
  · intro a b ha hb ha' hb'
    have hau : n + a < u.length := by rw [List.length_drop] at ha; omega
    have hbu : n + b < u.length := by rw [List.length_drop] at hb; omega
    have haw : n + a < w.length := by rw [List.length_drop] at ha'; omega
    have hbw : n + b < w.length := by rw [List.length_drop] at hb'; omega
    simp only [List.getElem_drop]
    exact h.2 (n + a) (n + b) hau hbu haw hbw

theorem length_eq_of_sig_eq {u w : List Nat}
    (hu : u.length ≤ 9) (hw : w.length ≤ 9) (h : sig u = sig w) :
    u.length = w.length :=
  (sameEq_of_sigDigits_eq (sigDigits_eq_of_sig_eq (by omega) (by omega) h)).1

theorem sig_take_eq_of_sig_eq {u w : List Nat}
    (hu : u.length ≤ 9) (hw : w.length ≤ 9) (h : sig u = sig w) (n : Nat) :
    sig (u.take n) = sig (w.take n) :=
  sig_eq_of_sameEq (sameEq_take
    (sameEq_of_sigDigits_eq (sigDigits_eq_of_sig_eq (by omega) (by omega) h)) n)

theorem sig_drop_eq_of_sig_eq {u w : List Nat}
    (hu : u.length ≤ 9) (hw : w.length ≤ 9) (h : sig u = sig w) (n : Nat) :
    sig (u.drop n) = sig (w.drop n) :=
  sig_eq_of_sameEq (sameEq_drop
    (sameEq_of_sigDigits_eq (sigDigits_eq_of_sig_eq (by omega) (by omega) h)) n)

theorem left_eq_of_sig_eq {u w : List Nat}
    (hu : u.length ≤ 9) (hw : w.length ≤ 9) (h : sig u = sig w) (i : Nat) :
    left u i = left w i :=
  sig_take_eq_of_sig_eq hu hw h (i + 1)

theorem right_eq_of_sig_eq {u w : List Nat}
    (hu : u.length ≤ 9) (hw : w.length ≤ 9) (h : sig u = sig w) (i : Nat) :
    right u i = right w i :=
  sig_drop_eq_of_sig_eq hu hw h i

private theorem mem_of_chooseWord {words : List (List Nat)} {c : Nat}
    (h : chooseWord words c = true) : ∃ u ∈ words, sig u = c := by
  unfold chooseWord at h
  obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h
  exact ⟨u, hu, beq_iff_eq.mp heq⟩

private theorem sumsOk_spec {words : List (List Nat)} {cost : Nat → Nat → Nat} {B : Nat}
    (hs : sumsOk words cost B = true) {u : List Nat} (hu : u ∈ words) :
    u.length ≤ 9 ∧ ((List.range u.length).map (cost (sig u))).sum ≤ B := by
  unfold sumsOk at hs
  have hall := List.all_eq_true.mp hs u hu
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hall
  exact hall

private theorem mem_ports_flatMap {words : List (List Nat)} {cost : Nat → Nat → Nat}
    {u : List Nat} (hu : u ∈ words) {i : Nat} (hi : i < u.length) :
    (⟨left u i, right u i, cost (sig u) i⟩ : Port) ∈ words.flatMap (ports cost) := by
  apply List.mem_flatMap.mpr
  refine ⟨u, hu, ?_⟩
  unfold ports
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem twoOk_spec {rel : Nat → Nat → Bool} {A : Nat} {p q : Port}
    (ht : twoOk rel A p q = true)
    (h1 : rel p.lhs q.rhs = true) (h2 : rel q.lhs p.rhs = true) :
    2 * A ≤ p.value + q.value := by
  unfold twoOk at ht
  rw [h1, h2] at ht
  simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at ht
  exact ht

theorem budget_of_table
    (words : List (List Nat)) (rel : Nat → Nat → Bool) (cost : Nat → Nat → Nat) (A B : Nat)
    (hs : sumsOk words cost B = true)
    (hp : matrixOk rel A (words.flatMap (ports cost)) (words.flatMap (ports cost)) = true) :
    Budget (chooseWord words) rel cost A B := by
  refine ⟨?_, ?_⟩
  · intro w hw hlen
    obtain ⟨u, hu, hsig⟩ := mem_of_chooseWord hw
    have ⟨hulen, husum⟩ := sumsOk_spec hs hu
    have hle : u.length = w.length := length_eq_of_sig_eq hulen hlen hsig
    rw [← hle, ← hsig]
    exact husum
  · intro w z hw hz hwlen hzlen i j hi hj h1 h2
    obtain ⟨u, hu, hsu⟩ := mem_of_chooseWord hw
    obtain ⟨v, hv, hsv⟩ := mem_of_chooseWord hz
    have hulen : u.length ≤ 9 := (sumsOk_spec hs hu).1
    have hvlen : v.length ≤ 9 := (sumsOk_spec hs hv).1
    have hlu : u.length = w.length := length_eq_of_sig_eq hulen hwlen hsu
    have hlv : v.length = z.length := length_eq_of_sig_eq hvlen hzlen hsv
    have hiu : i < u.length := by rw [hlu]; exact hi
    have hjv : j < v.length := by rw [hlv]; exact hj
    let p : Port := ⟨left u i, right u i, cost (sig u) i⟩
    let q : Port := ⟨left v j, right v j, cost (sig v) j⟩
    have hp_mem : p ∈ words.flatMap (ports cost) := mem_ports_flatMap hu hiu
    have hq_mem : q ∈ words.flatMap (ports cost) := mem_ports_flatMap hv hjv
    have htwo : twoOk rel A p q = true := by
      unfold matrixOk at hp
      exact List.all_eq_true.mp (List.all_eq_true.mp hp p hp_mem) q hq_mem
    have h1' : rel p.lhs q.rhs = true := by
      change rel (left u i) (right v j) = true
      rw [left_eq_of_sig_eq hulen hwlen hsu i, right_eq_of_sig_eq hvlen hzlen hsv j]
      exact h1
    have h2' : rel q.lhs p.rhs = true := by
      change rel (left v j) (right u i) = true
      rw [left_eq_of_sig_eq hvlen hzlen hsv j, right_eq_of_sig_eq hulen hwlen hsu i]
      exact h2
    have hbound : 2 * A ≤ p.value + q.value := twoOk_spec htwo h1' h2'
    change 2 * A ≤ cost (sig u) i + cost (sig v) j at hbound
    rw [hsu, hsv] at hbound
    exact hbound

end HypercubeAltitude.Fork
