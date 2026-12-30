import HypercubeAltitude.ForkSpec
import HypercubeAltitude.Charge

/-!
# Fork-Charge Bridge (`ForkBridge`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Connects increasing trails in `(cubeGraph d, φ)` avoiding `6`-paths to the centred-word
`Runs` / `Covers` / `Budget` contract (`ForkSpec`) and the whole-trail Graham–Kleitman
charging inequality (`Charge.gk_charge`), proving `d * A ≤ B`.
-/

namespace HypercubeAltitude.Fork

private def findFlip (x y : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => if y == flipBit x d then d else findFlip x y d

private theorem findFlip_eq {d x y a : Nat} (ha : a < d) (hy : y = flipBit x a) :
    findFlip x y d = a := by
  induction d with
  | zero => omega
  | succ d ih =>
    unfold findFlip
    by_cases h : y = flipBit x d
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      exact (flipBit_inj (hy.symm.trans h)).symm
    · have hbeq : (y == flipBit x d) = false := beq_false_of_ne h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hne : a ≠ d := fun he => h (by rw [hy, he])
      exact ih (by omega)

private theorem findFlip_of_adj {d : Nat} {x y : Fin (2 ^ d)}
    (hadj : (cubeGraph d).adj x y = true) :
    findFlip x.val y.val d < d ∧ y.val = flipBit x.val (findFlip x.val y.val d) := by
  rcases (cubeGraph_adj_iff d x y).mp hadj with ⟨a, ha, hy⟩
  rw [findFlip_eq ha hy]
  exact ⟨ha, hy⟩

private theorem findFlip_symm {d : Nat} {x y : Fin (2 ^ d)}
    (hadj : (cubeGraph d).adj x y = true) :
    findFlip y.val x.val d = findFlip x.val y.val d := by
  rcases (cubeGraph_adj_iff d x y).mp hadj with ⟨a, ha, hy⟩
  have hx : x.val = flipBit y.val a := by rw [hy, flipBit_flipBit]
  rw [findFlip_eq ha hy, findFlip_eq ha hx]

private def trailWord (d : Nat) : List (Fin (2 ^ d)) → List Nat
  | [] => []
  | [_] => []
  | u :: v :: rest => findFlip u.val v.val d :: trailWord d (v :: rest)

private theorem trailWord_length (d : Nat) (ws : List (Fin (2 ^ d))) :
    (trailWord d ws).length = ws.length - 1 := by
  induction ws with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ =>
      simp only [trailWord, List.length_cons]
      simp only [List.length_cons] at ih
      omega

private theorem trailWord_getElem (d : Nat) (ws : List (Fin (2 ^ d))) :
    ∀ t (ht : t + 1 < ws.length),
      (trailWord d ws)[t]'(by rw [trailWord_length]; omega) =
        findFlip (ws[t]'(by omega)).val (ws[t + 1]'ht).val d := by
  induction ws with
  | nil =>
    intro t ht
    simp only [List.length_nil] at ht
    omega
  | cons _ tl ih =>
    intro t ht
    cases tl with
    | nil =>
      simp only [List.length_cons, List.length_nil] at ht
      omega
    | cons _ _ =>
      cases t with
      | zero => rfl
      | succ t' =>
        simp only [trailWord, List.getElem_cons_succ]
        exact ih t' (by simp only [List.length_cons] at ht ⊢; omega)

private theorem trailWord_drop (d : Nat) (ws : List (Fin (2 ^ d))) (m : Nat) :
    trailWord d (ws.drop m) = (trailWord d ws).drop m := by
  induction m generalizing ws with
  | zero =>
    cases ws with
    | nil => rfl
    | cons _ tl =>
      cases tl <;> rfl
  | succ m ih =>
    cases ws with
    | nil => rfl
    | cons _ tl =>
      cases tl with
      | nil => cases m <;> rfl
      | cons v rest => exact ih (v :: rest)

private theorem isIncTrail_step_adj {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (htr : IsIncTrail G φ ws) :
    ∀ t (ht : t + 1 < ws.length), G.adj (ws[t]'(by omega)) (ws[t + 1]'ht) = true := by
  induction ws with
  | nil => exact False.elim htr
  | cons _ tl ih =>
    intro t ht
    cases tl with
    | nil =>
      simp only [List.length_cons, List.length_nil] at ht
      omega
    | cons _ _ =>
      cases t with
      | zero => exact isIncTrail_head_adj htr
      | succ t' =>
        exact ih (isIncTrail_tail htr) t' (by simp only [List.length_cons] at ht ⊢; omega)

private def TrailRankGe {d : Nat} (φ : EdgeOrdering (cubeGraph d)) (r : Nat) :
    List (Fin (2 ^ d)) → Prop
  | [] => True
  | [_] => True
  | u :: v :: _ => r ≤ φ.rank u v

private theorem runs_of_isIncTrail {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    {skip : Option Nat} {k r : Nat} {x : Fin (2 ^ d)} {rest : List (Fin (2 ^ d))}
    (hskip : ∀ m, k ≤ m → skip ≠ some m)
    (htr : IsIncTrail (cubeGraph d) φ (x :: rest))
    (hr : TrailRankGe φ r (x :: rest)) :
    Runs φ skip k r x (trailWord d (x :: rest)) := by
  induction rest generalizing k r x with
  | nil => exact Runs.nil k r x
  | cons y tl ih =>
    have hadj : (cubeGraph d).adj x y = true := isIncTrail_head_adj htr
    have hfl := findFlip_of_adj hadj
    have hne : skip ≠ some k := hskip k (Nat.le_refl k)
    have htail : IsIncTrail (cubeGraph d) φ (y :: tl) := isIncTrail_tail htr
    have hr_tail : TrailRankGe φ (φ.rank x y + 1) (y :: tl) := by
      cases tl with
      | nil => trivial
      | cons _ _ => exact htr.2.1
    have hnext := ih (k := k + 1) (r := φ.rank x y + 1) (x := y)
      (fun m hm => hskip m (by omega)) htail hr_tail
    simp only [trailWord]
    refine Runs.step hfl.1 hfl.2 hr ?_
    simp only [hne, ↓reduceIte]
    exact hnext

private theorem runs_fork_prefix {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    (t : Nat) :
    ∀ {k r : Nat} {x : Fin (2 ^ d)} {rest : List (Fin (2 ^ d))} {suf : List Nat},
      IsIncTrail (cubeGraph d) φ (x :: rest) →
      TrailRankGe φ r (x :: rest) →
      ∀ (ht : t + 1 < (x :: rest).length),
      Runs φ (some (k + t)) (k + t + 1)
        (φ.rank ((x :: rest)[t]'(by omega)) ((x :: rest)[t + 1]'ht) + 1)
        ((x :: rest)[t]'(by omega)) suf →
      Runs φ (some (k + t)) k r x ((trailWord d (x :: rest)).take (t + 1) ++ suf) := by
  induction t with
  | zero =>
    intro k r x rest suf htr hr ht hsuf
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at ht
      omega
    | cons y _ =>
      have hadj : (cubeGraph d).adj x y = true := isIncTrail_head_adj htr
      have hfl := findFlip_of_adj hadj
      simp only [Nat.add_zero] at hsuf ⊢
      simp only [trailWord, List.take, List.cons_append, List.nil_append]
      refine Runs.step hfl.1 hfl.2 hr ?_
      simp only [↓reduceIte]
      exact hsuf
  | succ t' ih =>
    intro k r x rest suf htr hr ht hsuf
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at ht
      omega
    | cons y tl =>
      have hadj : (cubeGraph d).adj x y = true := isIncTrail_head_adj htr
      have hfl := findFlip_of_adj hadj
      have htail : IsIncTrail (cubeGraph d) φ (y :: tl) := isIncTrail_tail htr
      have hr_tail : TrailRankGe φ (φ.rank x y + 1) (y :: tl) := by
        cases tl with
        | nil => trivial
        | cons _ _ => exact htr.2.1
      have hht' : t' + 1 < (y :: tl).length := by
        simp only [List.length_cons] at ht ⊢
        omega
      have hkt : k + (t' + 1) = (k + 1) + t' := by omega
      have hne : (some (k + (t' + 1)) : Option Nat) ≠ some k := by
        intro h
        simp only [Option.some.injEq] at h
        omega
      rw [hkt] at hsuf
      have hnext := ih (k := k + 1) (r := φ.rank x y + 1) (x := y) htail hr_tail hht' hsuf
      simp only [trailWord, List.take, List.cons_append]
      refine Runs.step hfl.1 hfl.2 hr ?_
      simp only [hne, ↓reduceIte]
      rw [hkt]
      exact hnext

private theorem isIncTrail_drop_after {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    {zs : List (Fin (2 ^ d))} (htz : IsIncTrail (cubeGraph d) φ zs) :
    ∀ j (hj : j + 1 < zs.length),
      ∃ tail : List (Fin (2 ^ d)),
        zs.drop (j + 1) = zs[j + 1]'hj :: tail ∧
        IsIncTrail (cubeGraph d) φ (zs[j + 1]'hj :: tail) ∧
        TrailRankGe φ (φ.rank (zs[j]'(by omega)) (zs[j + 1]'hj) + 1) (zs[j + 1]'hj :: tail) := by
  induction zs with
  | nil => exact False.elim htz
  | cons _ tl ih =>
    intro j hj
    cases tl with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hj
      omega
    | cons b rest =>
      cases j with
      | zero =>
        refine ⟨rest, ?_, isIncTrail_tail htz, ?_⟩
        · cases rest <;> rfl
        · cases rest with
          | nil => trivial
          | cons _ _ => exact htz.2.1
      | succ j' =>
        have hj' : j' + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        rcases ih (isIncTrail_tail htz) j' hj' with ⟨tail, hdrop, htr', hr'⟩
        exact ⟨tail, hdrop, htr', hr'⟩

private theorem left_splice {w z : List Nat} {i j : Nat} (hi : i < w.length) :
    left (w.take (i + 1) ++ z.drop (j + 1)) i = left w i := by
  unfold left
  congr 1
  have hlen : (w.take (i + 1)).length = i + 1 := by
    rw [List.length_take]
    omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem right_splice {w z : List Nat} {i j : Nat}
    (hi : i < w.length) (hj : j < z.length) (heq : w[i]'hi = z[j]'hj) :
    right (w.take (i + 1) ++ z.drop (j + 1)) i = right z j := by
  unfold right
  congr 1
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_append, List.length_take]
    omega
  · intro t _ _
    rw [List.getElem_drop, List.getElem_drop]
    have htk : (w.take (i + 1)).length = i + 1 := by
      rw [List.length_take]
      omega
    cases t with
    | zero =>
      have hlt : i + 0 < (w.take (i + 1)).length := by omega
      rw [List.getElem_append_left hlt, List.getElem_take]
      simp only [Nat.add_zero]
      exact heq
    | succ t' =>
      have hge : (w.take (i + 1)).length ≤ i + (t' + 1) := by omega
      rw [List.getElem_append_right hge, List.getElem_drop]
      have hidx : j + 1 + (i + (t' + 1) - (w.take (i + 1)).length) = j + (t' + 1) := by omega
      simp only [hidx]

private theorem rel_of_opposite_steps {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    {ok : Nat → Bool} {rel : Nat → Nat → Bool}
    (hc : Covers φ ok rel)
    {ws zs : List (Fin (2 ^ d))}
    (htw : IsIncTrail (cubeGraph d) φ ws) (htz : IsIncTrail (cubeGraph d) φ zs)
    {i j : Nat} (hi : i + 1 < ws.length) (hj : j + 1 < zs.length)
    (hu : ws[i]'(by omega) = zs[j + 1]'hj) (hv : ws[i + 1]'hi = zs[j]'(by omega)) :
    rel (left (trailWord d ws) i) (right (trailWord d zs) j) = true := by
  cases ws with
  | nil => exact False.elim htw
  | cons x0 rest =>
    rcases isIncTrail_drop_after htz j hj with ⟨tail, hdrop, htr_tail, hr_tail⟩
    have hrank_eq : φ.rank ((x0 :: rest)[i]'(by omega)) ((x0 :: rest)[i + 1]'hi) =
        φ.rank (zs[j]'(by omega)) (zs[j + 1]'hj) := by
      rw [hu, hv, φ.symm]
    have hruns_suf : Runs φ (some i) (i + 1)
        (φ.rank (zs[j]'(by omega)) (zs[j + 1]'hj) + 1)
        (zs[j + 1]'hj) (trailWord d (zs[j + 1]'hj :: tail)) :=
      runs_of_isIncTrail
        (fun m hm h => by simp only [Option.some.injEq] at h; omega)
        htr_tail hr_tail
    rw [← hdrop, trailWord_drop, ← hrank_eq, ← hu] at hruns_suf
    have hr0 : TrailRankGe φ 0 (x0 :: rest) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact Nat.zero_le _
    have hruns_fork : Runs φ (some i) 0 0 x0
        ((trailWord d (x0 :: rest)).take (i + 1) ++ (trailWord d zs).drop (j + 1)) := by
      have h := runs_fork_prefix i (k := 0) (r := 0) htw hr0 hi
        (by simpa only [Nat.zero_add] using hruns_suf)
      simpa only [Nat.zero_add] using h
    have hiw : i < (trailWord d (x0 :: rest)).length := by
      rw [trailWord_length]
      omega
    have hjz : j < (trailWord d zs).length := by
      rw [trailWord_length]
      omega
    have hi_splice : i < ((trailWord d (x0 :: rest)).take (i + 1) ++ (trailWord d zs).drop (j + 1)).length := by
      rw [List.length_append, List.length_take]
      omega
    have hrel := hc.2 x0 _ i hi_splice hruns_fork
    have hadj : (cubeGraph d).adj ((x0 :: rest)[i]'(by omega)) ((x0 :: rest)[i + 1]'hi) = true :=
      isIncTrail_step_adj htw i hi
    have haxis : (trailWord d (x0 :: rest))[i]'hiw = (trailWord d zs)[j]'hjz := by
      rw [trailWord_getElem d (x0 :: rest) i hi, trailWord_getElem d zs j hj, ← hv, ← hu]
      exact (findFlip_symm hadj).symm
    rw [left_splice hiw, right_splice hiw hjz haxis] at hrel
    exact hrel

/-- Any covering fork specification with budget `(A, B)` on a `6`-path-free ordering of `Q_d`
forces `d * A ≤ B`. -/
theorem charge_bridge {d : Nat} {φ : EdgeOrdering (cubeGraph d)} {ok : Nat → Bool}
    {rel : Nat → Nat → Bool} {cost : Nat → Nat → Nat} {A B : Nat}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6)
    (hc : Covers φ ok rel)
    (hb : Budget ok rel cost A B) : d * A ≤ B := by
  have hok : ∀ ws, IsIncTrail (cubeGraph d) φ ws → ok (sig (trailWord d ws)) = true := by
    intro ws htr
    cases ws with
    | nil => exact False.elim htr
    | cons x rest =>
      have hr0 : TrailRankGe φ 0 (x :: rest) := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact Nat.zero_le _
      have hruns : Runs φ none 0 0 x (trailWord d (x :: rest)) :=
        runs_of_isIncTrail (fun _ _ h => by cases h) htr hr0
      exact hc.1 x (trailWord d (x :: rest)) hruns
  have hlen9 : ∀ ws, IsIncTrail (cubeGraph d) φ ws → (trailWord d ws).length ≤ 9 := by
    intro ws htr
    have hle10 := (cube_trail_q9_properties hno htr).1
    rw [trailWord_length]
    omega
  have hgk := gk_charge (cubeGraph d) φ
    (fun ws i => cost (sig (trailWord d ws)) i) A B
    (by
      intro ws htr
      have h := hb.total (trailWord d ws) (hok ws htr) (hlen9 ws htr)
      rw [trailWord_length] at h
      exact h)
    (by
      intro ws zs htw htz i j hi hj hu hv
      have hiw : i < (trailWord d ws).length := by rw [trailWord_length]; omega
      have hjz : j < (trailWord d zs).length := by rw [trailWord_length]; omega
      have hrel1 : rel (left (trailWord d ws) i) (right (trailWord d zs) j) = true :=
        rel_of_opposite_steps hc htw htz hi hj hu hv
      have hrel2 : rel (left (trailWord d zs) j) (right (trailWord d ws) i) = true :=
        rel_of_opposite_steps hc htz htw hj hi hv.symm hu.symm
      exact hb.pair (trailWord d ws) (trailWord d zs)
        (hok ws htw) (hok zs htz) (hlen9 ws htw) (hlen9 zs htz)
        i j hiw hjz hrel1 hrel2)
  rw [SimpleGraph.two_edgeCount_of_regular (cubeGraph_regular d), Nat.mul_assoc] at hgk
  exact Nat.le_of_mul_le_mul_left hgk (pow2_pos d)

end HypercubeAltitude.Fork
