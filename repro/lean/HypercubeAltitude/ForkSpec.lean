import HypercubeAltitude.ZeroSlackQ9

/-! Centred words. Author: Keven Crick. -/
namespace HypercubeAltitude.Fork

/-- Encode the equality pattern of the list of directions using first occurrence indices. -/
def sig (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc * 12 + (xs.idxOf x + 1)) 0

/-- Code a port by the patterns on its two arms, each including the central edge. -/
def left (w : List Nat) (i : Nat) : Nat := sig (w.take (i+1))
def right (w : List Nat) (i : Nat) : Nat := sig (w.drop i)

/-- One of two experiments. `none`: walk every step. `some i`: stay put at the
 i-th step (after exposing its edge). Zero-based. All ranks must strictly increase. -/
inductive Runs {d : Nat} (φ : EdgeOrdering (cubeGraph d)) (skip : Option Nat) :
    Nat → Nat → Fin (2^d) → List Nat → Prop where
  | nil (k r x) : Runs φ skip k r x []
  | step {k r : Nat} {x y : Fin (2^d)} {a : Nat} {w : List Nat}
      (ha : a < d) (hy : y.val = flipBit x.val a) (hr : r ≤ φ.rank x y)
      (rest : Runs φ skip (k+1) (φ.rank x y + 1) (if skip = some k then x else y) w) :
      Runs φ skip k r x (a :: w)

def Covers {d : Nat} (φ : EdgeOrdering (cubeGraph d))
    (ok : Nat → Bool) (rel : Nat → Nat → Bool) : Prop :=
  (∀ x w, Runs φ none 0 0 x w → ok (sig w) = true) ∧
  (∀ x w i, i < w.length → Runs φ (some i) 0 0 x w → rel (left w i) (right w i) = true)

/-- `words` is a finite concrete list of canonical direction lists. The empty word must be allowed. -/
def chooseWord (words : List (List Nat)) (c : Nat) : Bool :=
  words.any (fun w => sig w == c)

structure Budget (ok : Nat → Bool) (rel : Nat → Nat → Bool) (cost : Nat → Nat → Nat)
    (A B : Nat) : Prop where
  total : ∀ w : List Nat, ok (sig w) = true → w.length ≤ 9 →
    ((List.range w.length).map (cost (sig w))).sum ≤ B
  pair : ∀ w z : List Nat, ok (sig w) = true → ok (sig z) = true →
    w.length ≤ 9 → z.length ≤ 9 → ∀ i j, i < w.length → j < z.length →
    rel (left w i) (right z j) = true → rel (left z j) (right w i) = true →
    2*A ≤ cost (sig w) i + cost (sig z) j

end HypercubeAltitude.Fork
