import HypercubeAltitude.ForkSpec

namespace HypercubeAltitude.Fork

structure Port where
  lhs : Nat
  rhs : Nat
  value : Nat

def ports (cost : Nat → Nat → Nat) (w : List Nat) : List Port :=
  (List.range w.length).map (fun i => ⟨left w i, right w i, cost (sig w) i⟩)

def sumsOk (words : List (List Nat)) (cost : Nat → Nat → Nat) (B : Nat) : Bool :=
  words.all (fun w => decide (w.length ≤ 9) &&
    decide (((List.range w.length).map (cost (sig w))).sum ≤ B))

def twoOk (rel : Nat → Nat → Bool) (A : Nat) (p q : Port) : Bool :=
  decide (2*A ≤ p.value + q.value) || !(rel p.lhs q.rhs) || !(rel q.lhs p.rhs)

def matrixOk (rel : Nat → Nat → Bool) (A : Nat) (ps qs : List Port) : Bool :=
  ps.all (fun p => qs.all (fun q => twoOk rel A p q))

end HypercubeAltitude.Fork
