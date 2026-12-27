module

public import Diameter.Defs
import Diameter.BuildAfterIntervalLog

/-!
# Integer tests for contact and three-segment identities

A prefix is the coefficient vector of a cycle vertex as a linear
combination of the unit directions. The full prefix is the closure
relation. Subtracting its multiples allows either lift of an arc.
-/

@[expose] public section

namespace Erdos1045.Sine

namespace Coeff

def start (c : List ℕ) (j : ℕ) := (c.take j).sum

def block : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, i => if i < x then 0 else block xs (i-x) + 1

def valid (c : List ℕ) (i : ℕ) : Bool :=
  let j := block c i
  decide (j < c.length ∧ start c j ≤ i ∧ i < start c (j+1))

def centered (c : List ℕ) (i j : ℕ) : Bool :=
  valid c i && (start c ((block c i + 1) % c.length) == j)

def unit (i k : ℕ) : ℤ := if i = k then 1 else 0

def «prefix» (c : List ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | j+1, k => «prefix» c j k + (-1 : ℤ)^j * unit (start c j) k

def slot (c : List ℕ) (i k : ℕ) : ℤ :=
  let j := block c i
  «prefix» c (j+1) k - (-1 : ℤ)^j * unit i k

def lift (n i k : ℕ) : ℤ := (-1 : ℤ)^(i/n) * unit (i%n) k

def multiple (c : List ℕ) (r : ℕ → ℤ) : Bool :=
  (List.range c.sum).all fun k => r k == r 0 * «prefix» c c.length k

def oriented (c : List ℕ) (i j a b e : ℕ) : Bool :=
  multiple c fun k =>
    slot c i k - slot c j k - (lift c.sum a k - lift c.sum b k + lift c.sum e k)

end Coeff

def Contact (c : List ℕ) (i j : ℕ) : Bool := Coeff.centered c i j || Coeff.centered c j i

def Cross (c : List ℕ) (i j a b e : ℕ) : Bool :=
  (Coeff.valid c i && Coeff.valid c j) &&
    (Coeff.oriented c i j a b e || Coeff.oriented c j i a b e)

end Erdos1045.Sine
