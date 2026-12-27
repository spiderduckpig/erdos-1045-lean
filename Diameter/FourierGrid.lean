module

public import Diameter.Defs

/-!
# Integer tests for the short-prefix spectral margin

The tail of the squared chord multipliers obeys a scalar second-difference
equation. Keeping an upper bound for its successive differences allows an
outward-rounded test with linear work per order.
-/

@[expose] public section

namespace Erdos1045.Spectral.Grid

/-- Units per real number in the fixed-point inequalities. -/
def sc : ℕ := 10^10

def pn (j : ℕ) := 3141592653590 * j
def pd (n : ℕ) := 1000000000000 * n

/-- Positive terms of the sine polynomial with common denominator. -/
def plus (x d : ℕ) : ℕ :=
  x * (121645100408832000 * d^18 + 1013709170073600 * d^14 * x^4 +
    335221286400 * d^10 * x^8 + 19535040 * d^6 * x^12 + 342 * d^2 * x^16)

def minus (x d : ℕ) : ℕ :=
  x^3 * (20274183401472000 * d^16 + 24135932620800 * d^12 * x^4 +
    3047466240 * d^8 * x^8 + 93024 * d^4 * x^12 + x^16)

def den (d : ℕ) : ℕ := 121645100408832000 * d^19

def smallSin (n j : ℕ) : ℕ :=
  ((plus (pn j) (pd n) - minus (pn j) (pd n)) * sc) / den (pd n)

def foldIndex (n j : ℕ) := min (j%n) (n-j%n)
def bot (n j : ℕ) := smallSin n (foldIndex n j) - 1
def top (n j : ℕ) := smallSin n (foldIndex n j) + 2

def t (n : ℕ) := 2 * (n/4) + 1
def pos (n l : ℕ) : Bool := t n * l / n % 2 == 0
def lo (n l : ℕ) := sc * bot n (t n*l) / top n l
def hi (n l : ℕ) := sc * top n (t n*l) / bot n l + 1

/-- Upper and lower bounds on sc times the Dirichlet kernel, each
represented by a difference of natural numbers. -/
def upP (n l : ℕ) := if pos n l then hi n l else 0
def upN (n l : ℕ) := if pos n l then 0 else lo n l
def lowP (n l : ℕ) := if pos n l then lo n l else 0
def lowN (n l : ℕ) := if pos n l then 0 else hi n l

def cp (n : ℕ) := if n%4 = 3 ∧ n ≤ 256 then 3*n+13 else if n%4 = 0 ∧ n ≤ 256 then 143 else 3
def cq (n : ℕ) := if n%4 = 3 ∧ n ≤ 256 then 2*n else if n%4 = 0 ∧ n ≤ 256 then 100 else 2

def first (n : ℕ) := (n - t n) * (sc/2)
def scale (n : ℕ) := 4 * cq n * sc
def rhs (n : ℕ) := 4 * cq n * first n + cp n * lo n 1
def base (n : ℕ) := cp n * sc * t n
def gap (n : ℕ) := if n%2 = 0 then 4 * cq n * (sc/100) * 14 * n else 0
def cost (n : ℕ) := base n + gap n

def checkAt (n l a b : ℕ) : Bool :=
  (4 * cq n * a + cp n * upP n l) * sc^2 ≤
    (4 * cq n * b + cp n * (t n * sc + upN n l)) * sc^2 +
      (rhs n - cost n) * (bot n (n/2*l))^2

/-- The state consists of frequency, upper tail sum, and upper first
difference. Both upper bounds are stored as differences. -/
def run (n : ℕ) (l a b da db : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let pa := da + lowN n l
    let pb := db + lowP n l
    let a' := a + pa
    let b' := b + pb
    decide (0 < bot n (l+1)) && checkAt n (l+1) a' b' && run n (l+1) a' b' pa pb k

def weightTest (n : ℕ) : Bool :=
  n%2 != 0 || decide (50 * rhs n + 25 * scale n > 50 * base n + 9 * n * scale n)

def test (n : ℕ) : Bool :=
  decide (cost n ≤ rhs n) && decide (0 < bot n 1) && weightTest n &&
    run n 1 (first n) 0 (first n) 0 (n/2-1)

/-- A block may have stride two where only odd orders are needed. -/
def block (start stride : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (start + stride * k) && block start stride k

end Erdos1045.Spectral.Grid
