module

public import Diameter.Defs
public import Diameter.SecantPade
public import Diameter.IntervalSqrt

/-!
# Rational comparisons for a rectangular layer

The search for an anchor and a cut is separate from the certificate.
Any anchor and cut satisfying `Test` are valid.
-/

@[expose] public section

namespace Erdos1045.Secant.Rectangle

section Certificate

variable {α : Type*} [Field α] [LinearOrder α]

def Quadratic (A B C L R : α) : Prop :=
  (0 < A ∧ B^2 ≤ 4*A*C) ∨
  (0 ≤ A*L^2 + B*L + C ∧ 0 ≤ A*R^2 + B*R + C ∧
    (A ≤ 0 ∨ 0 ≤ 2*A*L + B ∨ 2*A*R + B ≤ 0))

def Outer (x i e t R H L a : α) : Prop :=
  0 < a ∧
  Quadratic (x+(i-x)*H*(2-H) + t*(weight (R/a)/a^2))
    (-2*x+(e+2*x)*H + t*(1-1/a-2*(weight (R/a)/a^2)*a))
    (x + t*(weight a*(a-1)^2 - (a-1) + (weight (R/a)/a^2)*a^2)) L R

def Test (x i e t R H L a : α) : Prop :=
  H ≤ 2 ∧ 0 ≤ t ∧ 0 ≤ x + t*weight R ∧
    ((x ≤ i ∧ (0 ≤ e+2*x ∨ Outer x i e t R H 0 a)) ∨
     (i < x ∧ (2*(x-i)*R ≤ e+2*x ∨
       (1 ≤ (e+2*x)/(2*(x-i)) ∧ (e+2*x)/(2*(x-i)) ≤ L ∧ 1 < L ∧
        (x + t*weight L)*(L-1)^2 ≥ (x-i)*(L-(e+2*x)/(2*(x-i)))^2 ∧
        (R ≤ L ∨ ((e+2*x)/(2*(x-i)) ≤ L*(1-H) ∧ Outer x i e t R H L a))))))

instance (A B C L R : α) : Decidable (Quadratic A B C L R) := by unfold Quadratic; infer_instance
instance (x i e t R H L a : α) : Decidable (Outer x i e t R H L a) := by
  unfold Outer
  infer_instance
instance (x i e t R H L a : α) : Decidable (Test x i e t R H L a) := by
  unfold Test
  infer_instance

end Certificate

def anchor (x i e t R H : ℚ) : ℚ :=
  let A := x+(i-x)*H*(2-H)
  let d := -2*x+(e+2*x)*H+t
  let s := (QI.sqrtTick (d^2+8*A*t) (10^18) : ℚ) / 10^18
  (⌊min R (2*t/(d+s)) * 10^8⌋₊ : ℚ) / 10^8

def cut (x i e R H : ℚ) : ℚ :=
  if H < 1 then min R ((e+2*x)/(2*(x-i))/(1-H)) else R

def pass (x i e t R H : ℚ) : Bool :=
  decide (Test x i e t R H (cut x i e R H) (anchor x i e t R H))

def Check (X I E T M B : QI) : Bool := pass X.lo I.lo E.lo T.lo M.hi B.hi

end Erdos1045.Secant.Rectangle
