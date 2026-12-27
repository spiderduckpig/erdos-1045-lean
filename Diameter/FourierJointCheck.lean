module

public import Diameter.FiltersSector

/-!
# Rational sector and remainder tests for a common quadratic comparison
-/

@[expose] public section

namespace Erdos1045.Secant.Joint

def diskTest (b R x d h L K c l k : ℚ) : Bool :=
  decide (x < 1 ∧
    0 ≤ x ∧
    0 ≤ d ∧
    d^2+x^2 ≤ 1 ∧
    b ≤ 1 ∧
    1-(1-b^2/2)*d+b*x ≤ h ∧
    0 ≤ L ∧
    L < 1 ∧
    L*(1-x+2*R) ≤ 3*(1-x) ∧
    0 < K ∧
    h*(1+L)^2 ≤ (1-L)*((K+L)*(2-h)-2*(1+L)) ∧
    K < c ∧
    (l*(1-x^2)^2+c*x^2)*(c+L) ≤ L*c ∧
    K*c ≤ (k*(1-x^2)^2-c*x^2)*(c-K))

def errorTest (x ae ao D : ℚ) : Bool :=
  decide (0 < ae ∧ 0 < ao ∧
    x^2/2 + (x^2/ae + x^4/ao)/(1-x^2)^2 ≤ D)

theorem disk_sound {b R x d h L K c l k : ℚ} (ht : diskTest b R x d h L K c l k = true) :
    Filters.DiskPrice b R x d h L K c l k := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13⟩ :=
    of_decide_eq_true ht
  constructor
  · exact_mod_cast p0
  · exact_mod_cast p1
  · exact_mod_cast p2
  · exact_mod_cast p3
  · exact_mod_cast p4
  · exact_mod_cast p5
  · exact_mod_cast p6
  · exact_mod_cast p7
  · exact_mod_cast p8
  · exact_mod_cast p9
  · exact_mod_cast p10
  · exact_mod_cast p11
  · exact_mod_cast p12
  · exact_mod_cast p13

theorem error_sound {x ae ao D : ℚ} (ht : errorTest x ae ao D = true) :
    0 < (ae:ℝ) ∧ 0 < (ao:ℝ) ∧
      (x:ℝ)^2/2 + ((x:ℝ)^2/ae + (x:ℝ)^4/ao)/(1-(x:ℝ)^2)^2 ≤ D := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true ht
  refine ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, ?_⟩
  exact_mod_cast h₃

end Erdos1045.Secant.Joint
