module

public import Diameter.Defs
public import Diameter.FrozenSlot
public import Diameter.FrozenStep
import Diameter.BuildAfterFrozenStart

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart

open Real Frozen

/-- A slot in the forced-center chart, with the transverse coordinate scaled
to physical length. -/
def E (D h r : ℝ) : ℝ := D * sin h + r
def F (x : ℝ) : ℝ := √(4 - x ^ 2)
def F₁ (x : ℝ) : ℝ := -x / F x
def F₂ (x : ℝ) : ℝ := -4 / F x ^ 3

def G (D h r : ℝ) : ℝ := F (E D h r) - D * cos h

def GD (D h r : ℝ) : ℝ := F₁ (E D h r) * sin h - cos h
def Gh (D h r : ℝ) : ℝ := F₁ (E D h r) * (D * cos h) + D * sin h
def Gr (D h r : ℝ) : ℝ := F₁ (E D h r)
def GDD (D h r : ℝ) : ℝ := F₂ (E D h r) * sin h ^ 2
def GDh (D h r : ℝ) : ℝ :=
  F₂ (E D h r) * (D * cos h) * sin h + F₁ (E D h r) * cos h + sin h
def GDr (D h r : ℝ) : ℝ := F₂ (E D h r) * sin h
def Ghh (D h r : ℝ) : ℝ :=
  F₂ (E D h r) * (D * cos h) ^ 2 - F₁ (E D h r) * (D * sin h) + D * cos h
def Ghr (D h r : ℝ) : ℝ := F₂ (E D h r) * (D * cos h)
def Grr (D h r : ℝ) : ℝ := F₂ (E D h r)

structure Domain (n D h r : ℝ) : Prop where
  hn : 128 ≤ n
  upper : D ≤ 2
  lower : 2 - D ≤ 11 / n ^ 2
  angle : |h| ≤ 34.4 * kappa n / n ^ 2
  radius : |r| ≤ 36.61 / n ^ 2

namespace Domain

variable {n D h r : ℝ}

theorem of_eps {n : ℕ} (hn : 128 ≤ n) (upper : D ≤ 2)
    (lower : 2 - D ≤ 11 / (n : ℝ) ^ 2)
    (angle : |h| ≤ 34.4 * kappa n / (n : ℝ) ^ 2)
    (radius : |r| ≤ eps n * 5.82) : Domain n D h r := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨by exact_mod_cast hn, upper, lower, angle, radius.trans ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)^2)]
  linarith only [(eps_bounds hn).2]

end Domain
end Erdos1045.Box.Chart
