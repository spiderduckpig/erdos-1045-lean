module

public import Diameter.PerimeterProfile

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform


def F (v : ℝ) : ℝ := (1-v)^3/3 - (1-v)^4/4

def G (v : ℝ) : ℝ := (1-v)^3/3

def base (x v : ℝ) : ℝ :=
  (0.08417 - 0.8545*x + 0.002*(0.57775 + 0.75*x))*F v + (0.57775 + 0.75*x)*x*G v

def hinge (x v : ℝ) : ℝ := x * G v - 0.2 * F v

def potential (x v : ℝ) : ℝ :=
  base x v + 1.201 * (hinge x (min v (5*x)) - hinge x (5*x))

def terminal (x : ℝ) : ℝ :=
  base x (3.968*x) + 1.201 * (hinge x (3.968*x) + (1-5*x)^4/60)

def mass (j k : ℕ) : ℝ :=
  (j : ℝ)^2 * ((k : ℝ) - j)^2 / ((k : ℝ)^3 * ((k : ℝ)^2 - 1))

def earlyPrice (j k : ℕ) : ℝ :=
  if k = 2 then 0.28 else 0.35 + 4.3 * ((k : ℝ) - j) / 256

def early (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => early j k + if j < k+1 then mass j (k+1) * 0.215 * earlyPrice j (k+1) else 0

def start (j : ℕ) (x : ℝ) : ℝ :=
  if j ≤ 11 then base x (2*(j : ℝ)/25) else 0

def unitCost (j : ℕ) (x : ℝ) : ℝ :=
  1.013 * (terminal x - start j x) + early j 12

def scale (x : ℝ) : ℝ := 97.42 * (1 - 1.4*x^2)^2

def chord (x : ℝ) : ℝ := 3.142*x*(1 - 1.4*x^2)

def charge (x : ℝ) : ℝ := chord x * (2 + chord x) / 2

def budget (j : ℕ) : ℝ := if j = 1 then 0.67 else 0.999

end Erdos1045.Perimeter.Uniform
