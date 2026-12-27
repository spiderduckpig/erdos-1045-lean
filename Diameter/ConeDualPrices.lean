module

public import Diameter.ConeDualDefs
public import Diameter.FourierLayer
public import Diameter.PerimeterFlow
import Diameter.BuildGroup0170

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Dual

open Finset Perimeter Real Spectral

def vCoef (w : Dual) : ℝ := (w.boxes.map (fun t => t.2.2 * (1 - t.2.1))).sum

def sCoef (w : Dual) (n : ℕ) (C₂ : ℝ) : ℝ :=
  (w.boxes.map (fun t => t.2.2 * C₂ / (4 * t.2.1 * (1 - t.1) * (n : ℝ)^2))).sum

def sWeight (w : Dual) (n h : ℕ) (C₂ : ℝ) : ℝ :=
  if Even h then w.sCoef n C₂ * ((h : ℝ) * ((n:ℝ)-h) / n) else 0

def vWeight (w : Dual) (n h : ℕ) : ℝ :=
  if Odd h then w.vCoef * g n h else 0

def P (w : Dual) (n h : ℕ) (C₂ : ℝ) : ℝ :=
  (if h = 2 then w.proj / 2 else 0) + w.radial h * layerA n h (n/2)^2 -
    w.sWeight n h C₂ * layerB n h (n/2)^2 -
    ∑ k ∈ layers n, (w.xiX k * layerA n h k ^ 2 + w.xiI k * layerB n h k ^ 2)

def Q (w : Dual) (n h : ℕ) (C₂ : ℝ) : ℝ :=
  (if h = 2 then -w.proj else 0) +
    2 * (w.radial h - w.sWeight n h C₂) * layerA n h (n/2) * layerB n h (n/2) -
    ∑ k ∈ layers n, 2 * (w.xiX k + w.xiI k) * layerA n h k * layerB n h k

def R (w : Dual) (n h : ℕ) (C₂ : ℝ) : ℝ :=
  (if h = 2 then w.proj / 2 else 0) + w.radial h * layerB n h (n/2)^2 -
    w.sWeight n h C₂ * layerA n h (n/2)^2 + w.vWeight n h -
    ∑ k ∈ layers n, (w.xiX k * layerB n h k ^ 2 + w.xiI k * layerA n h k ^ 2)

def x (w : Dual) (n k : ℕ) : ℝ := w.xiX k + if k = n / 2 then w.far else 0

def i (w : Dual) (n k : ℕ) : ℝ := w.xiI k + if k = n / 2 then w.far else 0

def mass (n k : ℕ) : ℝ := 2 * weight n k / n

def splitE (n k : ℕ) (a : ℕ × ℕ × ℝ) : ℝ :=
  let j := a.1
  let h := a.2.1
  let l := j - h
  a.2.2 * ((if k = j then 1 else 0) -
    (if k = h then sin (angle n h) / sin (angle n j) * cos (angle n l) else 0) -
    (if k = l then sin (angle n l) / sin (angle n j) * cos (angle n h) else 0))

def splitT (n k : ℕ) (M : ℕ → ℝ) (a : ℕ × ℕ × ℝ) : ℝ :=
  let j := a.1
  let h := a.2.1
  let l := j - h
  a.2.2 * ((if k = h then sin (angle n h) / sin (angle n j) * M l else 0) +
    (if k = l then sin (angle n l) / sin (angle n j) * M h else 0))

def e (w : Dual) (n k : ℕ) : ℝ :=
  (if k = 1 then w.edge else 0) - w.log * mass n k -
    (if k = n/2 then w.far else 0) + (w.splits.map (splitE n k)).sum

/-- The target flag is true when testing the edge entropy. -/
def t (w : Dual) (n k : ℕ) (M : ℕ → ℝ) (entropy : Bool) : ℝ :=
  w.log * mass n k - (w.splits.map (splitT n k M)).sum -
    (if entropy = true ∧ k = 1 then 2 / (n : ℝ) else 0)

def d (w : Dual) (n : ℕ) (D₀ C₁ : ℝ) (entropy : Bool) : ℝ :=
  -w.edge + w.log * ((n:ℝ)-1) / n - w.mean * D₀ / (n:ℝ)^2 - w.far - 1.62 * w.proj -
    (∑ h ∈ layers n, w.radial h) * (2 * D₀ / (n:ℝ)^2) -
    (w.boxes.map (fun a => a.2.2 * (2*D₀*C₁) / (4*a.2.1*a.1))).sum -
    (if entropy then 0 else 2)

def zeta (w : Dual) (n : ℕ) : ℝ :=
  w.mean + 0.81 * w.proj - ∑ k ∈ layers n, w.xiX k

def total (w : Dual) (n : ℕ) (μ B : ℝ) : ℝ :=
  w.edge * (n:ℝ)^2 * ((cos (π / (2 * n)))⁻¹ - 1) / 2 - w.log * μ / 2 +
    (w.boxes.map (fun a => a.2.2 * B)).sum

def capRadius (n k priorU : ℕ) : ℝ :=
  let U := (priorU : ℝ) / 10000
  if priorU = 0 then 1 / sin (angle n k) else
  min (1 / sin (angle n k)) (((k : ℝ) + U + √(2*k*U)) * sin (angle n 1) / sin (angle n k))

def capHeight (B : ℕ) : ℝ :=
  if B = 0 then 2 else 1 - cos ((B : ℝ) / 100)

end Erdos1045.Cone.Dual
