module

public import Diameter.PerimeterGreen
public import Diameter.IntervalPi
public import Diameter.IntervalLog
import Diameter.BuildAfterTailFilter

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real

/-- Two choices of sign recover the maximum defining W by their mean. -/
def H (u t : ℝ) : ℝ := P t + u * sin (3*t)

def A (u t : ℝ) : ℝ :=
  (sin (3*t) - u * cos (3*t))/3 + sin t * (1 + log (2*sin t)) + (π/2 - t) * cos t

def node (p : ℚ) : ℝ := (p : ℝ) * (π/2)

def θ (p : ℚ) : QI := (QI.pi.scale (p/2)).round (10^10)

def twiceSin (p : ℚ) : QI := (((θ p).sin 19).round (10^10)).scale 2

def checks (p : ℚ) : Bool := decide (0 < (twiceSin p).lo)

def pointH (u p : ℚ) : QI :=
  let x := θ p
  let c := (x.cos 19).round (10^10)
  let s := (x.sin 19).round (10^10)
  let l := ((twiceSin p).log 11).round (10^10)
  let d := (QI.pi.scale (1/2)).round (10^10) - x
  let c₃ := ((x.scale 3).cos 30).round (10^10)
  let s₃ := ((x.scale 3).sin 30).round (10^10)
  c₃ + c * (QI.point 1 + l) - d * s + s₃.scale u

def pointA (u p : ℚ) : QI :=
  let x := θ p
  let c := (x.cos 19).round (10^10)
  let s := (x.sin 19).round (10^10)
  let l := ((twiceSin p).log 11).round (10^10)
  let d := (QI.pi.scale (1/2)).round (10^10) - x
  let c₃ := ((x.scale 3).cos 30).round (10^10)
  let s₃ := ((x.scale 3).sin 30).round (10^10)
  (s₃ - c₃.scale u).scale (1/3) + s * (QI.point 1 + l) + d * c

theorem holds_θ (p : ℚ) : (θ p).Holds (node p) := by
  have h := (QI.holds_pi.scale (p/2)).round (10^10) (by decide)
  rw [Rat.cast_div, Rat.cast_ofNat, show (p : ℝ) / 2 * π = node p by unfold node; ring] at h
  exact h

theorem holds_half : ((QI.pi.scale (1/2)).round (10^10)).Holds (π/2) := by
  have h := (QI.holds_pi.scale (1/2)).round (10^10) (by decide)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, show (1:ℝ) / 2 * π = π/2 by ring] at h
  exact h

theorem point_bounds (u p : ℚ) (hc : checks p = true) :
    (pointH u p).Holds (H u (node p)) ∧ (pointA u p).Holds (A u (node p)) := by
  have h := holds_θ p
  have h₁ := (h.cos 19).round (10^10) (by decide)
  have h₂ := (h.sin 19).round (10^10) (by decide)
  have h₃ := ((h.scale 3).cos 30).round (10^10) (by decide)
  have h₄ := ((h.scale 3).sin 30).round (10^10) (by decide)
  have hd := holds_half.sub h
  have hs : (twiceSin p).Holds (2 * sin (node p)) := by
    simpa only [twiceSin, Rat.cast_ofNat] using h₂.scale 2
  have hl := ((QI.holds_point 1).add ((hs.log 11 (of_decide_eq_true hc)).round (10^10) (by decide)))
  rw [Rat.cast_one] at hl
  rw [Rat.cast_ofNat] at h₃ h₄
  constructor
  · have he : H u (node p) = cos (3 * node p) + cos (node p) * (1 + log (2*sin (node p))) -
        (π/2 - node p) * sin (node p) + (u : ℝ) * sin (3 * node p) := by
      unfold H P K
      ring
    rw [he]
    exact ((h₃.add (h₁.mul hl)).sub (hd.mul h₂)).add (h₄.scale u)
  · have ht := ((h₄.sub (h₃.scale u)).scale (1/3)).add (h₂.mul hl) |>.add (hd.mul h₁)
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, show ∀ x : ℝ, (1:ℝ) / 3 * x = x/3 by intro x; ring] at ht
    exact ht

end Erdos1045.Box.Green.Support
