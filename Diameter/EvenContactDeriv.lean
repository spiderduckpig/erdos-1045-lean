module

public import Diameter.Defs
public import Diameter.EvenContactSlope
public import Diameter.BoxChartDeriv

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact.Data

open Frozen Box.Chart

variable {n m : ℕ} [NeZero n] {x : ℝ} {θ η : Fin n → ℝ} {v w : ZMod n → ℂ}
  (hd : Data m (θ + x • η) (v + x • w)) (s : Fin n → Bool) (i : Fin n)

include hd

/-- The first contact equation along an affine path in the chart parameters. -/
theorem first_eq :
    let q := fun u : ℝ => solve s (θ + u • η) (v + u • w)
    let A := D (θ + x • η) i
    let B := h (θ + x • η) i
    let C := r s (v + x • w) (q x) i
    let P := p w (deriv q x)
    eps n * deriv q x i = σ s i * (GD A B C * D₁ θ η x i + Gh A B C * h₁ θ η x i +
      Gr A B C * (σ s i * eps n * P i)) := by
  let q := fun u : ℝ => solve s (θ + u • η) (v + u • w)
  let d := fun u : ℝ => D (θ + u • η) i
  let a := fun u : ℝ => h (θ + u • η) i
  let b := fun u : ℝ => r s (v + u • w) (q u) i
  have hc : Domain n (d x) (a x) (b x) := hd.domain s (fun j => (hd.bound s j).le) i
  have hq : ContDiffAt ℝ 2 q x := hd.smooth_line s
  have hb : ContDiffAt ℝ 2 b x := smooth_r s (line_smooth v w x) hq i
  have hb' : deriv b x = σ s i * eps n * p w (deriv q x) i := (r_derivatives s v w hq i).1
  have he := hc.first ((D_smooth θ η i).differentiable (by norm_num) x)
    ((h_smooth θ η i).differentiable (by norm_num) x) (hb.differentiableAt (by norm_num))
  rw [hb'] at he
  exact (hd.slot_derivatives s i).1.trans (congrArg (σ s i * ·) he)

/-- The second contact equation, including all six entries of the scalar Hessian. -/
theorem second_eq :
    let q := fun u : ℝ => solve s (θ + u • η) (v + u • w)
    let A := D (θ + x • η) i
    let B := h (θ + x • η) i
    let C := r s (v + x • w) (q x) i
    let P := p w (deriv q x)
    let Y := Tail.J n (deriv (deriv q) x)
    let R := σ s i * eps n * P i
    eps n * deriv (deriv q) x i = σ s i * (GD A B C * D₂ θ η x i +
      Gr A B C * (σ s i * eps n * Y i) +
      GDD A B C * D₁ θ η x i ^ 2 +
      2 * GDh A B C * D₁ θ η x i * h₁ θ η x i +
      2 * GDr A B C * D₁ θ η x i * R +
      Ghh A B C * h₁ θ η x i ^ 2 +
      2 * Ghr A B C * h₁ θ η x i * R +
      Grr A B C * R ^ 2) := by
  let q := fun u : ℝ => solve s (θ + u • η) (v + u • w)
  let d := fun u : ℝ => D (θ + u • η) i
  let a := fun u : ℝ => h (θ + u • η) i
  let b := fun u : ℝ => r s (v + u • w) (q u) i
  have hc : Domain n (d x) (a x) (b x) := hd.domain s (fun j => (hd.bound s j).le) i
  have hq : ContDiffAt ℝ 2 q x := hd.smooth_line s
  have hb : ContDiffAt ℝ 2 b x := smooth_r s (line_smooth v w x) hq i
  have hb' : deriv b x = σ s i * eps n * p w (deriv q x) i := (r_derivatives s v w hq i).1
  have hb'' : deriv (deriv b) x = σ s i * eps n * Tail.J n (deriv (deriv q) x) i :=
    (r_derivatives s v w hq i).2
  have ha'' : deriv (deriv a) x = 0 := h₂_zero θ η x i
  have he := hc.second (D_smooth θ η i).contDiffAt (h_smooth θ η i).contDiffAt hb
  rw [ha'', mul_zero, add_zero, hb'', hb'] at he
  exact (hd.slot_derivatives s i).2.trans (congrArg (σ s i * ·) he)

end Erdos1045.EvenContact.Data
