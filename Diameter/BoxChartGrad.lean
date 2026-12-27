module

public import Diameter.Defs
public import Diameter.BoxChartBounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart

open Real

variable {D h r : ℝ → ℝ} {t n : ℝ}

theorem F_deriv {f : ℝ → ℝ} {v : ℝ} (hp : 0 < 4 - f t ^ 2)
    (hf : HasDerivAt f v t) : HasDerivAt (fun u => F (f u)) (F₁ (f t) * v) t := by
  have hx := ((hasDerivAt_const t (4 : ℝ)).sub (hf.pow 2)).sqrt hp.ne'
  convert! hx using 1
  unfold F₁ F
  norm_num
  ring

theorem F₁_deriv {f : ℝ → ℝ} {v : ℝ} (hp : 0 < 4 - f t ^ 2)
    (hf : HasDerivAt f v t) : HasDerivAt (fun u => F₁ (f u)) (F₂ (f t) * v) t := by
  have he : F (f t) ^ 2 = 4 - f t ^ 2 := sq_sqrt hp.le
  have hw : 0 < F (f t) := sqrt_pos.mpr hp
  have hx := hf.neg.div (F_deriv hp hf) hw.ne'
  convert! hx using 1
  dsimp only [F₁, F₂, Pi.neg_apply]
  field_simp
  linarith only [congrArg (· * v) he]

theorem deriv_first {d e v : ℝ} (hp : 0 < 4 - E (D t) (h t) (r t) ^ 2)
    (hD : HasDerivAt D d t) (hh : HasDerivAt h e t) (hr : HasDerivAt r v t) :
    HasDerivAt (fun u => G (D u) (h u) (r u))
      (GD (D t) (h t) (r t) * d + Gh (D t) (h t) (r t) * e +
       Gr (D t) (h t) (r t) * v) t := by
  have hu := (hD.mul hh.sin).add hr
  have hc := (F_deriv (f := fun u => E (D u) (h u) (r u)) hp hu).sub (hD.mul hh.cos)
  convert! hc using 1
  dsimp only [GD, Gh, Gr, E, Pi.mul_apply, Pi.add_apply]
  ring

theorem Domain.first (hd : Domain n (D t) (h t) (r t))
    (hD : DifferentiableAt ℝ D t) (hh : DifferentiableAt ℝ h t) (hr : DifferentiableAt ℝ r t) :
    deriv (fun u => G (D u) (h u) (r u)) t =
      GD (D t) (h t) (r t) * deriv D t + Gh (D t) (h t) (r t) * deriv h t +
      Gr (D t) (h t) (r t) * deriv r t :=
  (deriv_first hd.radicand hD.hasDerivAt hh.hasDerivAt hr.hasDerivAt).deriv

theorem Domain.gradient {d e v : ℝ} (hd : Domain n (D t) (h t) (r t))
    (hD : HasDerivAt D d t) (hh : HasDerivAt h e t) (hr : HasDerivAt r v t) :
    HasDerivAt (fun u => GD (D u) (h u) (r u))
      (GDD (D t) (h t) (r t) * d + GDh (D t) (h t) (r t) * e + GDr (D t) (h t) (r t) * v) t ∧
    HasDerivAt (fun u => Gh (D u) (h u) (r u))
      (GDh (D t) (h t) (r t) * d + Ghh (D t) (h t) (r t) * e + Ghr (D t) (h t) (r t) * v) t ∧
    HasDerivAt (fun u => Gr (D u) (h u) (r u))
      (GDr (D t) (h t) (r t) * d + Ghr (D t) (h t) (r t) * e + Grr (D t) (h t) (r t) * v) t := by
  have he := (hD.mul hh.sin).add hr
  have hf := F₁_deriv (f := fun u => E (D u) (h u) (r u)) hd.radicand he
  refine ⟨?_, ?_, ?_⟩
  · convert! (hf.mul hh.sin).sub hh.cos using 1
    dsimp only [GDD, GDh, GDr, E, Pi.mul_apply, Pi.add_apply]
    ring
  · convert! (hf.mul (hD.mul hh.cos)).add (hD.mul hh.sin) using 1
    dsimp only [GDh, Ghh, Ghr, E, Pi.mul_apply, Pi.add_apply]
    ring
  · convert! hf using 1
    dsimp only [GDr, Ghr, Grr, E, Pi.mul_apply, Pi.add_apply]
    ring

end Erdos1045.Box.Chart
