module

public import Diameter.SmallSecants
public import Diameter.SmallPoles

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set

def Φ (x : ℝ) := x - 1 - log x
def B (a z : ℝ) := log (sin a / sin z) + (z-a) * (cos a / sin a)
def C (a z : ℝ) := log (cos a / cos z) - (z-a) * (sin a / cos a)

theorem half_pi_mem {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : x ∈ Ioo 0 π :=
  ⟨hx.1,by linarith [hx.2,pi_pos]⟩

theorem cos_pos {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2⟩

theorem logSinLaw :
    Law (Ioo 0 π) (fun x => -log (sin x)) (fun x => -(cos x / sin x))
      (fun x => 1 / sin x^2) := by
  refine ⟨convex_Ioo _ _,fun x hx => ?_,fun x hx => ?_⟩
  · exact ((hasDerivAt_sin x).log (sin_pos_of_mem_Ioo hx).ne').neg
  · refine ((hasDerivAt_cos x).fun_div (hasDerivAt_sin x)
      (sin_pos_of_mem_Ioo hx).ne').neg.congr_deriv ?_
    rw [← neg_div]
    congr 1
    linear_combination sin_sq_add_cos_sq x

theorem logCosLaw :
    Law (Ioo 0 (π/2)) (fun x => -log (cos x)) (fun x => sin x / cos x)
      (fun x => 1 / cos x^2) := by
  refine ⟨convex_Ioo _ _,fun x hx => ?_,fun x hx => ?_⟩
  · exact ((hasDerivAt_cos x).log (cos_pos hx).ne').neg.congr_deriv (by ring)
  · refine ((hasDerivAt_sin x).fun_div (hasDerivAt_cos x) (cos_pos hx).ne').congr_deriv ?_
    congr 1
    linear_combination sin_sq_add_cos_sq x

theorem logLaw :
    Law (Ioo 0 π) (fun x => -log x) (fun x => -(1 / x)) (fun x => 1 / x^2) := by
  refine ⟨convex_Ioo _ _,fun x hx => ?_,fun x hx => ?_⟩
  · exact ((hasDerivAt_id' x).log hx.1.ne').neg
  · exact ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x)
      hx.1.ne').neg.congr_deriv (by ring)

theorem logBackLaw :
    Law (Ioo 0 π) (fun x => -log (π-x)) (fun x => 1 / (π-x))
      (fun x => 1 / (π-x)^2) := by
  refine ⟨convex_Ioo _ _,fun x hx => ?_,fun x hx => ?_⟩
  · exact (((hasDerivAt_id' x).const_sub π).log
      (sub_pos.mpr hx.2).ne').neg.congr_deriv (by ring)
  · exact ((hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).const_sub π)
      (sub_pos.mpr hx.2).ne').congr_deriv (by ring)

theorem rem_sub (f d g e : ℝ → ℝ) (a z : ℝ) :
    rem (fun x => f x - g x) (fun x => d x - e x) a z =
    rem f d a z - rem g e a z := by
  unfold rem
  ring

theorem rem_sin {a z : ℝ} (ha : a ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    rem (fun x => -log (sin x)) (fun x => -(cos x / sin x)) a z = B a z := by
  rw [rem,B,log_div (sin_pos_of_mem_Ioo ha).ne' (sin_pos_of_mem_Ioo hz).ne']
  ring

theorem rem_cos {a z : ℝ} (ha : a ∈ Ioo 0 (π/2)) (hz : z ∈ Ioo 0 (π/2)) :
    rem (fun x => -log (cos x)) (fun x => sin x / cos x) a z = C a z := by
  rw [rem,C,log_div (cos_pos ha).ne' (cos_pos hz).ne']
  ring

theorem rem_log {a z : ℝ} (ha : a ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    rem (fun x => -log x) (fun x => -(1 / x)) a z = Φ (z/a) := by
  rw [rem,Φ,log_div hz.1.ne' ha.1.ne']
  field_simp [ha.1.ne']
  ring

theorem rem_back {a z : ℝ} (ha : a ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    rem (fun x => -log (π-x)) (fun x => 1 / (π-x)) a z =
    Φ ((π-z)/(π-a)) := by
  rw [rem,Φ,log_div (sub_pos.mpr hz.2).ne' (sub_pos.mpr ha.2).ne']
  field_simp [(sub_pos.mpr ha.2).ne']
  ring

end Erdos1045.Sine
