module

public import Diameter.Defs
public import Diameter.FrozenRMS
public import Diameter.TailOmega

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Tail (mean mean_mul mean_sub mean_add mean_const omegaField)
open Frozen (RMS)

variable {n : ℕ} [NeZero n] {H t : Fin n → ℝ} {d a : ℝ}

theorem centered_mean_sq (H : Fin n → ℝ) :
    mean (fun i => (H i - mean H)^2) = mean (fun i => H i ^ 2) - (mean H)^2 := by
  have he (i : Fin n) : (H i - mean H)^2 = H i ^ 2 - (2 * mean H) * H i + (mean H)^2 := by
    ring
  simp_rw [he, mean_add, mean_sub, mean_mul, mean_const]
  ring

theorem potential_sd (hd : 0 ≤ d)
    (h : mean (fun i => H i ^ 2) - (mean H)^2 ≤ d^2) (ht : RMS (omegaField t) a) :
    mean (fun i => H i * omegaField t i) ≤ d*a := by
  have hr : RMS (fun i => H i - mean H) d := ⟨hd, (centered_mean_sq H).trans_le h⟩
  have hc := hr.cauchy ht
  simpa only [sub_mul, mean_sub, mean_mul, Tail.omega_zero, mul_zero, sub_zero] using hc

private theorem forward_mean (f : Fin n → ℝ) : mean (fun i => f (i+1)) = mean f := by
  unfold mean
  rw [show (∑ i, f (i+1)) = ∑ i, f i from Equiv.sum_comp (Equiv.addRight 1) f]

theorem potential_parts (H t : Fin n → ℝ) :
    mean (fun i => H i * omegaField t i) =
      (n:ℝ)/2 * mean (fun i => (H i - H (i+1)) * t (i+1)) := by
  have he (i : Fin n) : H i * omegaField t i =
      (n:ℝ)/2 * (H i * t (i+1) - H i * t i) := by
    rw [omegaField, mul_left_comm (H i), mul_sub (H i)]
  simp_rw [he, mean_mul, mean_sub, sub_mul, mean_sub]
  rw [forward_mean (fun i => H i * t i)]

theorem potential_diff (hd : 0 ≤ d)
    (h : mean (fun i => (H (i+1)-H i)^2) ≤ d^2) (ht : RMS t a) :
    mean (fun i => H i * omegaField t i) ≤ (n:ℝ)/2*d*a := by
  have hr : RMS (fun i => H i - H (i+1)) d := by
    refine ⟨hd, ?_⟩
    simp_rw [show ∀ i : Fin n, (H i - H (i+1))^2 = (H (i+1) - H i)^2 from
      fun _ => sub_sq_comm _ _]
    exact h
  have hu : RMS (fun i => t (i+1)) a :=
    ⟨ht.pos, (forward_mean (fun i => t i ^ 2)).trans_le ht.sq⟩
  rw [potential_parts, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr.cauchy hu) (by positivity)

end Erdos1045.Filters
