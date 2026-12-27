module

public import Diameter.Base
public import Diameter.Secant
public import Diameter.SmallClosure
public import Diameter.Matrix
import Diameter.BuildAfterStationarySine

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset SecantMatrix

variable {n : ℕ} {z p : Fin n → ℂ}

/-- Normalization to diameter one, allowing any relabelling. -/
def Represents (z p : Fin n → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, ‖p i - p j‖ = ‖z (σ i) - z (σ j)‖ / 2

def F (p : Fin n → ℂ) := ∑ i, ∑ j ∈ Iio i, log ‖p i - p j‖

theorem Represents.product (h : Represents z p) :
    Δ z = 2^(n*(n-1)) * Δ p := by
  obtain ⟨σ,hσ⟩ := h
  have he : Δ (z ∘ σ) = Δ (fun i => (2:ℂ) * p i) := by
    apply Δ_congr
    intro i j
    rw [← mul_sub,norm_mul,hσ]
    simp only [Function.comp_apply]
    norm_num
    ring
  simpa [Δ_comp_perm,Δ_mul] using he

theorem Represents.injective (h : Represents z p) (hi : Function.Injective z) :
    Function.Injective p := by
  obtain ⟨σ,hσ⟩ := h
  intro i j hij
  have h₁ := hσ i j
  rw [hij,sub_self,norm_zero,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),zero_mul] at h₁
  exact σ.injective (hi (sub_eq_zero.mp (norm_eq_zero.mp h₁.symm)))

theorem Represents.log_prod (h : Represents z p) (hi : Function.Injective z) :
    log (Δ z) = 2 * F p + (n:ℝ) * (n-1:ℝ) * log 2 := by
  have hp := h.injective hi
  rw [h.product,log_mul (by positivity) (Δ_pos_iff.mpr hp).ne',log_pow,Secant.log_Δ hp,F]
  simp only [mul_sum]
  by_cases hn : n = 0
  · subst n
    norm_num
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  ring

def level (n : ℕ) (μ : ℝ) :=
  (μ + n * log (n:ℝ) - (n:ℝ) * (n-1:ℝ) * log 2)/2

theorem Represents.log_eq (h : Represents z p) (hi : Function.Injective z) :
    F p = level n (log (Δ z / (n:ℝ)^n)) := by
  have hn : 0 < (n:ℝ)^n := by cases n <;> simp; positivity
  rw [level,log_div (Δ_pos_iff.mpr hi).ne' hn.ne',h.log_prod hi,log_pow]
  ring

theorem Represents.min_score (h : Represents z p) (hi : Function.Injective z)
    {μ : ℝ} (hm : μ < log (Δ z / (n:ℝ)^n)) : level n μ < F p := by
  rw [h.log_eq hi]
  unfold level
  linarith

theorem Represents.compare {w r : Fin n → ℂ} (h : Represents z p) (hw : Represents w r)
    (hz : Optimal z) (hwf : Feasible w) (hwi : Function.Injective w) : F r ≤ F p := by
  have hh := log_le_log (Δ_pos_iff.mpr hwi) (hz.maximal hwf)
  rw [h.log_prod hz.injective,hw.log_prod hwi] at hh
  linarith

theorem Represents.exact {w r : Fin n → ℂ} (h : Represents z p) (hw : Represents w r)
    (hz : Optimal z) (hwf : Feasible w) (hwi : Function.Injective w) (hb : F p ≤ F r) :
    Optimal w := by
  have he := le_antisymm (h.compare hw hz hwf hwi) hb
  refine ⟨hwf,Eq.trans ?_ hz.2⟩
  apply Real.log_injOn_pos (Δ_pos_iff.mpr hwi) hz.Δ_pos
  rw [h.log_prod hz.injective,hw.log_prod hwi,he]

namespace Chart

variable [NeZero n] (d : Chart z)

def slotsFn (i : Fin n) : ℂ := d.site i.val

theorem represents : Represents z d.slotsFn := by
  refine ⟨d.σ,fun i j => ?_⟩
  rw [slotsFn,slotsFn,d.dist_eq]
  simp

theorem represents_ccw : Represents z d.point := ⟨d.ccw,d.point_dist⟩

end Chart

section Weighted

variable {α : Type*} {s : Finset α} {i j : α → Fin n} {w : α → ℝ}

def Covers (s : Finset α) (i j : α → Fin n) (w : α → ℝ) (p : Fin n → ℂ) : Prop :=
  (∀ k ∈ s, j k < i k) ∧ ∀ a b, b < a → ‖p a - p b‖ ≠ 1 →
  ∑ k ∈ s, (if i k = a ∧ j k = b then w k else 0) = 1

theorem Covers.sum_eq (h : Covers s i j w p) :
    F p = ∑ k ∈ s, w k * log ‖p (i k) - p (j k)‖ := by
  classical
  have he (a b : Fin n) (hb : b ∈ Iio a) : log ‖p a - p b‖ =
      ∑ k ∈ s, if i k = a ∧ j k = b then w k * log ‖p a - p b‖ else 0 := by
    by_cases h₁ : ‖p a - p b‖ = 1
    · simp [h₁]
    have h₂ := h.2 a b (mem_Iio.mp hb) h₁
    conv_lhs => rw [← one_mul (log _),← h₂,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split <;> simp
  unfold F
  rw [sum_congr rfl (fun a _ => sum_congr rfl (fun b hb => he a b hb))]
  simp_rw [sum_comm (s := Iio _) (t := s)]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp [ite_and, h.1 k hk]

theorem Covers.upper (h : Covers s i j w p) (hw : ∀ k ∈ s, 0 ≤ w k)
    {f : α → ℝ} (hf : ∀ k ∈ s, log ‖p (i k) - p (j k)‖ ≤ f k) :
    F p ≤ ∑ k ∈ s, w k * f k := by
  rw [h.sum_eq]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hf k hk) (hw k hk)

end Weighted

end Erdos1045.Sine
