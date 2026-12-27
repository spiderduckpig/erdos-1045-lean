module

public import Diameter.Defs
public import Diameter.TailMean
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterGraphWords

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Tail

/-- A bound on the normalized Euclidean norm of a real-valued list. -/
structure RMS {n : ℕ} (f : Fin n → ℝ) (U : ℝ) : Prop where
  pos : 0 ≤ U
  sq : mean (fun i => f i ^ 2) ≤ U ^ 2

namespace RMS

variable {n : ℕ} {f g : Fin n → ℝ} {a b : ℝ}

theorem cauchy (hf : RMS f a) (hg : RMS g b) :
    mean (fun i => f i * g i) ≤ a * b := by
  have h₁ : mean (fun i => f i * g i) ^ 2 ≤
      mean (fun i => f i ^ 2) * mean (fun i => g i ^ 2) := by
    unfold mean
    rw [mul_pow, mul_mul_mul_comm (n : ℝ)⁻¹, ← pow_two]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg hf.pos hg.pos)
  rw [mul_pow]
  exact h₁.trans (mul_le_mul hf.sq hg.sq (by unfold mean; positivity) (sq_nonneg _))

theorem abs_list (hf : RMS f a) : RMS (fun i => |f i|) a :=
  ⟨hf.pos, by simpa only [sq_abs] using hf.sq⟩

theorem prod (hf : RMS f a) (hg : RMS g b) :
    mean (fun i => |f i * g i|) ≤ a * b := by
  simp only [abs_mul]
  exact hf.abs_list.cauchy hg.abs_list

theorem add (hf : RMS f a) (hg : RMS g b) :
    RMS (fun i => f i + g i) (a + b) := by
  refine ⟨add_nonneg hf.pos hg.pos, ?_⟩
  simp_rw [add_sq, mul_assoc, mean_add, mean_mul]
  linarith only [hf.cauchy hg, hf.sq, hg.sq]

theorem smul (hf : RMS f a) (hb : 0 ≤ b) : RMS (fun i => b * f i) (b * a) := by
  refine ⟨mul_nonneg hb hf.pos, ?_⟩
  simp only [mul_pow, mean_mul]
  exact mul_le_mul_of_nonneg_left hf.sq (sq_nonneg _)

theorem mul (hf : RMS f a) (hb : 0 ≤ b) (hg : ∀ i, |g i| ≤ b) :
    RMS (fun i => g i * f i) (b * a) := by
  refine ⟨mul_nonneg hb hf.pos, ?_⟩
  apply le_trans _ (hf.smul hb).sq
  apply mean_le
  intro i
  rw [mul_pow, mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
  rw [sq_abs] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem square (hf : RMS f a) (hb : 0 ≤ b) (hg : ∀ i, |f i| ≤ b) :
    RMS (fun i => f i ^ 2) (b * a) := by
  simpa only [pow_two] using hf.mul hb hg

theorem mono (hf : RMS f a) (h : a ≤ b) : RMS f b :=
  ⟨hf.pos.trans h, hf.sq.trans (pow_le_pow_left₀ hf.pos h 2)⟩

theorem major (hg : RMS g a) (hf : ∀ i, |f i| ≤ g i) : RMS f a := by
  refine ⟨hg.pos, le_trans (mean_le fun i => ?_) hg.sq⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  rwa [sq_abs] at h

theorem lower (hf : RMS f a) (hb : 0 ≤ b) (h : b ^ 2 ≤ mean (fun i => f i ^ 2)) :
    b ≤ a := (sq_le_sq₀ hb hf.pos).mp (h.trans hf.sq)

end RMS

end Erdos1045.Frozen
