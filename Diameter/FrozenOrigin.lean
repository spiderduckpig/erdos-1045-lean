module

public import Diameter.Defs
public import Diameter.FrozenAngle
public import Diameter.FrozenActualSlots
public import Diameter.ConeLarge
public import Diameter.TailSplit
public import Diameter.FourierAngle
public import Diameter.TailOmega

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset
open Word (matchDirection)
open Cone (optimal_budget optimal_localized)
open Tail (grid mean omegaField realList)

variable {n m : ℕ} [NeZero n] [NeZero m] {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}

structure AngleData (θ : Fin (2 * m) → ℝ) (τ : ℝ) : Prop where
  order : 64 ≤ m
  period : ∀ i, θ (i + Word.half m) = θ i
  mean : ∑ i, sin (θ i) = 0
  pos : 0 ≤ τ
  cap : τ ≤ 0.078
  peak : ∀ i, |θ i| ≤ τ
  scaled : ((2 * m : ℕ) : ℝ) * τ ≤ 4.32 * kappa ((2 * m : ℕ) : ℝ) * aS θ

theorem small_peak (hc : Word.Contacts s z) (i : Fin (2 * m)) :
    2 * ((2 * m : ℕ) : ℝ) * (1 - cos |matchDirection z i|) ≤ Cone.deficit z := by
  let f := fun j => 1 - cos (matchDirection z j)
  have h₁ := (edges z).pair_le f (fun j => sub_nonneg.mpr (cos_le_one _)) i
  change f i + f (i + Word.half m) ≤ _ at h₁
  unfold f at h₁
  rw [Word.matchDirection_half] at h₁
  rw [hc.deficit_eq, cos_abs]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (2 * m))]

theorem angle_data (hn : 128 ≤ 2 * m) (ho : BoundaryOrder z) (hz : Optimal z)
    (hg : Word.Gauge z) (hc : Word.Contacts s z) :
    ∃ τ, AngleData (matchDirection z) τ ∧ SmallAngle (2 * m) (Perimeter.V z 1 1) τ := by
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun i => |matchDirection z i|) univ_nonempty
  have hs := small_angle (optimal_budget hn ho hz hg) (optimal_localized hn ho hz hg)
    (abs_nonneg _) (Word.abs_matchDirection z i) (small_peak hc i)
  have hp (j : Fin (2 * m)) : |matchDirection z j| ≤ |matchDirection z i| := hi j (mem_univ j)
  have hm : 64 ≤ m := by omega
  refine ⟨_, ⟨hm, Word.matchDirection_half z, hc.sin_sum hg, hs.pos, hs.cap, hp, ?_⟩, hs⟩
  exact scaled_angle hm (Word.matchDirection_half z) (hc.sin_sum hg)
    (fun j => (hp j).trans hs.cap) i

namespace AngleData

variable {θ : Fin (2 * m) → ℝ} {τ : ℝ}

theorem upper (ha : AngleData θ τ) (i : Fin (2 * m)) : |θ i| ≤ 0.078 :=
  (ha.peak i).trans ha.cap

theorem deficit (ha : AngleData θ τ) : aD θ ≤ 0.509 * aS θ ^ 2 :=
  angle_deficit ha.order ha.period ha.mean ha.upper

theorem midpoint_le (ha : AngleData θ τ) (i : Fin (2 * m)) :
    |midpoint (θ i) (θ (i + 1))| ≤ τ := by
  unfold midpoint
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [abs_add_le (θ i) (θ (i + 1)), ha.peak i, ha.peak (i + 1)]

theorem angle_rms (ha : AngleData θ τ) :
    ((2 * m : ℕ) : ℝ) ^ 2 * Tail.mean (fun i => θ i ^ 2) ≤ 1.018 * aS θ ^ 2 := by
  rw [aD_mean]
  linarith only [ha.deficit]

theorem mid_sq (ha : AngleData θ τ) :
    Tail.mean (fun i => midpoint (θ i) (θ (i + 1)) ^ 2) ≤
      2 * 0.509 * (aS θ / ((2 * m : ℕ) : ℝ)) ^ 2 := by
  have he : Tail.mean (fun i => θ (i + 1) ^ 2) = Tail.mean (fun i => θ i ^ 2) := by
    unfold Tail.mean
    exact congrArg (fun x => ((2 * m : ℕ) : ℝ)⁻¹ * x)
      (Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * m))) (fun i => θ i ^ 2))
  have h₁ := Tail.mean_le (fun i => show midpoint (θ i) (θ (i + 1)) ^ 2 ≤
      0.5 * (θ i ^ 2 + θ (i + 1) ^ 2) from by
        unfold midpoint
        linarith only [sq_nonneg (θ i - θ (i + 1))])
  rw [Tail.mean_mul, Tail.mean_add, he] at h₁
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn 2)]
  linarith only [ha.angle_rms, mul_le_mul_of_nonneg_left h₁ (sq_nonneg ((2 * m : ℕ) : ℝ))]

theorem omega_rms (ha : AngleData θ τ) : RMS (omegaField θ) (0.25 * aS θ) := by
  have hn : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    have := ha.order
    exact_mod_cast (show 128 ≤ 2*m by omega)
  have h₁ := Tail.omega_mean θ (aS_sq θ).ge
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) hn
  exact ⟨mul_nonneg (by norm_num) (aS₀ _),
    by linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (aS θ))]⟩

end AngleData

end Erdos1045.Frozen
