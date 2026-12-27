module

public import Diameter.Defs
public import Diameter.FrozenAngle
public import Diameter.TailParity
public import Diameter.TailControls
import Diameter.BuildAfterAlgebraMatching

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {v u : ZMod n → ℂ}

theorem Free.add_smul (hv : Free v m) (hu : Free u m) (t : ℝ) : Free (v + t • u) m :=
  hv.add (hu.smul t)

theorem Free.sub (hv : Free v m) (hu : Free u m) : Free (v - u) m := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hv.add_smul hu (-1)

omit [NeZero n] in
theorem mean_add_smul (θ η : Fin n → ℝ) (t : ℝ) :
    mean (θ + t • η) = mean θ + t * mean η := by
  change mean (fun i => θ i + t * η i) = _
  rw [mean_add, mean_mul]

end Erdos1045.Tail

namespace Erdos1045.Frozen

open Tail (mean grid realList edgeReal Free)

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem periodic_add_smul {θ η : Fin (2 * m) → ℝ}
    (hθ : ∀ i, θ (i + Word.half m) = θ i)
    (hη : ∀ i, η (i + Word.half m) = η i) (t : ℝ) :
    ∀ i, (θ + t • η) (i + Word.half m) = (θ + t • η) i := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, hθ, hη]

private theorem norm_sq_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : ℂ) :
    ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))
  rw [show a = 1 - b by linarith only [hab]] at h ⊢
  linarith only [h]

private theorem energy_scale (c : ℝ) (z : ZMod n → ℂ) :
    energy (fun i => (c : ℂ) * z i) = c ^ 2 * energy z := by
  unfold energy
  simp only [chord, ← mul_sub, mul_div_assoc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_div_assoc, mul_sum]
  simp only [mul_sum]

private theorem energy_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (z y : ZMod n → ℂ) :
    energy (fun i => (a : ℂ) * z i + (b : ℂ) * y i) ≤ a * energy z + b * energy y := by
  unfold energy
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by norm_num)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Tail.chord_add]
  simpa only [chord, ← mul_sub, mul_div_assoc] using
    norm_sq_mix ha hb hab (chord z k i) (chord y k i)

private theorem V_scale (c : ℝ) (z : ZMod n → ℝ) :
    V (fun i => c * z i) = c ^ 2 * V z := by
  unfold V
  simp only [Complex.ofReal_mul, hat_const_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  ring

private theorem V_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (z y : ZMod n → ℝ) :
    V (fun i => a * z i + b * y i) ≤ a * V z + b * V y := by
  unfold V
  simp only [Complex.ofReal_add, Complex.ofReal_mul, hat_add, hat_const_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (norm_sq_mix ha hb hab _ _) (g_nonneg n k.val)).trans_eq ?_
  ring

private theorem edge_scale (c : ℝ) (z : ZMod n → ℂ) :
    edgeReal (c • z) = fun i => c * edgeReal z i := by
  funext i
  simp only [edgeReal, chord, Pi.smul_apply, Complex.real_smul, ← mul_sub,
    mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem edge_mix (a b : ℝ) (z y : ZMod n → ℂ) :
    edgeReal (a • z + b • y) = fun i => a * edgeReal z i + b * edgeReal y i := by
  funext i
  change edgeReal (fun j => (a • z) j + (b • y) j) i = _
  rw [edgeReal, Tail.chord_add, Complex.add_re, mul_add]
  change edgeReal (a • z) i + edgeReal (b • y) i = _
  rw [edge_scale, edge_scale]

theorem aS_smul_sq (c : ℝ) (θ : Fin n → ℝ) :
    aS (c • θ) ^ 2 = c ^ 2 * aS θ ^ 2 := by
  rw [aS_sq, aS_sq, ← energy_scale]
  congr 1
  funext i
  simp only [realList, grid, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

theorem aS_mix_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (θ η : Fin n → ℝ) :
    aS (a • θ + b • η) ^ 2 ≤ a * aS θ ^ 2 + b * aS η ^ 2 := by
  rw [aS_sq, aS_sq, aS_sq]
  refine le_trans (le_of_eq ?_) (energy_mix ha hb hab (realList (grid θ)) (realList (grid η)))
  congr 1
  funext i
  simp only [realList, grid, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]

theorem V_edgeReal_smul (c : ℝ) (z : ZMod n → ℂ) :
    V (edgeReal (c • z)) = c ^ 2 * V (edgeReal z) := by
  rw [edge_scale, V_scale]

theorem V_edgeReal_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (z y : ZMod n → ℂ) :
    V (edgeReal (a • z + b • y)) ≤ a * V (edgeReal z) + b * V (edgeReal y) := by
  rw [edge_mix]
  exact V_mix ha hb hab _ _

theorem constant_of_energy_nonpos (z : ZMod n → ℂ) (h : energy z ≤ 0) (k : ZMod n) :
    z k = z 0 := by
  have h₁ : ‖chord z k 0‖ ^ 2 ≤ ∑ i, ‖chord z k i‖ ^ 2 :=
    single_le_sum (f := fun i => ‖chord z k i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ _)
  have h₂ : (∑ i, ‖chord z k i‖ ^ 2) ≤ ∑ a, ∑ i, ‖chord z a i‖ ^ 2 :=
    single_le_sum (f := fun a => ∑ i, ‖chord z a i‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ _)
  unfold energy at h
  have hc : chord z k 0 = 0 := norm_eq_zero.mp (by nlinarith only [h₁, h₂, h])
  have he := Tail.chord_mul z k 0
  rw [hc, zero_mul, zero_add] at he
  exact sub_eq_zero.mp he.symm

theorem eq_zero_of_aS_zero {θ : Fin n → ℝ} (hz : mean θ = 0) (ha : aS θ = 0) : θ = 0 := by
  have hc : ∀ i, θ i = (realList (grid θ) 0).re := by
    intro i
    have he := constant_of_energy_nonpos (realList (grid θ))
      (by rw [← aS_sq, ha]; norm_num) (ZMod.finEquiv n i)
    simpa only [realList, Tail.grid_apply, Complex.ofReal_re] using congrArg Complex.re he
  have ht : θ = fun _ => (realList (grid θ) 0).re := funext hc
  rw [ht, Tail.mean_const] at hz
  exact funext fun i => (hc i).trans hz

end Erdos1045.Frozen
