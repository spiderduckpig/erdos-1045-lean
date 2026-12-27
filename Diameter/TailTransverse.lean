module

public import Diameter.Defs
public import Diameter.TailCross
public import Diameter.FrozenRMS
import Diameter.BuildAfterRegularSample

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v : ZMod n → ℂ} {P W : ℝ}

theorem first_band_sum {α : Type*} [AddCommMonoid α] (hn : 3 ≤ n)
    (f : ZMod n → α) (hf : ∀ k, k ≠ 1 → k ≠ -1 → f k = 0) :
    ∑ k, f k = f 1 + f (-1) := by
  have h₁ : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < n by omega)
  have hne : (1 : ZMod n) ≠ -1 := by
    let _ : NeZero (1 : ZMod n) := ⟨one_ne_zero_of_lt (by omega)⟩
    intro h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_neg_of_ne_zero, h₁] at h'
    omega
  rw [← sum_pair hne]
  symm
  refine sum_subset (subset_univ _) fun k _ hk => hf k ?_ ?_
  · exact fun e => hk (by simp [e])
  · exact fun e => hk (by simp [e])

theorem anti_zero {p : ZMod n → ℝ} (m : ℕ) (ha : ∀ i, p (i + m) = -p i) :
    hat (realList p) 0 = 0 := by
  have h := hat_translate (realList p) m 0
  have he : (fun i => realList p (i + m)) = realList (fun i => -p i) := by
    funext i
    rw [realList, ha, realList]
  rw [he, field_neg, mul_zero, w_zero, one_mul] at h
  exact neg_eq_self.mp h

theorem Split.band (hs : Split C X v m) (hm : n = 2 * m) (k : ZMod n)
    (h₁ : k ≠ 1) (h₂ : k ≠ -1) : hat (realList (edgeReal X)) k = 0 := by
  by_cases h : k = 0
  · rw [h]
    exact anti_zero m (edgeReal_shift hm hs.forced)
  by_cases hi : 2 ≤ k.val ∧ k.val + 2 ≤ n
  · exact hs.interior k hi.1 hi.2
  exact (eq_one_or_neg_one h hi).elim (fun e => (h₁ e).elim) (fun e => (h₂ e).elim)

theorem Split.first_square (hs : Split C X v m) (hm : n = 2 * m) (hn : 3 ≤ n) :
    mean (fun i => transverse X i ^ 2) = 2 * ‖first (radial C)‖ ^ 2 := by
  rw [mean_sq, grid_transverse, first_band_sum hn _ (fun k h₁ h₂ => by
    rw [hs.band hm k h₁ h₂, norm_zero, zero_pow (by decide : 2 ≠ 0)]),
    realList_neg, Complex.norm_conj, ← two_mul, ← hs.power_one (by omega)]
  rfl

theorem Split.first_sup (hs : Split C X v m) (hm : n = 2 * m) (hn : 3 ≤ n)
    (hP : 0 ≤ P) (hp : P ^ 2 = 2 * ‖first (radial C)‖ ^ 2) (i : ZMod n) :
    |edgeReal X i| ≤ √2 * P := by
  have h := inversion (realList (edgeReal X)) i
  rw [first_band_sum hn _ (fun k h₁ h₂ => by rw [hs.band hm k h₁ h₂, zero_mul])] at h
  have he : |edgeReal X i| = ‖realList (edgeReal X) i‖ := by
    rw [realList, Complex.norm_real, Real.norm_eq_abs]
  rw [he, ← h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_w, norm_w, mul_one, mul_one, realList_neg, Complex.norm_conj]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hp,
    ← hs.power_one (by omega), power]
  exact le_of_eq (by ring)

theorem Split.free_rms (hs : Split C X v m) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hW : 0 ≤ W) (hw : W ^ 2 = V (edgeReal v)) :
    Frozen.RMS (transverse v) (0.0815 * (n * W)) := by
  obtain ⟨h₀,h₁⟩ := free_modes (by omega : 1 < n) (hat_period_one hm hs.free) hs.pure
  refine ⟨by positivity, ?_⟩
  rw [mean_sq, grid_transverse, real_parseval]
  refine (free_mean hn ⟨m, by omega⟩ h₀ h₁).trans ?_
  rw [← hw]
  have hh : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : 0.85 ≤ 0.0815 ^ 2 * (n : ℝ) := by linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n : ℝ) * W ^ 2)]

theorem Split.transverse_rms (hs : Split C X v m) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hP : 0 ≤ P) (hp : P ^ 2 = 2 * ‖first (radial C)‖ ^ 2)
    (hW : 0 ≤ W) (hw : W ^ 2 = V (edgeReal v)) :
    Frozen.RMS (transverse C) (P + 0.0815 * (n * W)) := by
  have h : Frozen.RMS (transverse X) P :=
    ⟨hP, ((hs.first_square hm (by omega)).trans hp.symm).le⟩
  rw [show transverse C = fun i => transverse X i + transverse v i by
    funext i; exact hs.p _]
  exact h.add (hs.free_rms hm hn hW hw)

theorem Split.transverse_sup (hs : Split C X v m) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hP : 0 ≤ P) (hp : P ^ 2 = 2 * ‖first (radial C)‖ ^ 2)
    (hW : 0 ≤ W) (hw : W ^ 2 = V (edgeReal v)) (i : Fin n) :
    |transverse C i| ≤ 1.415 * P + 0.653 * (n * W) := by
  rw [transverse, hs.p]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hs.first_sup hm (by omega) hP hp _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hP)
  · rw [← mul_assoc]
    exact free_edge_sup hn hm hs.free hs.pure hW hw.ge _

end Erdos1045.Tail
