module

public import Diameter.Defs
public import Diameter.TailRecover

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {v : ZMod n → ℂ} {q : Fin n → ℝ} {Q W : ℝ}

theorem rms_of_sup (hQ : 0 ≤ Q) (hq : ∀ i, |q i| ≤ Q) : Frozen.RMS q Q := by
  refine ⟨hQ, le_trans (mean_le (g := fun _ => Q ^ 2) ?_) (mean_const _).le⟩
  intro i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq i) 2

theorem Free.split (hv : Free v m) : Split v 0 v m := by
  refine ⟨(free_zero n m).1, hv.1, by simp, ?_, hv.2⟩
  intro k _ _
  exact realList_zero (by simp [edgeReal, chord]) k

theorem Free.mass (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n) :
    energy v ≤ 1.52 * V (edgeReal v) :=
  hv.split.free_mass hm (by omega) (by norm_num) (fun _ => b_pair_128 hn)

theorem Free.peak (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n)
    (hW : 0 ≤ W) (hw : V (edgeReal v) ≤ W ^ 2) (i : Pair n) :
    ‖ratios v i‖ ≤ 0.653 * W :=
  free_peak hn hm hv.1 hv.2 hW hw i.val.1 i.val.2

theorem Free.edge_peak (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n)
    (hW : 0 ≤ W) (hw : V (edgeReal v) ≤ W ^ 2) (i : Fin n) :
    |transverse v i| ≤ 0.653 * n * W :=
  free_edge_sup hn hm hv.1 hv.2 hW hw (ZMod.finEquiv n i)

theorem Free.edge_rms (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n)
    (hW : 0 ≤ W) (hw : V (edgeReal v) ≤ W ^ 2) :
    Frozen.RMS (transverse v) (0.923 * √(n : ℝ) * W) := by
  obtain ⟨h₀,h₁⟩ := free_modes (by omega : 1 < n) (hat_period_one hm hv.1) hv.2
  refine ⟨by positivity, ?_⟩
  rw [mean_sq, grid_transverse, real_parseval]
  refine (free_mean hn ⟨m, by omega⟩ h₀ h₁).trans ?_
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 0.85 * (n : ℝ))).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) (sq_nonneg W)

theorem Free.p_rms (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n)
    (hW : 0 ≤ W) (hw : V (edgeReal v) ≤ W ^ 2) (hq : Frozen.RMS q Q) :
    Frozen.RMS (J n q + transverse v) (Q + 0.923 * √(n : ℝ) * W) :=
  (J_rms (by omega) hq).add (hv.edge_rms hm hn hW hw)

theorem Free.p_sup (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n)
    (hW : 0 ≤ W) (hw : V (edgeReal v) ≤ W ^ 2) (hq : Frozen.RMS q Q) (i : Fin n) :
    |(J n q + transverse v) i| ≤ 1.415 * Q + 0.653 * n * W :=
  (abs_add_le _ _).trans (add_le_add (J_rms_sup' (by omega) hq i) (hv.edge_peak hm hn hW hw i))

theorem Free.p_box (hv : Free v m) (hm : n = 2*m) (hn : 128 ≤ n)
    (hw : √(V (edgeReal v)) ≤ 5 / n) (hq : ∀ i, |q i| ≤ 1.8) (i : Fin n) :
    |(J n q + transverse v) i| ≤ 5.82 := by
  have h := hv.p_sup hm hn (Real.sqrt_nonneg _) (Real.sq_sqrt (V_nonneg _)).ge
    (rms_of_sup (by norm_num) hq) i
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ))] at hw
  linarith only [h, hw]

theorem complete_mass (hm : n = 2*m) (hn : 128 ≤ n)
    (ha : AntiField q m) (hq : Frozen.RMS q Q) :
    energy (complete n q) ≤ Q ^ 2 / 2 := by
  have hs := complete_self hm (by omega) ha
  have h := hs.mass hm (by omega) (by norm_num) (fun _ => b_pair_128 hn)
  rw [complete_radial hm (by omega) ha] at h
  have he := V_harmonic (show Even n from ⟨m, by omega⟩) hn q
  linarith only [h, he, Box.V_nonneg q, hq.sq]

theorem complete_peak (hm : n = 2*m) (hn : 3 ≤ n)
    (ha : AntiField q m) (hQ : 0 ≤ Q) (hq : ∀ i, |q i| ≤ Q) (p : Pair n) :
    ‖ratios (complete n q) p‖ ≤ (1 + 1.415) * Q / n := by
  have h₀ (i : ZMod n) : |edgeReal (complete n q) i| ≤ √2 * Q := by
    rw [complete_real hm hn ha]
    exact J_rms_sup hn (rms_of_sup hQ hq) _
  have h₁ (i : ZMod n) : |edgeImag (complete n q) i| ≤ Q := by
    simp only [complete_imag hm hn ha, abs_neg]
    exact hq _
  rw [ratios, le_div_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
  refine (center_peak_of_edges (by omega) hQ hQ h₀ h₁ _ _).trans ?_
  have h := mul_le_mul_of_nonneg_right (show √2 ≤ 1.415 from Real.sqrt_le_iff.mpr
    (by norm_num)) hQ
  linarith only [h]

end Erdos1045.Tail
