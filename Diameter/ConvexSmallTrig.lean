module

public import Diameter.ConvexSmallBand

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps.Band

open Spectral.Grid Real Perimeter

theorem holds_trig {n j : ℕ} [NeZero n] (hj : j ≤ n) :
    (trig n j).Holds (sin (angle n j)) := by
  rcases hj.eq_or_lt with h|h
  · subst j
    have hm : angle n n = π := by
      rw [angle, mul_div_cancel_right₀ _ (NeZero.ne (n : ℝ))]
    simpa [Holds, trig, hm, foldIndex, angle, NeZero.ne (n : ℝ)] using folding n n
  · rw [sin_fold, Nat.div_eq_of_lt h, Nat.zero_mod, ite_eq_left rfl]
    exact folding n j

theorem holds_cos {n j : ℕ} [NeZero n] (hj : 2*j ≤ n) :
    (trig (2*n) (n-2*j)).Holds (cos (angle n j)) := by
  have hn := NeZero.pos n
  have h : angle (2*n) (n-2*j) = π/2 - angle n j := by
    unfold angle
    rw [Nat.cast_sub hj]
    push_cast
    field_simp
  rw [← sin_pi_div_two_sub, ← h]
  exact holds_trig (by omega)

theorem holds_half (n : ℕ) [NeZero n] :
    (trig (2*n) (n-1)).Holds (cos (π/(2*n))) := by
  have hn := NeZero.pos n
  have h : angle (2*n) (n-1) = π/2 - π/(2*n) := by
    unfold angle
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
  rw [← sin_pi_div_two_sub, ← h]
  exact holds_trig (by omega)

private theorem cap_angles {B : ℕ} :
    angle piHi (sc*B) ≤ (B : ℝ)/100 ∧ (B : ℝ)/100 ≤ angle piLo (sc*B) := by
  have h₁ : (piLo : ℝ) ≤ 100 * sc * π := by
    norm_num [piLo, sc]
    linarith only [pi_gt_d20]
  have h₂ : 100 * sc * π ≤ (piHi : ℝ) := by
    norm_num [piHi, sc]
    linarith only [pi_lt_d20]
  have hlo : 0 < (piLo : ℝ) := Nat.cast_pos.mpr (by decide)
  have hhi : 0 < (piHi : ℝ) := Nat.cast_pos.mpr (by decide)
  unfold angle
  rw [Nat.cast_mul, div_le_iff₀ hhi, le_div_iff₀ hlo]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) B)]
  · linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) B)]

theorem holds_sb_cb {B : ℕ} (hB : B ≤ 150) :
    (sb B).Holds (sin ((B : ℝ)/100)) ∧ (cb B).Holds (cos ((B : ℝ)/100)) := by
  let : NeZero piLo := ⟨by decide⟩
  let : NeZero piHi := ⟨by decide⟩
  have hilo : 2*(sc*B) ≤ piLo := by unfold piLo sc; norm_num; omega
  have hihi : 2*(sc*B) ≤ piHi := by unfold piHi sc; norm_num; omega
  have h₀ : 0 ≤ angle piHi (sc*B) := by unfold angle; positivity
  have h₁ : angle piLo (sc*B) ≤ π/2 := angle_le (by omega)
  obtain ⟨hh,hl⟩ := cap_angles (B := B)
  have hm : (B : ℝ)/100 ≤ π/2 := hl.trans h₁
  have hs := holds_trig (show sc*B ≤ piHi by omega)
  have ht := holds_trig (show sc*B ≤ piLo by omega)
  have hc := holds_cos hilo
  have hd := holds_cos hihi
  rw [← Nat.mul_assoc] at hc hd
  refine ⟨⟨hs.1.trans ?_, le_trans ?_ ht.2⟩, ⟨hc.1.trans ?_, le_trans ?_ hd.2⟩⟩
  · exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [h₀,pi_pos]) hm hh) sc_pos.le
  · exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [h₀,hh,pi_pos]) h₁ hl) sc_pos.le
  · exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      (by positivity) (by linarith only [h₁,pi_pos]) hl) sc_pos.le
  · exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      h₀ (by linarith only [hm,pi_pos]) hh) sc_pos.le

end Erdos1045.Cone.SmallCaps.Band

