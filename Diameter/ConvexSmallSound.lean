module

public import Diameter.ConvexSmallUpper
public import Diameter.ConvexSmallRead

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps.Band

open Perimeter Real Spectral.Grid

variable {n k D U B L : ℕ} [NeZero n]

private theorem frac_sub {j : ℕ} (hj : j ≤ n) :
    (frac (n-j) n).Holds (1-(j : ℝ)/n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := holds_frac (n-j) n (NeZero.pos n)
  rw [Nat.cast_sub hj, sub_div, div_self hn] at h
  exact h

private theorem frac_sq (D : ℕ) : (frac D (10000*n*n)).Holds
    (((D : ℝ)/10000)/((n : ℝ)*n)) := by
  have hn := NeZero.pos n
  have h := holds_frac D (10000*n*n) (by positivity)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  convert h using 1
  field_simp

set_option maxHeartbeats 800000 in
theorem sound (hn : 16 ≤ n) (hk : k ∈ layers n) (_hb : 0 < B)
    (hc : test n k D U B L) :
    0 < (L : ℝ)/sc ∧ (B : ℝ)/100 < π/2 ∧
    Sufficient n k (D/10000) (U/10000) (B/100) (L/sc) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hB,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hc
  have hn₀ := NeZero.pos n
  have hn' : 0 < (nat n).lo := Nat.mul_pos (by decide : 0 < sc) hn₀
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hh : (trig n k / trig n 1).Holds (arcU n k) :=
    (holds_trig (by omega : k ≤ n)).div (holds_trig (by omega : 1 ≤ n)) h₁
  have hh₂ : (trig n (2*k) / trig n 2).Holds (arcU₂ n k) :=
    (holds_trig (by omega : 2*k ≤ n)).div (holds_trig (by omega : 2 ≤ n)) h₂
  have ho : (nat 1).Holds 1 := by simpa using holds_nat 1
  have ht : (nat 2).Holds 2 := by simpa using holds_nat 2
  have he : (nat 1 / trig (2*n) (n-1)).Holds (radiusTop n) := ho.div (holds_half n) h₃
  have hge : 0 ≤ radiusTop n - 1 := by
    rw [radiusTop, sub_nonneg, one_le_div ((holds_half n).pos h₃)]
    exact cos_le_one _
  have hN : (nat (n*n)).Holds ((n : ℝ)*n) := by simpa only [Nat.cast_mul] using holds_nat (n*n)
  have hE := (((hN.mul (he.sub ho hge)).add (holds_frac D 10000 (by decide))).div
    (holds_nat n) hn')
  rw [Nat.cast_ofNat] at hE
  have hu : (frac U 10000).Holds ((U : ℝ)/10000) := by simpa using holds_frac U 10000 (by decide)
  have hl : (frac (n-2*k) n).Holds (1-2*((k : ℝ)/n)) := by
    have hl := frac_sub (by omega : 2*k ≤ n)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at hl
    exact hl
  have hs := holds_frac k n hn₀
  have hr := frac_sub (by omega : k ≤ n)
  have hd := hh.div (holds_nat n) hn'
  have hA := (holds_nat k).mul hr
  have hJ := hl.mul hh₂
  obtain ⟨hS,hP⟩ := holds_sb_cb hB
  have hL := holds_tick L
  have hQ := hS.add ((ht.mul hL).mul hd)
  have hF := hL.mul hl
  have hV := variance_sound hP hQ hF hA hJ hl hh hd
  obtain ⟨M,hM,hceil⟩ := upper_sound hn hk hP hQ hF hs hr hd
  have hcost := ((((hE.div (ht.mul hL) h₄).add
    ((he.mul (hA.clip (hh.mul hd))).mul hL)).add
    (((ht.mul hu).mul hV).root)).add (hM.mul hu)).add (((frac_sq (n := n) D).mul hh).mul hS)
  refine ⟨pos_of_mul_pos_right ((ht.mul hL).pos h₄) zero_le_two, ?_, M, hceil, ?_⟩
  · have hB' : (B : ℝ) ≤ 150 := by exact_mod_cast hB
    linarith only [hB', pi_gt_three]
  · exact hcost.lt (hh.mul hS) h₅

end Erdos1045.Cone.SmallCaps.Band

