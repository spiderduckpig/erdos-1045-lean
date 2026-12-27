module

public import Diameter.Defs
public import Diameter.FrozenPartial
public import Diameter.EvenContactDefs

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean)
open Erdos1045.Spectral (V)

variable {n m : ℕ} [NeZero n] {q d g H p : Fin n → ℝ} {v : ZMod n → ℂ}

omit [NeZero n] in
theorem RMS.exact (f : Fin n → ℝ) : RMS f (√(mean (fun i => f i ^ 2))) :=
  ⟨sqrt_nonneg _, (sq_sqrt (by unfold mean; positivity)).ge⟩

theorem RMS.average {a : ℝ} (hf : RMS q a) : mean q ≤ a := by
  have h : RMS (fun _ : Fin n => 1) 1 :=
    ⟨by norm_num, by rw [Tail.mean_const]⟩
  simpa only [mul_one] using hf.cauchy h

theorem speed_rms (hm : n = 2 * m) (hn : 128 ≤ n)
    (hv : Tail.Free v m) (hw : V (Tail.edgeReal v) ≤ 1)
    (hd : RMS d (18.51 / ((n:ℝ)^2 * √(n:ℝ)))) (hh : RMS H (1.01 / n))
    (h : ∀ i, |q i| ≤ speedBound n (eps n) (d i) (H i) (EvenContact.p v q i)) :
    RMS q 0.35 := by
  let Q := √(mean (fun i => q i ^ 2))
  have hq : RMS q Q := RMS.exact q
  have ha := rates hn
  have he := ha.ep
  have hk : 0 ≤ kappa n := by linarith only [kappa_one ha.big]
  have hp := hv.p_rms hm hn (show (0:ℝ) ≤ 1 by norm_num) (by simpa using hw) hq
  have h₁ := (hd.abs_list.smul (show 0 ≤ 1.00002 / eps n by positivity)).mono ha.turn
  have h₂ := (hh.abs_list.smul (show (0:ℝ) ≤ 38 / 6.28 by norm_num)).mono ha.midpoint
  have h₃ := hp.abs_list.smul (show 0 ≤ 54 * kappa n / (n : ℝ)^2 by positivity)
  have h₄ := (((h₁.add h₂).add h₃).major h).lower hq.pos
    (sq_sqrt (by unfold mean; positivity)).le
  apply hq.mono
  linarith only [h₄, mul_le_mul_of_nonneg_right ha.feedback hq.pos, ha.drift]

theorem speed_p (hm : n = 2 * m) (hn : 128 ≤ n)
    (hv : Tail.Free v m) (hw : V (Tail.edgeReal v) ≤ 1) (hq : RMS q 0.35) :
    RMS (EvenContact.p v q) (0.955 * √(n:ℝ)) ∧
    ∀ i, |EvenContact.p v q i| ≤ 0.658 * n := by
  have hw' : V (Tail.edgeReal v) ≤ 1 ^ 2 := by simpa using hw
  exact ⟨(hv.p_rms hm hn zero_le_one hw' hq).mono (rates hn).p_rms,
    fun i => (hv.p_sup hm hn zero_le_one hw' hq i).trans (rates hn).p_sup⟩

omit [NeZero n] in
theorem small_rms (hn : 128 ≤ n) (hd : RMS d (18.51 / ((n:ℝ)^2 * √(n:ℝ))))
    (hh : RMS H (1.01 / n)) (hs : ∀ i, |H i| ≤ 4.3 * kappa n / n)
    (hp : RMS p (0.955 * √(n:ℝ))) :
    RMS (fun i => smallBound (eps n) (d i) (H i) (p i)) 0.0015 := by
  have a := rates hn
  have h₁ := hd.abs_list.mono a.tiny_turn
  have h₂ := (hh.abs_list.mono a.tiny_angle).smul (show (0:ℝ) ≤ 2 by norm_num)
  have h₃ := ((hp.abs_list.smul a.ep.le).mono a.tiny_free).smul (show (0:ℝ) ≤ 2 by norm_num)
  have h₄ := ((hh.mono a.tiny_angle).square (by norm_num : (0:ℝ) ≤ 0.0336)
    (fun i => (hs i).trans a.tiny_peak)).smul (by norm_num : (0:ℝ) ≤ 3.19)
  have h₅ := ((h₁.add h₂).add h₃).smul (by norm_num : (0:ℝ) ≤ 0.021)
  exact (h₅.add h₄).mono (by norm_num)

end Erdos1045.Frozen
