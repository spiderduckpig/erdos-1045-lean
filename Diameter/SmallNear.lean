module

public import Diameter.StationarySineCheck
import Diameter.BuildAfterMatrixBalancedFast

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Layout

open Metric Fin.NatCast

variable {n : ℕ} [NeZero n] (d : Layout n) {Y : Grid.Input n} {x : State n}
  {w : Fin n → ℂ} {e : Edges n}

def fineArg (z : CQI) (q : ℚ) : Prop :=
  0 ≤ z.im.lo ∧ z.re.ArccosOK (QI.around q (1/10^16)) 38

instance (z : CQI) (q : ℚ) : Decidable (fineArg z q) := by unfold fineArg; infer_instance

def checkFine (Y : Grid.Input n) (q : ℕ → ℚ) : Bool :=
  decide ((d.vecBox Y 0).normSq.Away ∧ q 0 = 0) &&
  Grid.onFin fun i => decide (i.val = 0) ||
    decide (fineArg (d.vecBox Y i / d.vecBox Y 0) (q i.val))

theorem fine_bound {z : ℂ} {a : CQI} {q : ℚ} (h : fineArg a q)
    (ha : a.Holds z) (hn : ‖z‖ = 1) : |z.arg - (q : ℝ)| ≤ 1/10^16 := by
  have hi := Complex.arg_nonneg_iff.mpr (ha.2.nonneg h.1)
  have hr := Complex.norm_mul_cos_arg z
  rw [hn,one_mul] at hr
  have ht := ha.1.arccos_of_check 38 h.2
  rw [← hr,Real.arccos_cos hi (Complex.arg_le_pi _),QI.holds_around] at ht
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using ht

theorem fine_near {q : ℕ → ℚ} (hy : kkt e w x = 0) (hv : d.Valid e)
    (hx : x ∈ closedBall (Grid.decode Y) radius) (ha : d.checkFine Y q = true)
    (k : ℕ) (hk : k < n) : |d.t x k - (q k : ℝ)| ≤ 1/10^16 := by
  rw [checkFine,Bool.and_eq_true,decide_eq_true_eq] at ha
  by_cases h : k = 0
  · rw [h,d.t_zero hy hv,ha.1.2]
    norm_num
  have hu := Grid.onFin_sound ha.2 ⟨k,hk⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hu
  have he : (k : Fin n) = ⟨k,hk⟩ := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt hk])
  rw [d.t_lt hk,he]
  exact fine_bound (hu.resolve_left h)
    ((d.holds_vecBox hx _).div (d.holds_vecBox hx 0) ha.1.1) (d.ratio_norm hy hv _)

end Erdos1045.Stationary.Layout
