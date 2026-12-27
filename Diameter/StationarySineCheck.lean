module

public import Diameter.StationarySine
public import Diameter.StationaryBoxes
public import Diameter.IntervalInverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Diameter.BuildAfterMatrixAssembly

/-! # Verification of a stationary reference in sine coordinates -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Metric Fin.NatCast
open scoped Real

/-- Slot order, the directions of the oriented contact chords, and the proposed angles. -/
structure Layout (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  dirs : Edges n
  q : ℕ → ℚ

namespace Layout

variable {n : ℕ} [NeZero n] (d : Layout n) {Y : Grid.Input n} {x : State n}
  {w : Fin n → ℂ} {e : Edges n} {c : List ℕ}

def J (c : List ℕ) (j : ℕ) := (c.take j).sum

def vector (x : State n) (i : Fin n) := chord (points x) (d.dirs i)

def t (x : State n) (k : ℕ) : ℝ :=
  (d.vector x (k : Fin n) / d.vector x 0).arg + ((k/n : ℕ) : ℝ) * π

def site (x : State n) (k : ℕ) : ℂ :=
  (points x (d.σ (k : Fin n)) - points x (d.σ 0)) / d.vector x 0

def vecBox (Y : Grid.Input n) (i : Fin n) : CQI :=
  Grid.vertexBox Y (d.dirs i).1 - Grid.vertexBox Y (d.dirs i).2

def checkArg (z : CQI) (q : ℚ) : Prop :=
  0 ≤ z.im.lo ∧ z.re.ArccosOK (QI.around q (1/10^9)) 32

instance (z : CQI) (q : ℚ) : Decidable (checkArg z q) := by unfold checkArg; infer_instance

def checkAngles (Y : Grid.Input n) : Bool :=
  decide ((d.vecBox Y 0).normSq.Away ∧ d.q 0 = 0) &&
  Grid.onFin fun i =>
    decide (d.q i.val + 1/10^9 < (if i.val+1 < n then d.q (i.val+1) - 1/10^9 else 3)) &&
    (decide (i.val = 0) || decide (checkArg (d.vecBox Y i / d.vecBox Y 0) (d.q i.val)))

def Fits (c : List ℕ) : Prop :=
  c.sum = n ∧ ∀ j : Fin c.length, J c j < J c (j.val+1) ∧ J c (j.val+1) ≤ n ∧
    ∀ k : Fin n, J c j ≤ k.val → k.val < J c (j.val+1) →
      d.dirs k = if j.val % 2 = 0 then (d.σ (J c (j.val+1)), d.σ k)
        else (d.σ k, d.σ (J c (j.val+1)))

instance (c : List ℕ) : Decidable (d.Fits c) := by unfold Fits; infer_instance

def Valid (e : Edges n) : Prop :=
  ∀ i, ∃ k, e k = d.dirs i ∨ e k = (d.dirs i).swap

instance (e : Edges n) : Decidable (d.Valid e) := by unfold Valid; infer_instance

theorem t_period (x : State n) (k : ℕ) : d.t x (k+n) = d.t x k + π := by
  have h : ((k+n:ℕ) : Fin n) = (k : Fin n) := by
    apply Fin.ext
    rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mod_right]
  rw [t, t, h, Nat.add_div_right _ (NeZero.pos n), Nat.cast_add, Nat.cast_one]
  ring

theorem t_lt {k : ℕ} (hk : k < n) :
    d.t x k = (d.vector x (k : Fin n) / d.vector x 0).arg := by
  simp [t, Nat.div_eq_of_lt hk]

omit [NeZero n] in
theorem vector_norm (hy : kkt e w x = 0) (hv : d.Valid e) (i : Fin n) :
    ‖d.vector x i‖ = 2 := by
  obtain ⟨k,hk⟩ := hv i
  exact contact_length hy ⟨k, hk⟩

theorem ratio_norm (hy : kkt e w x = 0) (hv : d.Valid e) (i : Fin n) :
    ‖d.vector x i / d.vector x 0‖ = 1 := by
  rw [norm_div, d.vector_norm hy hv, d.vector_norm hy hv]
  norm_num

theorem t_zero (hy : kkt e w x = 0) (hv : d.Valid e) : d.t x 0 = 0 := by
  have h : d.vector x 0 ≠ 0 := norm_pos_iff.mp (by rw [d.vector_norm hy hv]; norm_num)
  simp [t, div_self h]

theorem ray_eq (hy : kkt e w x = 0) (hv : d.Valid e) {k : ℕ} (hk : k < n) :
    Sine.ray (d.t x k) = d.vector x k / d.vector x 0 := by
  rw [d.t_lt hk, Sine.ray]
  simpa only [d.ratio_norm hy hv, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (d.vector x k / d.vector x 0)

omit [NeZero n] in
theorem holds_vecBox (hx : x ∈ closedBall (Grid.decode Y) radius) (i : Fin n) :
    (d.vecBox Y i).Holds (d.vector x i) :=
  (Grid.holds_vertexBox hx _).sub (Grid.holds_vertexBox hx _)

theorem arg_bound {z : ℂ} {a : CQI} {q : ℚ} (h : checkArg a q)
    (ha : a.Holds z) (hn : ‖z‖ = 1) : |z.arg - (q : ℝ)| ≤ 1/10^9 := by
  have hi := Complex.arg_nonneg_iff.mpr (ha.2.nonneg h.1)
  have hr := Complex.norm_mul_cos_arg z
  rw [hn, one_mul] at hr
  have ht := ha.1.arccos_of_check 32 h.2
  rw [← hr, Real.arccos_cos hi (Complex.arg_le_pi _), QI.holds_around] at ht
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using ht

theorem t_near (hy : kkt e w x = 0) (hv : d.Valid e)
    (hx : x ∈ closedBall (Grid.decode Y) radius) (ha : d.checkAngles Y = true)
    (k : ℕ) (hk : k < n) : |d.t x k - (d.q k : ℝ)| ≤ 1/10^9 := by
  rw [checkAngles, Bool.and_eq_true, decide_eq_true_eq] at ha
  by_cases h : k = 0
  · rw [h, d.t_zero hy hv, ha.1.2]
    norm_num
  have hu := Grid.onFin_sound ha.2 ⟨k,hk⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
  have he : (k : Fin n) = ⟨k,hk⟩ := Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk])
  rw [d.t_lt hk, he]
  exact arg_bound (hu.2.resolve_left h)
    ((d.holds_vecBox hx _).div (d.holds_vecBox hx 0) ha.1.1) (d.ratio_norm hy hv _)

theorem t_step (hy : kkt e w x = 0) (hv : d.Valid e)
    (hx : x ∈ closedBall (Grid.decode Y) radius) (ha : d.checkAngles Y = true)
    (k : ℕ) (hk : k < n) : d.t x k < d.t x (k+1) := by
  have hl := (abs_le.mp (d.t_near hy hv hx ha k hk)).2
  have ha' := ha
  rw [checkAngles, Bool.and_eq_true] at ha'
  have hc := Grid.onFin_sound ha'.2 ⟨k,hk⟩
  rw [Bool.and_eq_true] at hc
  have he : d.q k + 1/10^9 < (if k+1 < n then d.q (k+1) - 1/10^9 else 3) :=
    of_decide_eq_true hc.1
  by_cases hu : k+1 < n
  · rw [ite_eq_left hu] at he
    have hr : (d.q k : ℝ) + 1/10^9 < (d.q (k+1) : ℝ) - 1/10^9 := by
      simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
        Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr he
    linarith only [hr,hl,(abs_le.mp (d.t_near hy hv hx ha (k+1) hu)).1]
  · rw [ite_eq_right hu] at he
    have hr : (d.q k : ℝ) + 1/10^9 < 3 := by
      simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
        Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr he
    have hend : d.t x n = π := by simpa only [d.t_zero hy hv,zero_add] using d.t_period x 0
    rw [show k+1 = n by omega, hend]
    linarith only [hr,hl,Real.pi_gt_three]

theorem slot (hy : kkt e w x = 0) (hv : d.Valid e) (hc : d.Fits c)
    (j k : ℕ) (hj : j < c.length) (hl : J c j ≤ k) (hu : k < J c (j+1)) :
    d.site x k = d.site x (J c (j+1)) - (-1:ℂ)^j * Sine.ray (d.t x k) := by
  have hb := hc.2 ⟨j,hj⟩
  have hk : k < n := hu.trans_le hb.2.1
  have ht : (k : Fin n).val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
  have he := hb.2.2 (k : Fin n) (ht.symm ▸ hl) (by rwa [ht])
  change d.dirs (k:Fin n) = if j % 2 = 0 then (d.σ (J c (j+1)), d.σ k)
    else (d.σ k, d.σ (J c (j+1))) at he
  rw [d.ray_eq hy hv hk, site, site]
  simp only [vector, he]
  rcases Nat.even_or_odd j with h | h
  · rw [ite_eq_left (Nat.even_iff.mp h), h.neg_one_pow, one_mul]
    simp only [chord]
    ring
  · rw [ite_eq_right (by have := Nat.odd_iff.mp h; omega : j % 2 ≠ 0), h.neg_one_pow]
    simp only [chord]
    ring

def seed (hy : kkt e w x = 0) (hv : d.Valid e) (hc : d.Fits c)
    (hx : x ∈ closedBall (Grid.decode Y) radius) (ha : d.checkAngles Y = true) :
    Sine.Seed (points x) c where
  t := d.t x
  P := fun j => d.site x (J c j)
  σ := d.σ
  scale := d.vector x 0
  origin := points x (d.σ 0)
  reflect := false
  scale_norm := d.vector_norm hy hv 0
  t_zero := d.t_zero hy hv
  t_step := d.t_step hy hv hx ha
  t_period := d.t_period x
  P_zero := by simp [J, site]
  P_end := by
    simp [J, site, hc.1]
  P_step := by
    intro j hj
    have hs := d.slot hy hv hc j (J c j) hj le_rfl (hc.2 ⟨j,hj⟩).1
    exact (eq_sub_iff_add_eq.mp hs).symm
  slots := d.slot hy hv hc

end Layout
end Erdos1045.Stationary
