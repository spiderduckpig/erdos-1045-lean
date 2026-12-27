module

public import Diameter.Defs
public import Diameter.IntervalForms

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

open Finset Real

/-- First and second moments with an upper bound on the atoms. -/
structure Totals where
  total : ℤ
  squares : ℤ
  upper : ℤ

def Totals.add (t : Totals) (x : ℤ) : Totals :=
  ⟨t.total+x,t.squares+x*x,max t.upper x⟩

def totals (f : ℕ → ℤ) : ℕ → Totals
  | 0 => ⟨0,0,0⟩
  | n+1 => (totals f n).add (f n)

theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    (totals f n).total = ∑ i ∈ range n, f i ∧
    (totals f n).squares = ∑ i ∈ range n, (f i)^2 := by
  induction n with
  | zero => simp [totals]
  | succ n ih => simp only [totals, Totals.add, ih, sum_range_succ, sq, and_self]

theorem upper_nonneg (f : ℕ → ℤ) (n : ℕ) : 0 ≤ (totals f n).upper := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem le_upper (f : ℕ → ℤ) (n : ℕ) (i : ℕ) (hi : i < n) :
    f i ≤ (totals f n).upper := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact (ih h).trans (le_max_left _ _)
    · subst i
      exact le_max_right _ _

def Totals.sum (t : Totals) : ℚ := (t.total : ℚ)/S
def Totals.var (t : Totals) : ℚ := (t.squares : ℚ)/(S : ℚ)^2
def Totals.top (t : Totals) : ℚ := (t.upper : ℚ)/S

theorem sum_eq (f : ℕ → ℤ) (n : ℕ) :
    (∑ j : Fin n, (f j.val : ℝ) / S) = ((totals f n).sum : ℝ) := by
  rw [← sum_div, Totals.sum, (total_eq f n).1, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Int.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (f j : ℝ))]

theorem var_eq (f : ℕ → ℤ) (n : ℕ) :
    (∑ j : Fin n, ((f j.val : ℝ) / S)^2) = ((totals f n).var : ℝ) := by
  simp only [div_pow, ← sum_div]
  rw [Totals.var, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast,
    (total_eq f n).2, Int.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (f j : ℝ)^2)]
  simp only [Int.cast_pow]

def Totals.margin (t : Totals) (a e u y : ℚ) : ℚ :=
  y - a * e - t.sum - t.top * u

def Totals.OK (t : Totals) (a e u y : ℚ) : Prop :=
  0 < t.margin a e u y ∧ 2 * u * t.var < (t.margin a e u y)^2

instance (t : Totals) (a e u y : ℚ) : Decidable (t.OK a e u y) := by
  unfold Totals.OK
  infer_instance

theorem Totals.OK.sound {t : Totals} {a e u y : ℚ} (h : t.OK a e u y) :
    (a : ℝ) * e + (t.sum : ℝ) + √(2 * (u : ℝ) * (t.var : ℝ)) + (t.top : ℝ) * u <
      (y : ℝ) := by
  have hp := (Rat.cast_pos (K := ℝ)).mpr h.1
  have ht := (Rat.cast_lt (K := ℝ)).mpr h.2
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow] at ht
  have hs := (sqrt_lt' hp).mpr ht
  simp only [Totals.margin, Rat.cast_sub, Rat.cast_mul] at hs
  linarith only [hs]

def costBox (n : ℕ) : QI := ((stepBox n).scale (1/2)).cos 16

def energyBox (n : ℕ) (r : Input) : QI :=
  (((((costBox n)⁻¹ - QI.point 1).scale ((n : ℚ)^2)) +
    QI.point r.D).scale (1/(n : ℚ))).round S

def rho (n : ℕ) (r : Input) : ℚ := 1 - r.D / (n : ℚ)^2

def target (n : ℕ) (r : Input) : QI :=
  (((QI.point (r.b)).sin 16).scale (rho n r)).round S

theorem energy_sound (n : ℕ) (r : Input) (h : (costBox n).Away) :
    (energyBox n r).Holds (energy n r.D) := by
  have hc : (costBox n).Holds (cos (π / (2*n))) := by
    have ht := ((step_holds n).scale (1/2)).cos 16
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      show (1 : ℝ) / 2 * (π / n) = π / (2*n) by ring] at ht
    exact ht
  have ht := (((((hc.inv h).sub (QI.holds_point 1)).scale ((n : ℚ)^2)).add
    (QI.holds_point r.D)).scale (1/(n : ℚ))).round S S_pos
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_pow] at ht
  rw [one_div (n : ℝ), inv_mul_eq_div] at ht
  exact ht

theorem target_sound (n : ℕ) (r : Input) :
    (target n r).Holds (correlation n r.D * sin (r.b : ℝ)) := by
  have h := (((QI.holds_point (r.b)).sin 16).scale (rho n r)).round S S_pos
  rw [show (rho n r : ℝ) = correlation n r.D by
    simp only [rho, correlation, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_one]] at h
  exact h

def Check (n k : ℕ) (r : Input) : Prop :=
  (denom n k).normSq.Away ∧ (costBox n).Away ∧
  (0 ≤ r.b ∧ r.b ≤ 3) ∧
  (totals (tick n k r false) n).OK (num (r.shift)) (energyBox n r).hi r.U (target n r).lo ∧
  (totals (tick n k r true) n).OK (num (r.shift)) (energyBox n r).hi r.U (target n r).lo

instance (n k : ℕ) (r : Input) : Decidable (Check n k r) := by unfold Check; infer_instance

variable {n k : ℕ} [NeZero n] {r : Input}

theorem Check.support (h : Check n k r) (hn : 2 ≤ n) (hk : k < n)
    (hc : nodesOK (circle n) n) (v : Bool) :
    Support (n := n) (priceCoeff k (r.b) v)
      (num (r.shift)) (energy n r.D) r.U (correlation n r.D) (r.b) := by
  obtain ⟨hd, he, _, hf, ht⟩ := h
  let f := tick n k r v
  have hv : (totals f n).OK (num (r.shift)) (energyBox n r).hi r.U
      (target n r).lo := by
    cases v
    · exact hf
    · exact ht
  have ha : (0 : ℝ) ≤ num (r.shift) := Rat.cast_nonneg.mpr (by unfold num; positivity)
  have hm : 0 ≤ ((totals f n).top : ℝ) := by
    rw [Totals.top, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_nonneg (by exact_mod_cast upper_nonneg f n) pos.le
  refine ⟨fun j ↦ (f j.val : ℝ)/S, (totals f n).top, ha, hm,
    tick_bound r hn hk hc hd v, ?_, ?_⟩
  · intro j
    rw [Totals.top, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_upper f n j j.isLt)) pos.le
  · rw [sum_eq, var_eq]
    refine lt_of_le_of_lt ?_ (hv.sound.trans_le (target_sound n r).1)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (energy_sound n r he).2 ha) le_rfl) le_rfl) le_rfl

theorem Check.angle {z : Fin n → ℂ} (h : Check n k r) (hn : 2 ≤ n) (hk : k < n)
    (hc : nodesOK (circle n) n)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular n) ≤ (r.D : ℝ))
    (he : Perimeter.V z 1 1 ≤ (r.U : ℝ)) (i : Fin n) :
    |(Cone.ratio z k i).arg| ≤ (r.b : ℝ) := by
  have hl : (0 : ℝ) ≤ (r.b : ℝ) := Rat.cast_nonneg.mpr h.2.2.1.1
  have hu : (r.b : ℝ) ≤ 3 := by exact_mod_cast h.2.2.1.2
  exact normalized_angle hn ho hg hz hd he hk.le hl (hu.trans pi_gt_three.le)
    (h.support hn hk hc) i

end Erdos1045.GridAngle.Ticks
