module

public import Diameter.IntervalComplex
public import Diameter.IntervalFinite
public import Diameter.IntervalInverse
public import Diameter.Secant
import Diameter.BuildAfterSecantTicks14

/-! # Normalized log product from rectangles for the complex coordinates -/

@[expose] public section

namespace Erdos1045.Stationary

open Finset

variable {n : ℕ}

def intervalProduct (f : Fin n → QI) : QI :=
  QI.prodN (fun i => if hi : i < n then f ⟨i,hi⟩ else QI.point 1) n

theorem holds_product {f : Fin n → QI} {g : Fin n → ℝ} (h : ∀ i, (f i).Holds (g i)) :
    (intervalProduct f).Holds (∏ i, g i) := by
  let t (i : ℕ) := if hi : i < n then g ⟨i,hi⟩ else 1
  have ht : ∀ i : Fin n, t i.val = g i := by intro i; simp [t]
  have he : (∏ i, g i) = ∏ i ∈ range n, t i := by
    rw [← Fin.prod_univ_eq_prod_range t]
    exact prod_congr rfl (fun i _ => (ht i).symm)
  rw [he, intervalProduct]
  apply QI.holds_prodN
  intro i hi
  simpa only [t, dite_eq_left hi] using h ⟨i,hi⟩

def productLine (Z : Fin n → CQI) (i : Fin n) : QI :=
  (intervalProduct (fun j => if j < i then
    ((Z i).round (10^36) - (Z j).round (10^36)).normSq else QI.point 1)).round (10^65)

def normalized (Z : Fin n → CQI) : QI :=
  QI.scale (1/(n : ℚ)^n) (intervalProduct (productLine Z))

theorem holds_line {Z : Fin n → CQI} {z : Fin n → ℂ}
    (hz : ∀ i, (Z i).Holds (z i)) (i : Fin n) :
    (productLine Z i).Holds (∏ j ∈ Iio i, ‖z i - z j‖^2) := by
  have he : Iio i = univ.filter (fun j => j < i) := by ext; simp
  rw [he, prod_filter, productLine]
  refine QI.Holds.round (holds_product ?_) _ (by norm_num)
  intro j
  by_cases hj : j < i
  · simp only [hj, ite_true]
    exact (((hz i).round _ (by norm_num)).sub ((hz j).round _ (by norm_num))).sq_norm
  · simp only [hj, ite_false]
    simpa only [Rat.cast_one] using QI.holds_point 1

theorem holds_normalized {Z : Fin n → CQI} {z : Fin n → ℂ}
    (hz : ∀ i, (Z i).Holds (z i)) :
    (normalized Z).Holds (Δ z / (n:ℝ)^n) := by
  have h := (holds_product (holds_line hz)).scale (1 / (n:ℚ)^n)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, one_div ((n : ℝ)^n), mul_comm,
    ← div_eq_mul_inv, ← Secant.Δ_eq_prod] at h
  exact h

def checkNormalized (Z : Fin n → CQI) (a : QI) : Bool :=
  decide ((normalized Z).LogOK a 36)

theorem normalized_log {Z : Fin n → CQI} {z : Fin n → ℂ} {a : QI}
    (hz : ∀ i, (Z i).Holds (z i)) (h : checkNormalized Z a = true) :
    a.Holds (Real.log (Δ z / (n:ℝ)^n)) :=
  (holds_normalized hz).log_of_check 36 (of_decide_eq_true h)

end Erdos1045.Stationary
