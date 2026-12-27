module

public import Diameter.WordCorrelation

/-!
# Centering and orientation of a configuration

For a strictly counterclockwise list of even order at least four,
translation and a direct rotation put its center at zero and its
first correlation on the positive real axis.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Finset
open scoped ComplexConjugate

variable {n m : ℕ} {z w : Fin n → ℂ}

def Gauge (z : Fin n → ℂ) : Prop :=
  (∑ i, z i) = 0 ∧ (correlation z).im = 0 ∧ 0 < (correlation z).re

def centroid (z : Fin n → ℂ) : ℂ := (∑ i, z i) / (n : ℂ)

def phase (z : Fin n → ℂ) : ℂ := conj (correlation z) / (‖correlation z‖ : ℂ)

def normalize (z : Fin n → ℂ) (i : Fin n) : ℂ := phase z * (z i - centroid z)

theorem SameDistances.feasible (h : SameDistances z w) (hz : Feasible z) : Feasible w :=
  fun i j => (h i j).trans_le (hz i j)

theorem SameDistances.optimal (h : SameDistances z w) (hz : Optimal z) : Optimal w :=
  ⟨h.feasible hz.1, (Δ_congr h).trans hz.2⟩

theorem SameDistances.symm (h : SameDistances z w) : SameDistances w z :=
  fun i j => (h i j).symm

theorem SameDistances.trans {v : Fin n → ℂ} (h : SameDistances z w) (h' : SameDistances w v) :
    SameDistances z v := fun i j => (h' i j).trans (h i j)

theorem SameDistances.reindex (h : SameDistances z w) (p : Equiv.Perm (Fin n)) :
    SameDistances (z ∘ p) (w ∘ p) := fun i j => h (p i) (p j)

theorem Gauge.rotation (h : Gauge z) :
    ∑ i, (z i * conj (regular n i)).im = 0 := by
  simpa only [correlation, Complex.im_sum] using h.2.1

theorem Gauge.correlation_eq_norm (h : Gauge z) :
    correlation z = (‖correlation z‖ : ℂ) := by
  have he : correlation z = ((correlation z).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact h.2.1
  have hn : ‖correlation z‖ = (correlation z).re := by
    calc
      _ = ‖((correlation z).re : ℂ)‖ := congrArg norm he
      _ = _ := Complex.norm_of_nonneg h.2.2.le
  rw [hn, ← he]

theorem norm_phase (h : correlation z ≠ 0) : ‖phase z‖ = 1 := by
  rw [phase, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem phase_mul (h : correlation z ≠ 0) :
    phase z * correlation z = (‖correlation z‖ : ℂ) := by
  have hn : (‖correlation z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  rw [phase, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn]

theorem normalize_distances (h : correlation z ≠ 0) : SameDistances z (normalize z) := by
  intro i j
  rw [normalize, normalize, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_phase h, one_mul]

theorem normalize_sum (z : Fin n → ℂ) [NeZero n] : ∑ i, normalize z i = 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [normalize, centroid, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self, mul_zero]

theorem orient_direct {u : ℂ} (hu : ‖u‖ = 1) (p x y z : ℂ) :
    orient (u * (x - p)) (u * (y - p)) (u * (z - p)) = orient x y z := by
  rw [orient_eq_im, orient_eq_im, ← mul_sub, ← mul_sub, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right, map_mul]
  have he : conj u * u = 1 := by rw [Complex.conj_mul', hu]; norm_num
  rw [mul_mul_mul_comm, he, one_mul]

theorem normalize_order (ho : BoundaryOrder z) (h : correlation z ≠ 0) :
    BoundaryOrder (normalize z) := by
  intro i j k hij hjk
  simp only [normalize, orient_direct (norm_phase h)]
  exact ho hij hjk

theorem normalize_fixed (h : Gauge z) : normalize z = z := by
  have hs : centroid z = 0 := by rw [centroid, h.1, zero_div]
  have hn : correlation z ≠ 0 := by
    intro he
    have hpos := h.2.2
    rw [he, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have hu : phase z = 1 := by
    apply mul_right_cancel₀ hn
    rw [phase_mul hn, one_mul, ← h.correlation_eq_norm]
  funext i
  rw [normalize, hu, hs, sub_zero, one_mul]

variable [NeZero m] {x y : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}

theorem SameDistances.contacts (h : SameDistances x y) (hx : Contacts s x) : Contacts s y :=
  fun i j => by rw [h i j, hx i j]

theorem correlation_direct (z : Fin (2 * m) → ℂ) (u p : ℂ) :
    correlation (fun i => u * (z i - p)) = u * correlation z := by
  rw [correlation_half, correlation_half, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [diagonal, ← mul_sub, sub_sub_sub_cancel_right, mul_assoc]

theorem correlation_normalize (h : correlation x ≠ 0) :
    correlation (normalize x) = (‖correlation x‖ : ℂ) := by
  unfold normalize
  rw [correlation_direct, phase_mul h]

theorem gauge_normalize (h : correlation x ≠ 0) : Gauge (normalize x) := by
  refine ⟨normalize_sum x, ?_, ?_⟩
  · rw [correlation_normalize h, Complex.ofReal_im]
  · rw [correlation_normalize h, Complex.ofReal_re]
    exact norm_pos_iff.mpr h

theorem normalize_ccw (hm : 2 ≤ m) (ho : BoundaryOrder x) :
    Gauge (normalize x) ∧ BoundaryOrder (normalize x) ∧ SameDistances x (normalize x) :=
  let h := correlation_ne_zero hm ho
  ⟨gauge_normalize h, normalize_order ho h, normalize_distances h⟩

end Erdos1045.Word
