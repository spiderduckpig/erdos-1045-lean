module

public import Diameter.ConeField
public import Diameter.ConeUnique
public import Diameter.WordCorrelation
import Diameter.BuildGroup0375

/-!
# A matching obstruction for twelve and fourteen vertices

Two edges next to a long contact have a normalized length product
above 0.36. This forces a loss on their opposite chord.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Low

open Real
open scoped Fin.NatCast ComplexConjugate

private theorem length_bound {r : ℝ} (hr : 0 < r) (h : phi r ≤ 0.2) : r < 1.8 := by
  by_contra! hc
  have hi := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (1 + 2*r) by positivity)
  nlinarith only [hc, hi, phi_lower hr, sq_nonneg (r - 1.8)]

private theorem product_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : phi x + phi y ≤ 0.2) : 0.36 < x*y := by
  have hp : 0 < √(x*y) := by positivity
  have hv : phi (√(x*y)) ≤ 0.1 := by linarith only [hu, phi_pair hx hy]
  have hs : 0.6 < √(x*y) := by
    by_contra! hl
    have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * (1 + 2*√(x*y)) by positivity)
    nlinarith only [hl, ht, phi_lower hp, sq_nonneg (√(x*y) - 0.6)]
  nlinarith only [hs, sq_sqrt (mul_pos hx hy).le, sq_nonneg (√(x*y) - 0.6)]

private theorem low_sine {n : ℝ} (hn : 12 ≤ n) (hu : n ≤ 14) :
    0.22 ≤ sin (π/n) ∧ sin (π/n) ≤ 0.27 := by
  have hn₀ : 0 < n := by linarith
  have ha : 0.224 ≤ π/n := (le_div_iff₀ hn₀).mpr (by linarith [pi_gt_d2])
  have hb : π/n ≤ 0.27 := (div_le_iff₀ hn₀).mpr (by linarith [pi_lt_d2])
  have hp : 0 < π/n := by positivity
  have hc := pow_le_pow_left₀ hp.le hb 3
  exact ⟨by linarith only [ha, hc, sin_gt_sub_cube hp], (sin_le hp.le).trans hb⟩

private theorem edge_pair {n x y : ℝ} (hn : 12 ≤ n) (hn' : n ≤ 14)
    (hx : 0 < x) (hy : 0 < y)
    (h : phi (x / (2 * sin (π / n))) + phi (y / (2 * sin (π / n))) ≤ 0.2) :
    x ≤ 1 ∧ y ≤ 1 ∧ 1/16 ≤ x*y := by
  obtain ⟨hs,ht⟩ := low_sine hn hn'
  have hp : 0 < 2 * sin (π/n) := by linarith
  have hx' := div_pos hx hp
  have hy' := div_pos hy hp
  have hu := (div_lt_iff₀ hp).mp (length_bound hx' (by linarith only [h,phi_nonneg hy']))
  have hv := (div_lt_iff₀ hp).mp (length_bound hy' (by linarith only [h,phi_nonneg hx']))
  have hw := product_bound hx' hy' h
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hp hp)] at hw
  refine ⟨by linarith only [hu, ht], by linarith only [hv, ht], ?_⟩
  nlinarith only [hw, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.22) hs 2]

private theorem obstruction {A B C D : ℂ} {n d : ℝ} (hn : 12 ≤ n) (hn' : n ≤ 14)
    (hCD : ‖D - C‖ = 2) (hAC : 0 < ‖A - C‖) (hBD : 0 < ‖B - D‖)
    (hAD : ‖A - D‖ ≤ 2) (hBC : ‖B - C‖ ≤ 2)
    (hside : 0 ≤ (conj (D - C) * (A - C)).im * (conj (D - C) * (B - C)).im)
    (hdef : n / 4 * (4 - ‖A - B‖ ^ 2) ≤ d)
    (hu : phi (‖A - C‖ / (2 * sin (π / n))) + phi (‖B - D‖ / (2 * sin (π / n))) ≤ 0.2) :
    0.3 < d := by
  obtain ⟨hx,hy,hxy⟩ := edge_pair hn hn' hAC hBD hu
  have h := contact_cost hCD hAC hBD hAD hBC hside hx hy le_rfl
  have hg : 7/64 ≤ 4 - ‖A - B‖^2 := by linarith only [h,hxy]
  have hh := mul_le_mul hn hg (by norm_num) (by linarith only [hn])
  linarith only [hh,hdef]

variable {m : ℕ} [NeZero m] {z w : Fin (2*m) → ℂ}

theorem no_long_contact (hm : 6 ≤ m) (hm₁ : m ≤ 7) (hf : Feasible z) (hi : Function.Injective z)
    (ho : BoundaryOrder z) (hw : ∀ i, ‖w i‖ = 1)
    (hop : ∀ i, w (i + (m : Fin (2*m))) = -w i)
    (hu : Perimeter.V z 1 1 ≤ 0.2)
    (hd : alignment z w ≤ 0.3)
    {i j : Fin (2*m)} (hij : (j - i).val = m + 2) : ‖z i - z j‖ ≠ 2 := by
  intro he
  let a := i + 1
  let b := i + ((m + 1 : ℕ) : Fin (2*m))
  have hj : j = i + ((m + 2 : ℕ) : Fin (2*m)) := by
    rw [← hij, Fin.cast_val_eq_self, add_sub_cancel]
  have hba : b = a + (m : Fin (2*m)) := by
    unfold a b
    rw [Nat.cast_add, Nat.cast_one]
    abel
  have hjb : j = b + 1 := by
    unfold b
    rw [hj, show m + 2 = m + 1 + 1 by omega, Nat.cast_add, Nat.cast_one, add_assoc]
  have hib : i ≠ b := by
    intro h
    have hz : ((m+1 : ℕ) : Fin (2*m)) = 0 :=
      add_left_cancel (h.symm.trans (add_zero i).symm)
    have hv := congrArg Fin.val hz
    rw [Fin.val_cast_of_lt (by omega : m + 1 < 2 * m), Fin.val_zero] at hv
    omega
  have hpos (k : Fin (2*m)) : 0 < Perimeter.X z 1 1 k :=
    Perimeter.X_pos hi zero_lt_one (by decide) (by omega) k
  have hcost := (pair_le_sum (fun k => Perimeter.phi_nonneg (hpos k)) hib).trans hu
  have hside := ho.same_arc i (a := 1) (b := m + 1) (c := m + 2) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [← hj, Nat.cast_one, orient_eq_im, orient_eq_im] at hside
  have hdef := opposite_deficit hf hw hop a
  rw [← hba] at hdef
  have hn : (12 : ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast (show 12 ≤ 2*m by omega)
  have hu₁ : ((2*m : ℕ) : ℝ) ≤ 14 := by exact_mod_cast (show 2*m ≤ 14 by omega)
  have hedge (k : Fin (2*m)) : 0 < ‖z (k + 1) - z k‖ := by
    have hk := hpos k
    simp only [Perimeter.X, Nat.cast_one] at hk
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h, zero_div] at hk; exact lt_irrefl _ hk
  have hbd : 0 < ‖z b - z j‖ := by rw [norm_sub_rev, hjb]; exact hedge b
  have he' : ‖z j - z i‖ = 2 := (norm_sub_rev _ _).trans he
  apply (obstruction hn hu₁ he' (hedge i) hbd (hf a j) (hf b i) hside.le hdef ?_).not_ge hd
  rw [norm_sub_rev (z b), hjb]
  simpa only [Perimeter.X, Perimeter.angle, Nat.cast_one, mul_one, Perimeter.phi, phi] using hcost

theorem noLong (hm : 6 ≤ m) (hu : m ≤ 7)
    (h : ∀ z : Fin (2*m) → ℂ, Optimal z → BoundaryOrder z → Word.Gauge z →
      deficit z ≤ 0.3 ∧ Perimeter.V z 1 1 ≤ 0.2) : Word.NoLong m := by
  intro z hz ho hg i j hij
  obtain ⟨hd,he⟩ := h z hz ho hg
  have hr (a : Fin (2*m)) :
      regular (2*m) (a + (m : Fin (2*m))) = -regular (2*m) a := by
    have hh : (m : Fin (2*m)) = Word.half m := by
      apply Fin.ext
      rw [Fin.val_cast_of_lt (by omega : m < 2*m), Word.val_half]
    rw [hh, regular_add, Word.regular_half, mul_neg_one]
  exact lt_of_le_of_ne (hz.1 i j)
    (no_long_contact hm hu hz.1 hz.injective ho (fun a => norm_regular a) hr he hd hij)

end Erdos1045.Cone.Low

