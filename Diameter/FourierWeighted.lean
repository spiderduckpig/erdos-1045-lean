module

public import Diameter.FourierKernel

/-!
# Weighted estimates for the observed chord and edge fields

The chord kernel uses just the observed offset vector in each frequency.
This keeps the value of the quadratic form and the point-evaluation estimate.
All entries, including the zero offset, are indexed by the full cyclic grid.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

variable {n : ℕ} [NeZero n]

def chordColumn (z : ZMod n → ℂ) (l : ZMod n) (p : ZMod n × ZMod n) : ℂ :=
  reHat (chord z p.1) l * w (p.2 * l)

theorem chordColumn_orthogonal (z : ZMod n → ℂ) :
    OrthogonalOn univ (chordColumn z) := by
  intro k _ j _ h
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun a _ ↦ ?_
  simp only [chordColumn, map_mul]
  simp_rw [mul_mul_mul_comm (reHat (chord z a) k) _ (conj (reHat (chord z a) j))]
  rw [← mul_sum, sum_w_mul_conj_w, ite_eq_right h, mul_zero]

theorem chordColumn_mass (z : ZMod n → ℂ) (l : ZMod n) :
    mass (chordColumn z) l = (n : ℝ) *
      ∑ a ∈ univ.erase (0 : ZMod n), ‖reHat (chord z a) l‖ ^ 2 := by
  have h : reHat (chord z 0) l = 0 := by simp [reHat, hat_apply]
  rw [mass, Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ (0 : ZMod n))]
  simp [chordColumn, h, ZMod.card, mul_sum]

theorem chordColumn_bound (z : ZMod n → ℂ) {l : ZMod n}
    (hl : 2 ≤ l.val) (hn : l.val + 2 ≤ n) (p : ZMod n × ZMod n) :
    ‖chordColumn z l p‖ ^ 2 ≤ leverage n l.val / n * mass (chordColumn z) l := by
  rw [chordColumn, norm_mul, norm_w, mul_one, chordColumn_mass, ← mul_assoc,
    div_mul_cancel₀ _ (NeZero.ne (n : ℝ))]
  exact reHat_chord_le z hl hn _

/-- The form is twice the half-weighted chord energy. -/
theorem chord_kernel_form (z : ZMod n → ℂ) (a : ZMod n → ℝ) :
    Projection.form (kernel (chordColumn z) a)
      (fun p ↦ (chord z p.1 p.2).re) (fun p ↦ (chord z p.1 p.2).re) =
        2 * ∑ l, a l * modeX z l := by
  rw [(chordColumn_orthogonal z).form_sum, mul_sum]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [chordColumn_mass, modeX]
    ring
  intro p
  exact (inversion (fun i ↦ ((chord z p.1 i).re : ℂ)) p.2).symm

def interiorWeight (a : ZMod n → ℝ) : Prop :=
  ∀ l, a l ≠ 0 → 2 ≤ l.val ∧ l.val + 2 ≤ n

omit [NeZero n] in
theorem interior_alpha : interiorWeight (fun l : ZMod n ↦ alpha n l.val) := by
  intro l h
  change alpha n l.val ≠ 0 at h
  by_contra he
  exact h (by rw [alpha, ite_eq_right he])

/-- Sum of squared weights times the diagonal bounds in each block. -/
def rowBound (a : ZMod n → ℝ) : ℝ := ∑ l, a l ^ 2 * (leverage n l.val / n)

theorem rowBound_nonneg {a : ZMod n → ℝ} (ha : interiorWeight a) : 0 ≤ rowBound a := by
  refine sum_nonneg fun l _ ↦ ?_
  by_cases h : a l = 0
  · simp [h]
  have hi := ha l h
  exact mul_nonneg (sq_nonneg _) (div_nonneg (leverage_pos hi.1 hi.2).le (by positivity))

theorem chord_kernel_bounds (z : ZMod n → ℂ) {a : ZMod n → ℝ} {B : ℝ}
    (ha : interiorWeight a) (ha₀ : ∀ l, 0 ≤ a l) (haB : ∀ l, a l ≤ B) (hB : 0 ≤ B) :
    Projection.KernelBounds (kernel (chordColumn z) a) B (rowBound a) := by
  apply (chordColumn_orthogonal z).kernelBounds (d := fun l ↦ leverage n l.val / n)
    ha₀ haB hB
  · intro l h
    exact div_nonneg (leverage_pos (ha l h).1 (ha l h).2).le (by positivity)
  intro l h p
  exact chordColumn_bound z (ha l h).1 (ha l h).2 p

/-- Weighted chord inequality. M counts each unordered pair once. -/
theorem weighted_chord (z : ZMod n → ℂ) (r : ZMod n → ZMod n → ℝ)
    {a : ZMod n → ℝ} {B M : ℝ} (ha : interiorWeight a)
    (ha₀ : ∀ l, 0 ≤ a l) (haB : ∀ l, a l ≤ B) (hB : 0 ≤ B)
    (hm : (∑ j, ∑ i, (r j i - 1) ^ 2) ≤ 2 * M) :
    ∑ l, a l * modeX z l ≤ (B + Real.sqrt (M * (2 * rowBound a))) *
      ((∑ j, ∑ i, (chord z j i).re ^ 2 / max 1 (r j i)) / 2) := by
  have h := (chord_kernel_bounds z ha ha₀ haB hB).projection
    (fun p ↦ (chord z p.1 p.2).re) (fun p ↦ r p.1 p.2) hB (rowBound_nonneg ha)
    (M := 2 * M) (by rw [Fintype.sum_prod_type]; exact hm)
  rw [chord_kernel_form, Fintype.sum_prod_type,
    show 2 * M * rowBound a = M * (2 * rowBound a) by ring] at h
  linarith only [h]

/-- Fourier columns for the site grid. -/
def siteColumn (l i : ZMod n) : ℂ := w (i * l)

theorem siteColumn_orthogonal : OrthogonalOn univ (siteColumn (n := n)) := by
  intro k _ j _ h
  rw [show (∑ i, siteColumn k i * conj (siteColumn j i)) =
    if k = j then (n : ℂ) else 0 from sum_w_mul_conj_w k j, ite_eq_right h]

theorem siteColumn_mass (l : ZMod n) : mass siteColumn l = n := by
  simp [mass, siteColumn, ZMod.card]

theorem siteColumn_pairing (x : ZMod n → ℝ) (l : ZMod n) :
    pairing siteColumn x l = (n : ℂ) * conj (hat (fun i ↦ (x i : ℂ)) l) := by
  rw [← hat_real_neg, hat_apply, mul_inv_cancel_left₀ (NeZero.ne (n : ℂ))]
  simp only [pairing, siteColumn, mul_neg, neg_neg]

theorem site_kernel_form (a x : ZMod n → ℝ) :
    Projection.form (kernel siteColumn a) x x =
      (n : ℝ) * ∑ l, a l * ‖hat (fun i ↦ (x i : ℂ)) l‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  rw [kernel_form, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [siteColumn_pairing, norm_mul, Complex.norm_conj, siteColumn_mass,
    show ‖(n : ℂ)‖ = (n : ℝ) by simp]
  field_simp

theorem site_kernel_diag (a : ZMod n → ℝ) (i : ZMod n) :
    kernel siteColumn a i i = (∑ l, a l) / n := by
  rw [kernel, Complex.re_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [siteColumn_mass, siteColumn, mul_assoc, mul_comm (conj _), Complex.mul_conj',
    norm_w, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]

theorem site_kernel_bounds {a : ZMod n → ℝ} {B : ℝ}
    (ha : ∀ l, 0 ≤ a l) (haB : ∀ l, a l ≤ B) (hB : 0 ≤ B) :
    Projection.KernelBounds (kernel siteColumn a) B ((∑ l, a l ^ 2) / n) := by
  have hN : (n : ℝ) ≠ 0 := NeZero.ne _
  have h := siteColumn_orthogonal.kernelBounds (d := fun _ ↦ 1 / (n : ℝ)) ha haB hB
    (fun _ _ ↦ by positivity) (fun k _ i ↦ by
      rw [siteColumn_mass, div_mul_cancel₀ _ hN, siteColumn, norm_w, one_pow])
  simpa only [sum_div, mul_one_div] using h

/-- The multiplier estimate with an entropy budget on the edges. -/
theorem weighted_edge (x r : ZMod n → ℝ) {a : ZMod n → ℝ} {B T : ℝ}
    (ha : ∀ l, 0 ≤ a l) (haB : ∀ l, a l ≤ B) (hB : 0 ≤ B) (hr : ∀ i, 0 < r i)
    (ht : ∑ i, Projection.phi (r i) ≤ T) :
    (n : ℝ) * ∑ l, a l * ‖hat (fun i ↦ (x i : ℂ)) l‖ ^ 2 ≤
      (B + ((∑ l, a l) / n) * T + Real.sqrt (2 * T * ((∑ l, a l ^ 2) / n))) *
        ∑ i, x i ^ 2 / r i := by
  have hs : 0 ≤ (∑ l, a l ^ 2) / (n : ℝ) := by positivity
  have hv : 0 ≤ (∑ l, a l) / (n : ℝ) :=
    div_nonneg (sum_nonneg fun l _ ↦ ha l) (by positivity)
  rw [← site_kernel_form]
  exact (site_kernel_bounds ha haB hB).edge x r hB hs hv
    (fun i ↦ (site_kernel_diag a i).le) hr ht

/-- Angular alignment cost of the oriented edges of an error field. -/
def edgeCost (z : ZMod n → ℂ) : ℝ :=
  n * ∑ i, (‖1 + chord z 1 i‖ - (1 + chord z 1 i).re)

theorem edge_cost_bound (z : ZMod n → ℂ) (hr : ∀ i, 0 < ‖1 + chord z 1 i‖) :
    (n : ℝ) / 2 * (∑ i, (chord z 1 i).im ^ 2 / ‖1 + chord z 1 i‖) ≤ edgeCost z := by
  unfold edgeCost
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have he : (chord z 1 i).im ^ 2 / ‖1 + chord z 1 i‖ ≤
      2 * (‖1 + chord z 1 i‖ - (1 + chord z 1 i).re) := by
    rw [div_le_iff₀ (hr i)]
    have h := Complex.sq_norm (1 + chord z 1 i)
    rw [Complex.normSq_apply, Complex.add_im, Complex.one_im, zero_add] at h
    nlinarith only [h, sq_nonneg (‖1 + chord z 1 i‖ - (1 + chord z 1 i).re)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

def edgePrice (a : ZMod n → ℝ) (B T : ℝ) : ℝ :=
  B + ((∑ l, a l) / n) * T + Real.sqrt (2 * T * ((∑ l, a l ^ 2) / n))

theorem weighted_edge_cost (z : ZMod n → ℂ) {a : ZMod n → ℝ} {B T : ℝ}
    (ha : ∀ l, 0 ≤ a l) (haB : ∀ l, a l ≤ B) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hr : ∀ i, 0 < ‖1 + chord z 1 i‖)
    (ht : ∑ i, Projection.phi ‖1 + chord z 1 i‖ ≤ T) :
    (n : ℝ) ^ 2 / 2 * (∑ l, a l * ‖imHat (chord z 1) l‖ ^ 2) ≤
      edgePrice a B T * edgeCost z := by
  have hv : 0 ≤ (∑ l, a l) / (n : ℝ) :=
    div_nonneg (sum_nonneg fun l _ ↦ ha l) (by positivity)
  have hp : 0 ≤ edgePrice a B T := add_nonneg (add_nonneg hB (mul_nonneg hv hT))
    (Real.sqrt_nonneg _)
  have h := weighted_edge (fun i ↦ (chord z 1 i).im) (fun i ↦ ‖1 + chord z 1 i‖)
    ha haB hB hr ht
  apply le_trans _ (mul_le_mul_of_nonneg_left (edge_cost_bound z hr) hp)
  unfold imHat edgePrice
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

/-- The full weighted real-part inequality. The error configuration z has
real first coefficient. The radius on the diagonal is one, so those entries
make no contribution to any deviation or weighted chord sum. -/
theorem projection_weighted (z : ZMod n → ℂ) (hn : 6 ≤ n) (hm : (hat z 1).im = 0)
    {A B M T : ℝ} (hA : ∀ l : ZMod n, alpha n l.val ≤ A)
    (hB : ∀ l : ZMod n, J n l.val ≤ B)
    (hr : ∀ i, 0 < ‖1 + chord z 1 i‖)
    (ht : ∑ i, Projection.phi ‖1 + chord z 1 i‖ ≤ T)
    (hM : (∑ j, ∑ i, (‖1 + chord z j i‖ - 1) ^ 2) ≤ 2 * M) :
    imagEnergy z ≤
      (A + Real.sqrt (M * (2 * rowBound (fun l : ZMod n ↦ alpha n l.val)))) *
        ((∑ j, ∑ i, (chord z j i).re ^ 2 / max 1 ‖1 + chord z j i‖) / 2) +
      edgePrice (fun l : ZMod n ↦ J n l.val) B T * edgeCost z := by
  have hA₀ := (alpha_nonneg _ _).trans (hA 0)
  have hB₀ := (J_nonneg _ _).trans (hB 0)
  have hT := (sum_nonneg (s := univ) fun i _ ↦ Projection.phi_nonneg (hr i)).trans ht
  apply (projection z hn hm).trans
  exact add_le_add
    (weighted_chord z (fun j i ↦ ‖1 + chord z j i‖) interior_alpha
      (fun l ↦ alpha_nonneg _ _) hA hA₀ hM)
    (weighted_edge_cost z (a := fun l ↦ J n l.val) (fun l ↦ J_nonneg _ _) hB hB₀ hT hr ht)

end Erdos1045.Spectral
