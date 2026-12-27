module

public import Diameter.ConvexFour
public import Mathlib.Data.Finset.DenselyOrdered
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset

variable {ι : Type*} [Fintype ι]

/-- Weighted Laplacian applied to a voltage. -/
def voltageLoad (K : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, K i k * (f i - f k)

variable [LinearOrder ι]

/-- Strict separation of the two sides of each pair of rows. -/
structure VoltageKernel (K : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  pos : ∀ ⦃i j⦄, i ≠ j → 0 < K i j
  separate : ∀ ⦃a i j b⦄, a < i → i < j → j < b →
    K i b * K j a < K i a * K j b

namespace VoltageKernel

variable {K : ι → ι → ℝ}

theorem scale (h : VoltageKernel K) {i j : ι} (hij : i < j) :
    ∃ c : ℝ, 0 < c ∧ (∀ a < i, c * K j a < K i a) ∧
      (∀ b > j, K i b < c * K j b) := by
  classical
  let r := fun k => K i k / K j k
  let L := insert 0 ((univ.filter fun b => j < b).image r)
  let R := (univ.filter fun a => a < i).image r
  have hsep : ∀ x ∈ L, ∀ y ∈ R, x < y := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have hai := (mem_filter.mp ha).2
    have hja := h.pos (hai.trans hij).ne'
    rcases mem_insert.mp hx with rfl | hx
    · exact div_pos (h.pos hai.ne') hja
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    have hjb := (mem_filter.mp hb).2
    exact (div_lt_div_iff₀ (h.pos hjb.ne) hja).mpr (h.separate hai hij hjb)
  obtain ⟨c, hcL, hcR⟩ := Finset.exists_between' L R hsep
  refine ⟨c, hcL 0 (mem_insert_self ..), ?_, ?_⟩
  · intro a ha
    exact (lt_div_iff₀ (h.pos (ha.trans hij).ne')).mp
      (hcR _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, ha⟩)))
  · intro b hb
    exact (div_lt_iff₀ (h.pos hb.ne)).mp (hcL _
      (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ b, hb⟩))))

omit [Fintype ι] in
private theorem row_cmp (h : VoltageKernel K) {f : ι → ℝ} {i j : ι}
    (hle : f i ≤ f j)
    (hmax : ∀ a b : ι, a < b → f b - f a ≤ f j - f i)
    {c : ℝ} (hc : 0 < c) (hL : ∀ a < i, c * K j a < K i a)
    (hR : ∀ b > j, K i b < c * K j b) (k : ι) :
    K i k * (f i - f k) ≤ c * K j k * (f j - f k) ∧
      (f k ≠ f i → K i k * (f i - f k) < c * K j k * (f j - f k)) := by
  have hp := mul_nonneg hc.le (h.nonneg j k)
  have hw := mul_le_mul_of_nonneg_left (sub_le_sub hle (le_refl (f k))) hp
  rcases lt_trichotomy (f k) (f i) with hk | hk | hk
  · have hjk : j < k := by
      rcases lt_trichotomy j k with ht | ht | ht
      · exact ht
      · subst k; exact (hk.not_ge hle).elim
      · linarith only [hmax k j ht, hk]
    have hl := (mul_lt_mul_of_pos_right (hR k hjk) (sub_pos.mpr hk)).trans_le hw
    exact ⟨hl.le, fun _ => hl⟩
  · constructor
    · rw [hk, sub_self, mul_zero]
      exact mul_nonneg hp (sub_nonneg.mpr hle)
    · exact fun hn => (hn hk).elim
  · have hl : K i k * (f i - f k) < c * K j k * (f j - f k) := by
      rcases le_or_gt (f k) (f j) with hj | hj
      · exact (mul_neg_of_pos_of_neg (h.pos (ne_of_apply_ne f hk.ne))
          (sub_neg.mpr hk)).trans_le (mul_nonneg hp (sub_nonneg.mpr hj))
      have hki : k < i := by
        rcases lt_trichotomy k i with ht | ht | ht
        · exact ht
        · subst k; exact (lt_irrefl _ hk).elim
        · linarith only [hmax i k ht, hj]
      exact (mul_lt_mul_of_neg_right (hL k hki) (sub_neg.mpr hk)).trans_le hw
    exact ⟨hl.le, fun _ => hl⟩

/-- A largest nonnegative rise is incompatible with current entering only at
the first site and leaving only at the last. This also excludes plateaux. -/
theorem strictAnti (h : VoltageKernel K) {f : ι → ℝ}
    (hnc : ∃ a b, f a ≠ f b)
    (hload : ∀ ⦃i j : ι⦄, i < j → 0 ≤ voltageLoad K f i ∧ voltageLoad K f j ≤ 0) :
    StrictAnti f := by
  classical
  intro a b hab
  by_contra! hle
  let s := univ.filter (fun p : ι × ι => p.1 < p.2)
  have hmem (x y : ι) (hxy : x < y) : (x,y) ∈ s := mem_filter.mpr ⟨mem_univ _, hxy⟩
  obtain ⟨⟨i,j⟩, hij, hm⟩ := exists_max_image s (fun p => f p.2 - f p.1)
    ⟨(a,b), hmem a b hab⟩
  have hij' : i < j := (mem_filter.mp hij).2
  have hmax (x y : ι) (hxy : x < y) : f y - f x ≤ f j - f i := hm _ (hmem x y hxy)
  have hle' : f i ≤ f j := by linarith only [hle, hmax a b hab]
  obtain ⟨c, hc, hL, hR⟩ := h.scale hij'
  have hcmp := h.row_cmp hle' hmax hc hL hR
  have hw : ∃ k, f k ≠ f i := by
    by_contra! he
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((he x).trans (he y).symm)
  obtain ⟨k, hk⟩ := hw
  have ht : voltageLoad K f i < c * voltageLoad K f j := by
    simp only [voltageLoad, mul_sum, ← mul_assoc]
    exact sum_lt_sum (fun x _ => (hcmp x).1) ⟨k, mem_univ k, (hcmp k).2 hk⟩
  exact ht.not_ge ((mul_nonpos_of_nonneg_of_nonpos hc.le (hload hij').2).trans (hload hij').1)

end VoltageKernel

variable {n : ℕ} {z : Fin n → ℂ}

/-- Inverse square chord kernel, with zero on the diagonal. -/
def inverseSquare (z : Fin n → ℂ) (i j : Fin n) : ℝ := (‖z i - z j‖ ^ 2)⁻¹

theorem inverseSquare_symm (z : Fin n → ℂ) (i j : Fin n) :
    inverseSquare z i j = inverseSquare z j i := by
  unfold inverseSquare
  rw [norm_sub_rev]

theorem inverseSquare_pos (hi : Function.Injective z) {i j : Fin n} (h : i ≠ j) :
    0 < inverseSquare z i j :=
  inv_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne h))) 2)

theorem BoundaryOrder.inverseSquare_kernel (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) :
    VoltageKernel (inverseSquare z) := by
  refine ⟨fun i j => inv_nonneg.mpr (sq_nonneg _), fun _ _ => inverseSquare_pos hi, ?_⟩
  intro a i j b hai hij hjb
  rw [inverseSquare_symm z j a, inverseSquare_symm z i a, mul_comm (inverseSquare z i b)]
  simp only [inverseSquare, ← mul_inv]
  have hd {i j : Fin n} (h : i < j) : 0 < ‖z i - z j‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne h.ne))) 2
  apply (inv_lt_inv₀ (mul_pos (hd (hai.trans hij)) (hd (hij.trans hjb)))
    (mul_pos (hd hai) (hd hjb))).mpr
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_lt
    (ho.four_point_sq hf hp hai hij hjb)

theorem BoundaryOrder.rotate (ho : BoundaryOrder z) (o : Fin n) :
    BoundaryOrder (fun i => z (o + i)) := by
  intro i j k hij hjk
  apply ho.of_cyclic
  simp only [Fin.lt_def, Fin.val_add_eq_ite]
  split_ifs <;> omega

theorem voltageLoad_comp {α : Type*} [Fintype α]
    (K : α → α → ℝ) (f : α → ℝ) (σ : Equiv.Perm α) (i : α) :
    voltageLoad (fun i j => K (σ i) (σ j)) (f ∘ σ) i = voltageLoad K f (σ i) :=
  Equiv.sum_comp σ (fun j => K (σ i) j * (f (σ i) - f j))

variable [NeZero n]

/-- Current entering at `i` and leaving at its predecessor. -/
def unitLoad (i j : Fin n) : ℝ :=
  (if j = i then 1 else 0) - (if j = i - 1 then 1 else 0)

private theorem voltage_rotate_strictAnti (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    (hn : 2 ≤ n) {i : Fin n} {f : Fin n → ℝ}
    (he : ∀ k, voltageLoad (inverseSquare z) f k = unitLoad i k) :
    StrictAnti (fun a => f (i + a)) := by
  let σ := Equiv.addLeft i
  have hs : BoundaryOrder (z ∘ σ) := ho.rotate i
  have hf' : Feasible (z ∘ σ) := fun a b => hf _ _
  have hp' (a : Fin n) : ∃ b, ‖(z ∘ σ) a - (z ∘ σ) b‖ = 2 := by
    obtain ⟨j,hj⟩ := hp (σ a)
    exact ⟨σ.symm j, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj⟩
  have hk := hs.inverseSquare_kernel hf' (hi.comp σ.injective) hp'
  have htop : (-1 : Fin n).val = n - 1 := by
    cases n with
    | zero => omega
    | succ n => exact Fin.coe_neg_one
  have hload (a : Fin n) :
      voltageLoad (inverseSquare (z ∘ σ)) (f ∘ σ) a =
        (if a = 0 then 1 else 0) - (if a = -1 then 1 else 0) := by
    change voltageLoad (fun x y => inverseSquare z (σ x) (σ y)) (f ∘ σ) a = _
    rw [voltageLoad_comp, he, unitLoad]
    have h1 : σ a = i ↔ a = 0 := by change i + a = i ↔ _; simp
    have h2 : σ a = i - 1 ↔ a = -1 := by change i + a = i - 1 ↔ _; rw [sub_eq_add_neg]; simp
    simp only [h1, h2]
  change StrictAnti (f ∘ σ)
  apply hk.strictAnti
  · by_contra! h
    have he0 := hload 0
    have h0 : (0 : Fin n) ≠ -1 := by intro he'; have hv := congrArg Fin.val he'; simp only [Fin.val_zero] at hv; omega
    have he' : voltageLoad (inverseSquare (z ∘ σ)) (f ∘ σ) 0 = 0 := by
      apply sum_eq_zero
      intro k _
      rw [h 0 k, sub_self, mul_zero]
    simp [he', h0] at he0
  intro a b hab
  have ha : a ≠ -1 := by intro h; subst a; omega
  have hb : b ≠ 0 := by intro h; subst b; exact (not_lt_of_ge (Fin.zero_le a)) hab
  rw [hload, hload, ite_eq_right ha, ite_eq_right hb]
  split_ifs <;> norm_num

/-- Every voltage drop other than the charged one has strictly negative sign. -/
theorem BoundaryOrder.voltage_drop (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    (hn : 2 ≤ n) {i : Fin n} {f : Fin n → ℝ}
    (he : ∀ k, voltageLoad (inverseSquare z) f k = unitLoad i k)
    {j : Fin n} (hne : j ≠ i) :
    f j - f (j - 1) < 0 := by
  have ht := voltage_rotate_strictAnti ho hf hi hp hn he
  have hlt : j - i - 1 < j - i := by
    have hne' : j - i ≠ 0 := sub_ne_zero.mpr hne
    have hv : (j - i).val ≠ 0 := fun h => hne' (Fin.ext h)
    rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hne']
    omega
  have h := ht hlt
  change f (i + (j - i)) < f (i + (j - i - 1)) at h
  rw [add_sub_cancel, ← add_sub_assoc, add_sub_cancel] at h
  exact sub_neg.mpr h

end Erdos1045
