module

public import Diameter.AlgebraCanonical
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# A uniform degree bound

The stationary rows omit Z. Every other row is affine in Z. There are at
most D^s rows of the latter kind in s variables, regardless of the total
degree of the observable used in the readout.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Elimination

/-- Every T coefficient has degree at most d in Z. -/
def ZBound (p : Params) (d : ℕ) : Prop := ∀ k, (p.coeff k).natDegree ≤ d

namespace ZBound

variable {p q : Params} {d e : ℕ}

theorem mono (h : ZBound p d) (hde : d ≤ e) : ZBound p e :=
  fun k => (h k).trans hde

theorem zero (d : ℕ) : ZBound 0 d := by
  intro k
  simp

theorem one : ZBound 1 0 := by
  intro k
  rw [Polynomial.coeff_one]
  split <;> simp

theorem of_T : ZBound T 0 := by
  intro k
  rw [T, Polynomial.coeff_X]
  split <;> simp

theorem of_Z : ZBound Z 1 := by
  intro k
  rw [Z, Polynomial.coeff_C]
  split <;> simp

theorem rational (c : ℚ) : ZBound (liftCoeff c) 0 := by
  intro k
  rw [liftCoeff, RingHom.comp_apply, Polynomial.coeff_C]
  split <;> simp

theorem integer (c : ℤ) : ZBound c 0 := by
  rw [← map_intCast liftCoeff]
  exact rational _

theorem add (hp : ZBound p d) (hq : ZBound q d) : ZBound (p + q) d := by
  intro k
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hp k) (hq k))

theorem sub (hp : ZBound p d) (hq : ZBound q d) : ZBound (p - q) d := by
  intro k
  rw [Polynomial.coeff_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp k) (hq k))

theorem mul (hp : ZBound p d) (hq : ZBound q e) : ZBound (p * q) (d + e) := by
  intro k
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact Polynomial.natDegree_mul_le.trans (add_le_add (hp i.1) (hq i.2))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Params} (h : ∀ i ∈ s, ZBound (f i) d) :
    ZBound (∑ i ∈ s, f i) d := by
  intro k
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => h i hi k)

theorem prod {ι : Type*} {s : Finset ι} {f : ι → Params} {g : ι → ℕ}
    (h : ∀ i ∈ s, ZBound (f i) (g i)) :
    ZBound (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι Params} {b : ι → ℕ}
    (h : ∀ i j, ZBound (A i j) (b i)) : ZBound A.det (∑ i, b i) := by
  rw [Matrix.det_apply']
  apply sum
  intro π _
  have hπ : ZBound (∏ i, A (π i) i) (∑ i, b (π i)) :=
    prod (g := fun i => b (π i)) (fun i _ => h (π i) i)
  rw [Equiv.sum_comp π b] at hπ
  simpa only [zero_add] using (integer (Equiv.Perm.sign π)).mul hπ

end ZBound

open MvPolynomial

/-- Z-degree bound on each coefficient of a row. -/
def RowBound {σ : Type*} (r : MvPolynomial σ Params) (d : ℕ) : Prop :=
  ∀ m, ZBound (r.coeff m) d

namespace RowBound

variable {σ : Type*} {r s : MvPolynomial σ Params} {d e : ℕ}

theorem mono (h : RowBound r d) (hde : d ≤ e) : RowBound r e :=
  fun m => (h m).mono hde

theorem add (hr : RowBound r d) (hs : RowBound s d) : RowBound (r + s) d := by
  intro m
  change ZBound ((coeffAddMonoidHom m) (r + s)) d
  rw [map_add]
  exact (hr m).add (hs m)

theorem sub (hr : RowBound r d) (hs : RowBound s d) : RowBound (r - s) d := by
  intro m
  rw [coeff_sub]
  exact (hr m).sub (hs m)

theorem mul (hr : RowBound r d) (hs : RowBound s e) : RowBound (r * s) (d + e) := by
  classical
  intro m
  rw [coeff_mul]
  exact ZBound.sum fun i _ => (hr i.1).mul (hs i.2)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → MvPolynomial σ Params}
    (h : ∀ i ∈ t, RowBound (f i) d) : RowBound (∑ i ∈ t, f i) d := by
  intro m
  rw [coeff_sum]
  exact ZBound.sum fun i hi => h i hi m

theorem of_C {a : Params} (ha : ZBound a d) : RowBound (σ := σ) (C a) d := by
  classical
  intro m
  rw [coeff_C]
  split
  · exact ha
  · exact ZBound.zero _

theorem monicTerm (n : σ →₀ ℕ) : RowBound (monomial n 1) 0 := by
  classical
  intro m
  rw [coeff_monomial]
  split
  · exact ZBound.one
  · exact ZBound.zero _

theorem lifted (p : MvPolynomial σ ℚ) : RowBound (MvPolynomial.map liftCoeff p) 0 := by
  intro m
  rw [coeff_map]
  exact ZBound.rational _

theorem of_critical [DecidableEq σ] (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (i : σ) :
    RowBound (critical q v D i) 0 := by
  have ht : ZBound (T ^ 2) 0 := by rw [sq]; exact ZBound.of_T.mul ZBound.of_T
  have hi : ZBound (if v = i then T else 0) 0 := by
    split
    · exact ZBound.of_T
    · exact ZBound.zero _
  rw [critical, X_pow_eq_monomial]
  exact ((of_C ht).mul (monicTerm _)).add
    ((of_C (ZBound.one.sub ZBound.of_T)).mul ((lifted _).sub (of_C hi)))

theorem of_readout (p : MvPolynomial σ ℚ) : RowBound (readout p) 1 := by
  rw [readout]
  exact (of_C ((ZBound.of_T.mono (by decide : 0 ≤ 1)).sub ZBound.of_Z)).add
    (((of_C (ZBound.one.sub ZBound.of_T)).mul (lifted _)).mono (by decide))

theorem of_canonRow [DecidableEq σ] [Fintype σ] (q : σ → MvPolynomial σ ℚ)
    (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) (m : σ →₀ ℕ) :
    RowBound (canonRow q v D p m) (if ¬(eligible D m).Nonempty then 1 else 0) := by
  by_cases h : (eligible D m).Nonempty
  · rw [canonRow, ite_eq_left h, ite_eq_right (not_not.mpr h)]
    exact sum fun _ _ => (monicTerm _).mul (of_critical _ _ _ _)
  · rw [canonRow, ite_eq_right h, ite_eq_left h]
    exact (monicTerm _).mul (of_readout _)

end RowBound

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The readout rows embed in the D-by-...-by-D box of exponents. -/
lemma readout_count (N D : ℕ) :
    (∑ m : simplex σ N, if ¬(eligible D m.val).Nonempty then 1 else 0) ≤
      D ^ Fintype.card σ := by
  let S := {m : simplex σ N // ¬(eligible D m.val).Nonempty}
  have hlt (m : S) (i : σ) : m.val.val i < D :=
    lt_of_not_ge fun hi => m.property ⟨i, mem_eligible.mpr hi⟩
  let f : S → (σ → Fin D) := fun m i => ⟨m.val.val i, hlt m i⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun he i)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_fin] at h
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
  exact h

theorem canonDet_zBound (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    ZBound (canonDet q v D p) (D ^ Fintype.card σ) := by
  apply ZBound.mono _ (readout_count (σ := σ) (truncation D p) D)
  apply ZBound.det
  intro m k
  exact RowBound.of_canonRow q v D p m.val k.val

/-- The bound does not depend on the degree of p. -/
theorem recoveryPoly_degree (g : MvPolynomial σ ℚ) (v : σ) (p : MvPolynomial σ ℚ) :
    (recoveryPoly g v p).natDegree ≤ exponent g ^ Fintype.card σ :=
  canonDet_zBound (gradient g) v (exponent g) p _

end Erdos1045.Elimination
