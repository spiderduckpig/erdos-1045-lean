module

public import Diameter.MatrixFixedBorder

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Sparse

variable {n : ℕ} {ι : Type*}

def incident (u v i j : Fin n) : Prop := (u = i ∨ u = j) ∧ (v = i ∨ v = j)

/-- Only one unordered pair can contribute at distinct sites. At one
site, sum the incident edges on either side of the diagonal. -/
def pairs (u v : Fin n) (f : Fin n → Fin n → Ball) : Ball :=
  if u = v then
    sum (Finset.Iio u) (f u) + sum (Finset.Ioi u) (fun i => f i u)
  else f (max u v) (min u v)

theorem diagonal_sum (u : Fin n) (g : Fin n → Fin n → ℝ)
    (hs : ∀ i j, j < i → g i j ≠ 0 → incident u u i j) :
    (∑ i, ∑ j ∈ Finset.Iio i, g i j) =
      (∑ j ∈ Finset.Iio u, g u j) + ∑ i ∈ Finset.Ioi u, g i u := by
  have he : ∀ i : Fin n, (∑ j ∈ Finset.Iio i, g i j) =
      (if i = u then ∑ j ∈ Finset.Iio u, g u j else 0) +
      (if u < i then g i u else 0) := by
    intro i
    by_cases hi : i = u
    · subst i
      simp only [ite_eq_left, lt_self_iff_false, ite_false, add_zero]
    rw [ite_eq_right hi, zero_add]
    split
    · next h =>
      refine Finset.sum_eq_single u ?_ ?_
      · intro j hj hju
        by_contra hne
        exact (hs i j (Finset.mem_Iio.mp hj) hne).1.elim (Ne.symm hi) (Ne.symm hju)
      · exact fun h' => (h' (Finset.mem_Iio.mpr h)).elim
    · next h =>
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Iio.mp hj
      by_contra hne
      rcases (hs i j hj' hne).1 with hu | hu
      · exact hi hu.symm
      · exact h (hu.symm ▸ hj')
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  congr 1
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext i
    simp
  · intro i _
    rfl

theorem offdiag_sum {u v : Fin n} (huv : u ≠ v) (g : Fin n → Fin n → ℝ)
    (hs : ∀ i j, j < i → g i j ≠ 0 → incident u v i j) :
    (∑ i, ∑ j ∈ Finset.Iio i, g i j) = g (max u v) (min u v) := by
  have he : ∀ i j, j < i → g i j ≠ 0 → max u v = i ∧ min u v = j := by
    intro i j hji hne
    rcases hs i j hji hne with ⟨h | h, k | k⟩
    · exact (huv (h.trans k.symm)).elim
    · rw [h, k, max_eq_left hji.le, min_eq_right hji.le]
      exact ⟨rfl, rfl⟩
    · rw [h, k, max_eq_right hji.le, min_eq_left hji.le]
      exact ⟨rfl, rfl⟩
    · exact (huv (h.trans k.symm)).elim
  have hlt : min u v < max u v := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _))
  rw [Finset.sum_eq_single (max u v)]
  · refine Finset.sum_eq_single (min u v) ?_ ?_
    · intro j hj hne
      by_contra hg
      exact hne (he _ _ (Finset.mem_Iio.mp hj) hg).2.symm
    · exact fun h => (h (Finset.mem_Iio.mpr hlt)).elim
  · intro i _ hne
    refine Finset.sum_eq_zero fun j hj => ?_
    by_contra hg
    exact hne (he _ _ (Finset.mem_Iio.mp hj) hg).1.symm
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem holds_pairs {u v : Fin n} {f : Fin n → Fin n → Ball}
    {g : Fin n → Fin n → ℝ} {s : ℝ}
    (h : ∀ i j, j < i → Holds (f i j) s (g i j))
    (hs : ∀ i j, j < i → g i j ≠ 0 → incident u v i j) :
    Holds (pairs u v f) s (∑ i, ∑ j ∈ Finset.Iio i, g i j) := by
  rw [pairs]
  split
  · next he =>
    subst v
    rw [diagonal_sum _ _ hs]
    exact (holds_sum (fun j hj => h _ _ (Finset.mem_Iio.mp hj))).add
      (holds_sum (fun i hi => h _ _ (Finset.mem_Ioi.mp hi)))
  · next he =>
    rw [offdiag_sum he _ hs]
    apply h
    rcases lt_or_gt_of_ne he with h' | h'
    · exact lt_of_le_of_lt (min_le_left _ _) (h'.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h'.trans_le (le_max_left _ _))

def pairSum (idx : ι → Fin n) (F : Fin n → Fin n → FTable ι) : FTable ι :=
  fun p q => pairs (idx p) (idx q) (fun i j => F i j p q)

theorem valid_pairSum {idx : ι → Fin n} {F : Fin n → Fin n → FTable ι}
    {A : Fin n → Fin n → Mat ι}
    (h : ∀ i j, j < i → Valid (F i j) (A i j))
    (hs : ∀ i j, j < i → ∀ p q, A i j p q ≠ 0 → incident (idx p) (idx q) i j) :
    Valid (pairSum idx F) (∑ i, ∑ j ∈ Finset.Iio i, A i j) := by
  intro p q
  simp only [Finset.sum_apply]
  exact holds_pairs (fun i j hji => h i j hji p q) (fun i j hji => hs i j hji p q)

theorem pair_incident {i j : Fin n} {r q t : ℝ} {p a : Coord n}
    (h : pair i j r q t p a ≠ 0) : incident p.1 a.1 i j := by
  rcases p with ⟨p,b⟩
  rcases a with ⟨a,c⟩
  rw [pair_apply] at h
  change (p = i ∨ p = j) ∧ (a = i ∨ a = j)
  constructor
  · by_contra! hp
    exact h (by simp [sign, hp.1, hp.2])
  · by_contra! ha
    exact h (by simp [sign, ha.1, ha.2])

end Erdos1045.SecantMatrix.Fixed.Sparse
