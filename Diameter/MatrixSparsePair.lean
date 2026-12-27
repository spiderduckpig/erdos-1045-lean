module

public import Diameter.MatrixSparseSum
public import Diameter.Word

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Sparse

open Enclosure

variable {ι : Type*} [Fintype ι] {n m : ℕ} [NeZero m]

theorem holds_subset {s : ℝ} {t : Finset ι} {f : ι → Ball} {g : ι → ℝ}
    (hf : ∀ i, Holds (f i) s (g i)) (ht : ∀ i, g i ≠ 0 → i ∈ t) :
    Holds (sum t f) s (∑ i, g i) := by
  rw [← Finset.sum_subset (Finset.subset_univ t) (fun i _ hi => by
    by_contra h
    exact hi (ht i h))]
  exact holds_sum (fun i _ => hf i)

def edges (u : Fin (2*m)) : Finset (Fin (2*m)) :=
  {u, u + Word.half m, u - 1, u + Word.half m - 1}

theorem edge_mem {w : Fin (2*m) → Bool} {i u : Fin (2*m)}
    (h : u = (Word.endpoints w i).1 ∨ u = (Word.endpoints w i).2) : i ∈ edges u := by
  rw [Word.endpoints] at h
  split at h
  · rcases h with rfl | rfl <;> simp [edges]
  · rw [Word.crossing] at h
    split at h <;> rcases h with rfl | rfl <;>
      simp [edges, Word.add_half_twice, add_right_comm _ (1 : Fin (2*m)) (Word.half m)]

def contacts (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) :
    FTable (Coord (2*m)) :=
  fun p q => sum (edges p.1) (fun i => edgeFixed B (Word.endpoints w) i p q)

def hom (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) :
    FTable (Coord (2*m)) :=
  pairSum Prod.fst (logFixed B) - contacts B w

variable {B : PairData (2*m) (Fin (2*m))} {z : Fin (2*m) → ℂ}
    {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ}

theorem valid_hom (h : B.Holds z L K lam) (w : Fin (2*m) → Bool) :
    Valid (hom B w) (homMatrix z L K (Word.endpoints w) lam) := by
  apply Valid.sub
  · exact valid_pairSum (fun _ _ hji => valid_log h hji)
      (fun _ _ _ _ _ hne => pair_incident hne)
  · intro p q
    simp only [Finset.sum_apply]
    exact holds_subset (fun i => valid_edge h _ i p q) (fun i hi => edge_mem (pair_incident hi).1)

theorem diff_zero {i j : Fin n} {p : Coord n} (b : Bool) (hi : p.1 ≠ i) (hj : p.1 ≠ j) :
    diff i j b p = 0 := by
  have hi' : p ≠ (i,b) := fun h => hi (congrArg Prod.fst h)
  have hj' : p ≠ (j,b) := fun h => hj (congrArg Prod.fst h)
  simp only [diff, Pi.sub_apply, axis, ite_eq_right hi', ite_eq_right hj', sub_zero]

def linearHalf (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool)
    (p : Coord (2*m)) : Ball :=
  pairs p.1 p.1 (fun i j => promote ((B.secantRow i j p).scale (1/2))) -
    sum (edges p.1) (fun i => promote ((B.edgeRow (Word.endpoints w) i p).scale (1/2)))

theorem linearHalf_holds (h : B.Holds z L K lam) (w : Fin (2*m) → Bool) (p : Coord (2*m)) :
    Holds (linearHalf B w p) degreeThree (linearRow z (Word.endpoints w) lam p / 2) := by
  have hdiv {κ : Type} (t : Finset κ) (f : κ → ℝ) :
      (∑ i ∈ t, f i) / 2 = ∑ i ∈ t, f i / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [linearRow, Pi.sub_apply, Finset.sum_apply, sub_div, hdiv]
  apply Holds.sub
  · refine holds_pairs (fun i j hji => promote_holds (holds_half (h.secantRow hji p))) ?_
    intro i j _ hne
    have hm : p.1 = i ∨ p.1 = j := by
      by_contra! hn
      exact hne (by simp [logRow, diff_zero _ hn.1 hn.2])
    exact ⟨hm, hm⟩
  · refine holds_subset (fun i => promote_holds (holds_half (h.edgeRow (Word.endpoints w) i p))) ?_
    intro i hne
    apply edge_mem (w := w)
    by_contra! hn
    exact hne (by simp [contactRow, diff_zero _ hn.1 hn.2])

def poly (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) (gap : QI) :
    FTable (Option (Coord (2*m)))
  | none, none => promote (gap - B.contact (Word.endpoints w))
  | some i, none => linearHalf B w i
  | none, some j => linearHalf B w j
  | some i, some j => hom B w i j

theorem valid_poly (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam)
    {gap : QI} {t : ℝ} (hg : gap.Holds (Real.log (Δ z) - t)) :
    Valid (poly B w gap) (polyMatrix z L K (Word.endpoints w) lam t) := by
  rintro (_ | i) (_ | j)
  · exact promote_holds (hg.sub (hB.contact _))
  · exact linearHalf_holds hB w j
  · exact linearHalf_holds hB w i
  · exact valid_hom hB w i j

end Erdos1045.SecantMatrix.Fixed.Sparse
