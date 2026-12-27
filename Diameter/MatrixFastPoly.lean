module

public import Diameter.MatrixFastPair

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Fast

open Enclosure

variable {m n : ℕ} {ι : Type*}

def raiseScale (a : Ball) : Ball := rawMul (rawMul one one) a

theorem raiseScale_holds {a : Ball} {x : ℝ} (ha : Holds a scale x) :
    Holds (raiseScale a) degreeThree x := by
  simpa only [raiseScale, degreeThree, one_mul] using (one_holds.raw one_holds).raw ha

def logHalf (B : PairData n ι) (i j : Fin n) (p : Coord n) : Ball :=
  let c := (chord B i j).inv
  signed i j p.1 (raiseScale (if p.2 then -c.y else c.x))

theorem logHalf_holds {B : PairData n ι} {z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ}
    (h : B.Holds z L K lam) (hs : Safe B) {i j : Fin n} (hij : j < i)
    (p : Coord n) : Holds (logHalf B i j p) degreeThree (logRow z i j p / 2) := by
  obtain ⟨hx, hy⟩ := inverse h hs hij
  rcases p with ⟨p,b⟩
  cases b
  · have he : logRow z i j (p,false) / 2 = sign i j p * ((z i - z j)⁻¹).re := by
      simp [logRow, diff, axis, sign]
      ring
    rw [he]
    exact signed_holds hij p (raiseScale_holds hx)
  · have he : logRow z i j (p,true) / 2 = sign i j p * (-((z i - z j)⁻¹).im) := by
      simp [logRow, diff, axis, sign]
      ring
    rw [he]
    exact signed_holds hij p (raiseScale_holds hy.neg)

variable [NeZero m] {B : PairData (2*m) (Fin (2*m))} {z : Fin (2*m) → ℂ}
    {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ}

def linearHalf (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool)
    (p : Coord (2*m)) : Ball :=
  Sparse.pairs p.1 p.1 (fun i j => logHalf B i j p) -
    sum (Sparse.edges p.1) (fun i => promote ((B.edgeRow (Word.endpoints w) i p).scale (1/2)))

theorem linearHalf_holds (h : B.Holds z L K lam) (hs : Safe B)
    (w : Fin (2*m) → Bool) (p : Coord (2*m)) :
    Holds (linearHalf B w p) degreeThree (linearRow z (Word.endpoints w) lam p / 2) := by
  have hdiv {κ : Type} (t : Finset κ) (f : κ → ℝ) :
      (∑ i ∈ t, f i) / 2 = ∑ i ∈ t, f i / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [linearRow, Pi.sub_apply, Finset.sum_apply, sub_div, hdiv]
  apply Holds.sub
  · refine Sparse.holds_pairs (fun i j hji => logHalf_holds h hs hji p) ?_
    intro i j _ hne
    have hm : p.1 = i ∨ p.1 = j := by
      by_contra! hn
      exact hne (by simp [logRow, Sparse.diff_zero _ hn.1 hn.2])
    exact ⟨hm, hm⟩
  · refine Sparse.holds_subset
      (fun i => promote_holds (holds_half (h.edgeRow (Word.endpoints w) i p))) ?_
    intro i hne
    apply Sparse.edge_mem (w := w)
    by_contra! hn
    exact hne (by simp [contactRow, Sparse.diff_zero _ hn.1 hn.2])

def poly (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) (gap : QI) :
    FTable (Option (Coord (2*m)))
  | none, none => promote (gap - B.contact (Word.endpoints w))
  | some i, none => linearHalf B w i
  | none, some j => linearHalf B w j
  | some i, some j => hom B w i j

theorem valid_poly (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam) (hs : Safe B)
    {gap : QI} {t : ℝ} (hg : gap.Holds (Real.log (Δ z) - t)) :
    Valid (poly B w gap) (polyMatrix z L K (Word.endpoints w) lam t) := by
  rintro (_ | i) (_ | j)
  · exact promote_holds (hg.sub (hB.contact _))
  · exact linearHalf_holds hB hs w j
  · exact linearHalf_holds hB hs w i
  · exact valid_hom hB hs w i j

end Erdos1045.SecantMatrix.Fixed.Fast
