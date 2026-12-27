module

public import Diameter.MatrixReuseCheck
public import Diameter.IntervalPair

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Digits

open Enclosure Secant.Price Fast

/-- Ticks for the reference coordinates and the logarithmic prices. -/
structure Input (n : ℕ) where
  z : Fin n → Tick
  l : Fin n → Fin n → ℤ
  k : Fin n → Fin n → ℤ

variable {m n : ℕ} {A : Input n} {z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ}

def Input.Safe (B : Input n) : Prop :=
  ∀ i j, j < i → LogPair.Safe (B.z i - B.z j) (B.l i j) (B.k i j)

instance (B : Input n) : Decidable B.Safe := by unfold Input.Safe; infer_instance

def Input.entry (B : Input n) (i j : Fin n) : LogPair.Coeff :=
  LogPair.record (B.z i - B.z j) (B.l i j) (B.k i j)

def Input.Covers (B : Input n) (v : Fin n → ℂ) (l k : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, j < i → (B.entry i j).Covers (v i - v j) (l i j) (k i j)

theorem covers (hs : A.Safe) (hz : ∀ i, (A.z i).Near (10000000000000000000 * z i) 1)
    (hl : ∀ i j, L i j = (A.l i j : ℝ) / 1000000000000000)
    (hk : ∀ i j, K i j = (A.k i j : ℝ) / 1000000000000000) :
    A.Covers z L K := by
  intro i j hij
  rw [hl, hk]
  exact LogPair.sound (by rw [mul_sub]; exact (hz i).sub (hz j)) (hs i j hij)

def enlarge (a : ℤ) : Ball := ⟨10^53 * a, 10^53⟩

theorem enlarge_holds {a : ℤ} {x : ℝ} (h : LogPair.Near a x) :
    Holds (enlarge a) degreeThree x := by
  unfold LogPair.Near at h
  have hp : (0 : ℝ) ≤ 10^53 := by norm_num
  have he := mul_le_mul_of_nonneg_left h hp
  rw [← abs_of_nonneg hp, ← abs_mul] at he
  rw [abs_of_nonneg hp, mul_one, mul_sub, ← mul_assoc] at he
  norm_num [Holds, enlarge, degreeThree, scale] at he ⊢
  exact he

def logTerm (B : Input n) (i j : Fin n) : FTable (Coord n) :=
  fun p q =>
    let a := B.entry i j
    signed i j p.1 (signed i j q.1 (enlarge (select p.2 q.2 a.r a.q a.t)))

theorem valid_log (hs : A.Covers z L K) {i j : Fin n} (hij : j < i) :
    Valid (logTerm A i j) (logBlock z L K i j) := by
  have hc := hs i j hij
  rintro ⟨p,b⟩ ⟨q,c⟩
  rw [logBlock, pair_apply, mul_assoc]
  apply signed_holds hij
  apply signed_holds hij
  cases b <;> cases c <;>
    first | exact enlarge_holds hc.r | exact enlarge_holds hc.q | exact enlarge_holds hc.t

def logHalf (B : Input n) (i j : Fin n) (p : Coord n) : Ball :=
  let a := B.entry i j
  signed i j p.1 (enlarge (if p.2 then a.dy else a.dx))

theorem logHalf_holds (hs : A.Covers z L K) {i j : Fin n} (hij : j < i)
    (p : Coord n) : Holds (logHalf A i j p) degreeThree (logRow z i j p / 2) := by
  have hc := hs i j hij
  rcases p with ⟨p,b⟩
  cases b
  · have he : logRow z i j (p,false) / 2 = sign i j p * ((z i - z j)⁻¹).re := by
      simp [logRow, diff, axis, sign]
      ring
    rw [he]
    exact signed_holds hij p (enlarge_holds hc.dx)
  · have he : logRow z i j (p,true) / 2 = sign i j p * (-((z i - z j)⁻¹).im) := by
      simp [logRow, diff, axis, sign]
      ring
    rw [he]
    exact signed_holds hij p (enlarge_holds hc.dy)

def hom [NeZero m] (A : Input (2*m)) (B : PairData (2*m) (Fin (2*m)))
    (w : Fin (2*m) → Bool) : FTable (Coord (2*m)) :=
  Sparse.pairSum Prod.fst (logTerm A) - Sparse.contacts B w

theorem valid_hom [NeZero m] {A : Input (2*m)} {B : PairData (2*m) (Fin (2*m))}
    {z : Fin (2*m) → ℂ} {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ}
    (h : B.Holds z L K lam) (hs : A.Covers z L K) (w : Fin (2*m) → Bool) :
    Valid (hom A B w) (homMatrix z L K (Word.endpoints w) lam) := by
  apply Valid.sub
  · exact Sparse.valid_pairSum (fun _ _ hji => valid_log hs hji)
      (fun _ _ _ _ _ hne => Sparse.pair_incident hne)
  · intro p q
    simp only [Finset.sum_apply]
    exact Sparse.holds_subset (fun i => valid_edge h _ i p q)
      (fun i hi => Sparse.edge_mem (Sparse.pair_incident hi).1)

variable [NeZero m] {A : Input (2*m)} {B : PairData (2*m) (Fin (2*m))} {z : Fin (2*m) → ℂ}
    {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ}

def linearHalf (A : Input (2*m)) (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool)
    (p : Coord (2*m)) : Ball :=
  Sparse.pairs p.1 p.1 (fun i j => logHalf A i j p) -
    sum (Sparse.edges p.1) (fun i => promote ((B.edgeRow (Word.endpoints w) i p).scale (1/2)))

theorem linearHalf_holds (h : B.Holds z L K lam) (hs : A.Covers z L K)
    (w : Fin (2*m) → Bool) (p : Coord (2*m)) :
    Holds (linearHalf A B w p) degreeThree (linearRow z (Word.endpoints w) lam p / 2) := by
  have hdiv {κ : Type} (t : Finset κ) (f : κ → ℝ) :
      (∑ i ∈ t, f i) / 2 = ∑ i ∈ t, f i / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [linearRow, Pi.sub_apply, Finset.sum_apply, sub_div, hdiv]
  apply Holds.sub
  · refine Sparse.holds_pairs (fun i j hji => logHalf_holds hs hji p) ?_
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

def poly (A : Input (2*m)) (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) (gap : QI) :
    FTable (Option (Coord (2*m)))
  | none, none => promote (gap - B.contact (Word.endpoints w))
  | some i, none => linearHalf A B w i
  | none, some j => linearHalf A B w j
  | some i, some j => hom A B w i j

theorem valid_poly (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam) (hs : A.Covers z L K)
    {gap : QI} {t : ℝ} (hg : gap.Holds (Real.log (Δ z) - t)) :
    Valid (poly A B w gap) (polyMatrix z L K (Word.endpoints w) lam t) := by
  rintro (_ | i) (_ | j)
  · exact promote_holds (hg.sub (hB.contact _))
  · exact linearHalf_holds hB hs w j
  · exact linearHalf_holds hB hs w i
  · exact valid_hom hB hs w i j

end Erdos1045.SecantMatrix.Fixed.Digits
