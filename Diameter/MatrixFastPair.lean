module

public import Diameter.MatrixRatio

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

open Enclosure

theorem Holds.raw {a b : Ball} {x y s t : ℝ} (ha : Holds a s x) (hb : Holds b t y) :
    Holds (rawMul a b) (s*t) (x*y) := by
  rw [← mul_eq]
  exact ha.mul hb

namespace Fast

structure ComplexBox where
  x : Ball
  y : Ball

def ComplexBox.Covers (c : ComplexBox) (z : ℂ) : Prop :=
  Holds c.x scale z.re ∧ Holds c.y scale z.im

def ComplexBox.squared (c : ComplexBox) : Ball := rawMul c.x c.x + rawMul c.y c.y

def ComplexBox.inv (c : ComplexBox) : ComplexBox :=
  ⟨ratio c.x c.squared, ratio (-c.y) c.squared⟩

def ComplexBox.Safe (c : ComplexBox) : Prop := c.squared.r < c.squared.c

instance (c : ComplexBox) : Decidable c.Safe := by unfold ComplexBox.Safe; infer_instance

theorem ComplexBox.Covers.inv {c : ComplexBox} {z : ℂ} (hc : c.Covers z) (hs : c.Safe) :
    c.inv.Covers z⁻¹ := by
  have hd : Holds c.squared ((scale : ℝ) * scale) (Complex.normSq z) := by
    rw [Complex.normSq_apply]
    exact (hc.1.raw hc.1).add (hc.2.raw hc.2)
  rw [Covers, Complex.inv_re, Complex.inv_im]
  exact ⟨ratio_holds hc.1 hd hs, ratio_holds hc.2.neg hd hs⟩

variable {n : ℕ} {ι : Type*}

def chord (B : PairData n ι) (i j : Fin n) : ComplexBox :=
  ⟨quantize (B.z i).re - quantize (B.z j).re, quantize (B.z i).im - quantize (B.z j).im⟩

def Safe (B : PairData n ι) : Prop := ∀ i j, j < i → (chord B i j).Safe

instance (B : PairData n ι) : Decidable (Safe B) := by unfold Safe; infer_instance

def signed (i j p : Fin n) (a : Ball) : Ball :=
  if p = i then a else if p = j then -a else 0

theorem signed_holds {i j : Fin n} {a : Ball} {s x : ℝ}
    (hij : j < i) (p : Fin n) (ha : Holds a s x) :
    Holds (signed i j p a) s (sign i j p * x) := by
  by_cases h : p = i
  · subst p
    simpa [signed, sign, hij.ne'] using ha
  by_cases k : p = j
  · simpa [signed, sign, h, k, hij.ne] using ha.neg
  · simpa [signed, sign, h, k] using zero s

def component (a : ComplexBox) (l k : Ball) (b c : Bool) : Ball :=
  select b c
    (rawMul (rawMul (-l) a.x) a.x + rawMul (rawMul k a.y) a.y)
    (rawMul (rawMul (l+k) a.x) a.y)
    (rawMul (rawMul k a.x) a.x - rawMul (rawMul l a.y) a.y)

def logTerm (B : PairData n ι) (i j : Fin n) : FTable (Coord n) :=
  fun p q => signed i j p.1 (signed i j q.1
    (component (chord B i j).inv (quantize (B.L i j)) (quantize (B.K i j)) p.2 q.2))

variable {B : PairData n ι} {z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ}

theorem inverse (h : B.Holds z L K lam) (hs : Safe B) {i j : Fin n} (hij : j < i) :
    (chord B i j).inv.Covers (z i - z j)⁻¹ :=
  ComplexBox.Covers.inv
    ⟨(quantize_holds (h.z_mem i).1).sub (quantize_holds (h.z_mem j).1),
      (quantize_holds (h.z_mem i).2).sub (quantize_holds (h.z_mem j).2)⟩ (hs _ _ hij)

theorem valid_log (h : B.Holds z L K lam) (hs : Safe B) {i j : Fin n} (hij : j < i) :
    Valid (logTerm B i j) (logBlock z L K i j) := by
  obtain ⟨ha, hb⟩ := inverse h hs hij
  have hl := quantize_holds (h.L_mem i j hij)
  have hk := quantize_holds (h.K_mem i j hij)
  have hr := ((hl.neg.raw ha).raw ha).add ((hk.raw hb).raw hb)
  have hq := ((hl.add hk).raw ha).raw hb
  have ht := ((hk.raw ha).raw ha).sub ((hl.raw hb).raw hb)
  rintro ⟨p,b⟩ ⟨q,c⟩
  rw [logBlock, pair_apply, mul_assoc]
  apply signed_holds hij
  apply signed_holds hij
  cases b <;> cases c <;> first | exact hr | exact hq | exact ht

variable {m : ℕ} [NeZero m]

def hom (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) :
    FTable (Coord (2*m)) :=
  Sparse.pairSum Prod.fst (logTerm B) - Sparse.contacts B w

theorem valid_hom {B : PairData (2*m) (Fin (2*m))} {z : Fin (2*m) → ℂ}
    {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ}
    (h : B.Holds z L K lam) (hs : Safe B) (w : Fin (2*m) → Bool) :
    Valid (hom B w) (homMatrix z L K (Word.endpoints w) lam) := by
  apply Valid.sub
  · exact Sparse.valid_pairSum (fun _ _ hji => valid_log h hs hji)
      (fun _ _ _ _ _ hne => Sparse.pair_incident hne)
  · intro p q
    simp only [Finset.sum_apply]
    exact Sparse.holds_subset (fun i => valid_edge h _ i p q)
      (fun i hi => Sparse.edge_mem (Sparse.pair_incident hi).1)

end Fast

end Erdos1045.SecantMatrix.Fixed
