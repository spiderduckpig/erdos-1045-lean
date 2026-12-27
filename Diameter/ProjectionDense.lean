module

public import Diameter.ProjectionCached
public import Diameter.ProjectionFrameBounds
import Diameter.BuildAfterMatrixRoot34Gram

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Direct

open Enclosure Sparse

variable {m : ℕ} [NeZero m]

def away (u v : Fin m) : Prop := ¬(u = v ∨ u = v-1 ∨ u-1 = v)

instance (u v : Fin m) : Decidable (away u v) := by unfold away; infer_instance

def distance (u v : Fin m) := if u < v then v.val - u.val else u.val - v.val

theorem lapCached_away (a : ℕ) (c : QI) {u v : Fin m} (h : away u v) :
    lapCached a c u v = -intWeight a c (distance u v) := by
  rw [lapCached,ite_eq_right (show u ≠ v from fun he => h (Or.inl he)),distance]
  split <;> rfl

def axisPenalty (b c : Bool) : Ball := if b = c then ⟨cube,0⟩ else 0

omit [NeZero m] in
theorem axisPenalty_eq (p q : Coord (2*m)) :
    (weighted (QI.point 1) (trans (2*m) false) +
     weighted (QI.point 1) (trans (2*m) true)) p q = axisPenalty p.2 q.2 := by
  have ht : ∀ b c : Bool,
      (if b = false then one else 0) * (if c = false then one else 0) *
        quantize (QI.point 1) +
      (if b = true then one else 0) * (if c = true then one else 0) *
        quantize (QI.point 1) = axisPenalty b c := by decide +kernel
  exact ht p.2 q.2

def four : Ball := ⟨4 * (scale:ℤ),0⟩

theorem four_eq : quantize (QI.point 4) = four := by decide +kernel

def remote (a b c d x y : Ball) (u v : Bool) : Ball :=
  rawMul (rawMul a b) (-x) - rawMul (rawMul c d) (-y) -
    (axisPenalty u v + rawMul (rawMul a b) four)

def estimate (a b c d x y : Ball) (u v : Bool) : Ball :=
  ⟨(c.c * d.c) * y.c - (a.c * b.c) * (x.c + 4 * (scale:ℤ)) -
    (axisPenalty u v).c, 12 * 10^55⟩

theorem holds_estimate {a b c d x y : Ball} {u v : Bool} {s z : ℝ}
    (ha : FrameSmall a) (hb : FrameSmall b) (hc : FrameSmall c) (hd : FrameSmall d)
    (hx : CoeffSmall x) (hy : CoeffSmall y) (ht : Holds (remote a b c d x y u v) s z) :
    Holds (estimate a b c d x y u v) s z := by
  have he : (estimate a b c d x y u v).c = (remote a b c d x y u v).c := by
    change c.c * d.c * y.c - a.c * b.c * (x.c + 4 * (scale:ℤ)) - (axisPenalty u v).c =
      (a.c * b.c * -x.c - c.c * d.c * -y.c) -
        ((axisPenalty u v).c + a.c * b.c * (4 * (scale:ℤ)))
    ring
  have hr : (remote a b c d x y u v).r ≤ (estimate a b c d x y u v).r := by
    have hu : (axisPenalty u v).r = 0 := by rw [axisPenalty]; split <;> rfl
    change (rawMul (rawMul a b) (-x)).r + (rawMul (rawMul c d) (-y)).r +
      ((axisPenalty u v).r + (rawMul (rawMul a b) four).r) ≤ (12 * 10^55 : ℤ)
    rw [hu,zero_add]
    exact (add_le_add (add_le_add (frame_radius ha hb hx.neg) (frame_radius hc hd hy.neg))
      (frame_radius ha hb (show CoeffSmall four by decide))).trans (by decide)
  rw [Holds,he]
  exact ht.trans (Int.cast_le.mpr hr)

private theorem zero_plus (a : Ball) : (0 : Ball) + a = a := by
  change Ball.mk (0 + a.c) (0 + a.r) = a
  rw [zero_add,zero_add]

private theorem plus_zero (a : Ball) : a + (0 : Ball) = a := by
  change Ball.mk (a.c + 0) (a.r + 0) = a
  rw [add_zero,add_zero]

theorem away_eq (aW : ℕ) (S : SectorBoxes m) (V : Data m (Coord (2*m)))
    (w : Fin (2*m) → Bool) (p q : Coord (2*m))
    (h : away ((Sparse.flat m).idx p) ((Sparse.flat m).idx q)) :
    let u := (Sparse.flat m).idx p
    let v := (Sparse.flat m).idx q
    let k := distance u v
    cached aW S V w p q = remote (V.T u p) (V.T v q) (V.R u p) (V.R v q)
      (intWeight aW S.k.sq k) (intWeight aW (QI.point 1) k) p.2 q.2 := by
  have gz : gauge (Sparse.flat m).idx (trans (2*m) false) (trans (2*m) true) V.T p q =
      axisPenalty p.2 q.2 + rawMul
        (rawMul (V.T ((Sparse.flat m).idx p) p) (V.T ((Sparse.flat m).idx q) q)) four := by
    rw [gauge,Pi.add_apply,Pi.add_apply,axisPenalty_eq]
    simp only [weighted,mul_eq,four_eq]
  rw [cached,Pi.sub_apply,Pi.sub_apply,gz]
  simp only [cachedCorrection,Pi.add_apply,Pi.sub_apply,adjacentSum,
    ite_eq_right (show ¬ (_ ∨ _ ∨ _) from h),zero_plus,plus_zero,cacheEnergy,
    lapCached_away _ _ h,remote]

def Mild (aW : ℕ) (S : SectorBoxes m) (V : Data m (Coord (2*m))) : Prop :=
  (∀ i : Fin (2*m), ∀ b : Bool,
    let p := (i,b)
    let u := (Sparse.flat m).idx p
    FrameSmall (V.T u p) ∧ FrameSmall (V.R u p)) ∧
  ∀ k : Fin m, 0 < k.val → CoeffSmall (intWeight aW S.k.sq k.val) ∧
    CoeffSmall (intWeight aW (QI.point 1) k.val)

instance (aW : ℕ) (S : SectorBoxes m) (V : Data m (Coord (2*m))) :
    Decidable (Mild aW S V) := by unfold Mild; infer_instance

def packedSector (aW : ℕ) (S : SectorBoxes m) (V : Data m (Coord (2*m)))
    (w : Fin (2*m) → Bool) : FTable (Coord (2*m)) :=
  fun p q =>
    let u := (Sparse.flat m).idx p
    let v := (Sparse.flat m).idx q
    if away u v then
      let k := distance u v
      estimate (V.T u p) (V.T v q) (V.R u p) (V.R v q)
        (intWeight aW S.k.sq k) (intWeight aW (QI.point 1) k) p.2 q.2
    else cached aW S V w p q

theorem valid_packedSector (w : Fin (2*m) → Bool) {aW : ℕ} {S : SectorBoxes m}
    {D : SectorData m} {V : Data m (Coord (2*m))} {U : Rows m (Coord (2*m))}
    (hs : S.Holds D) (hv : Covers V U) (hsign : ∀ j, D.σ j = Secant.sign w j)
    (hr : Supported (Sparse.flat m) U)
    (hW : S.W = fun i j => FrameData.interval aW (i.val - j.val))
    (hm : Mild aW S V) :
    Valid (packedSector aW S V w) (correctionMatrix (2*m : ℕ) D U -
      gaugeMatrix (translation (2*m) false) (translation (2*m) true) U.T) := by
  intro p q
  have ht := valid_cached w hs hv hsign hr hW p q
  simp only [packedSector]
  split
  · next h =>
    let u := (Sparse.flat m).idx p
    let v := (Sparse.flat m).idx q
    have hne : u ≠ v := fun he => h (Or.inl he)
    have hpq : u.val ≠ v.val := fun he => hne (Fin.ext he)
    have hi : 0 < distance u v ∧ distance u v < m := by
      unfold distance
      split <;> omega
    have hk := hm.2 ⟨distance u v,hi.2⟩ hi.1
    have hp := hm.1 p.1 p.2
    have hq := hm.1 q.1 q.2
    rw [away_eq aW S V w p q h] at ht
    exact holds_estimate hp.1 hq.1 hp.2 hq.2 hk.1 hk.2 ht
  · exact ht

end Erdos1045.SecantMatrix.Fixed.Direct
