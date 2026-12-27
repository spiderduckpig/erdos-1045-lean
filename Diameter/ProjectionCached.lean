module

public import Diameter.ProjectionBalanced

/-!
# Reusing slot weights

The frame is constant along each diagonal. Its two interval coefficients
can be indexed by the difference of the two slot numbers. The remaining
local terms vanish unless the slots coincide or are neighbors.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Direct

open Enclosure Sparse

variable {m : ℕ} [NeZero m]

def tabulate (f : ℕ → Ball) : ℕ → Ball
  | 0 => f 0
  | n+1 => f (n+1)

theorem tabulate_eq (f : ℕ → Ball) : tabulate f = f := by
  funext i
  cases i <;> rfl

def intWeight (a : ℕ) (c : QI) (k : ℕ) : Ball :=
  tabulate (fun n => quantize (c * FrameData.interval a n)) k

def byOffset (a : ℕ) (c : QI) (i j : Fin m) : Ball :=
  intWeight a c (i.val - j.val)

def lapCached (a : ℕ) (c : QI) (u v : Fin m) : Ball :=
  if u = v then tabulate
    (fun k => laplaceFixed (m := m) (byOffset a c) (Fin.ofNat m k) (Fin.ofNat m k)) u.val
  else if u < v then -intWeight a c (v.val - u.val)
  else -intWeight a c (u.val - v.val)

theorem lapCached_eq (a : ℕ) (c : QI) (u v : Fin m) :
    lapCached a c u v = laplaceFixed (byOffset a c) u v := by
  rw [lapCached,tabulate_eq]
  split
  · next h =>
    have hval : Fin.ofNat m u.val = u := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt u.isLt
    rw [hval,h]
  · next h =>
    rw [laplaceFixed,ite_eq_right h]
    split
    · next hl => rw [max_eq_right hl.le,min_eq_left hl.le]; rfl
    · next hl => rw [max_eq_left (le_of_not_gt hl),min_eq_right (le_of_not_gt hl)]; rfl

def cacheEnergy (a : ℕ) (c : QI) (X : Fin m → Coord (2*m) → Ball) :
    FTable (Coord (2*m)) :=
  fun p q =>
    let u := (Sparse.flat m).idx p
    let v := (Sparse.flat m).idx q
    rawMul (rawMul (X u p) (X v q)) (lapCached a c u v)

theorem cacheEnergy_eq {W : Fin m → Fin m → QI} {a : ℕ}
    (hW : W = fun i j => FrameData.interval a (i.val - j.val))
    (c : QI) (X : Fin m → Coord (2*m) → Ball) :
    cacheEnergy a c X = sparseEnergy (Sparse.flat m).idx c W X := by
  subst W
  funext p q
  have hw : (byOffset a c : Fin m → Fin m → Ball) =
      fun i j => quantize (c * FrameData.interval a (i.val - j.val)) := by
    funext i j
    simp only [byOffset,intWeight,tabulate_eq]
  simp only [cacheEnergy,sparseEnergy,lapCached_eq,hw,mul_eq]

def adjacentSum (f : Fin m → FTable (Coord (2*m))) : FTable (Coord (2*m)) :=
  fun p q =>
    let u := (Sparse.flat m).idx p
    let v := (Sparse.flat m).idx q
    if u = v ∨ u = v-1 ∨ u-1 = v then localSum (Sparse.flat m) f p q else 0

theorem adjacentSum_eq (f : Fin m → FTable (Coord (2*m))) :
    adjacentSum f = localSum (Sparse.flat m) f := by
  funext p q
  simp only [adjacentSum]
  split
  · rfl
  · next h =>
    have hz : (Sparse.flat m).adj p ∩ (Sparse.flat m).adj q = ∅ := by
      ext j
      simp only [Sites.adj, show (Sparse.flat m).full p = false by rfl,
        show (Sparse.flat m).full q = false by rfl, Bool.false_eq_true,
        ite_false, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨hp|hp,hq|hq⟩
      · exact h (Or.inl (hp.symm.trans hq))
      · exact h (Or.inr (Or.inl (hp.symm.trans hq)))
      · exact h (Or.inr (Or.inr (hp.symm.trans hq)))
      · exact h (Or.inl (by simpa using congrArg (fun z : Fin m => z + 1) (hp.symm.trans hq)))
    rw [localSum,hz]
    simp only [sum,Finset.sum_empty]
    rfl

def cachedCorrection (aW : ℕ) (S : SectorBoxes m) (V : Data m (Coord (2*m)))
    (w : Fin (2*m) → Bool) : FTable (Coord (2*m)) :=
  let a := QI.point (2 * (0.6 : ℚ) * (2*m : ℕ))
  let g := QI.point (2 * (0.4 : ℚ) / (2*m : ℕ))
  adjacentSum (fun j => weighted (a * S.ρ.sq) (V.T j) -
    weighted a (V.R j)) +
  (cacheEnergy aW S.k.sq V.T - cacheEnergy aW (QI.point 1) V.R) +
  adjacentSum (fun j =>
    weighted (g * (S.α.sq * (QI.point (2*m : ℕ)).sq / QI.point 0.4)) (V.T j) +
    weighted (g * (S.χ.sq / QI.point 0.03)) (omega V.R j) +
    weighted (g * (S.χ.sq / QI.point 0.57)) (V.P j) -
    weighted g (V.Q j - oriented w j (omega V.T j)))

def cached (aW : ℕ) (S : SectorBoxes m) (V : Data m (Coord (2*m)))
    (w : Fin (2*m) → Bool) : FTable (Coord (2*m)) :=
  cachedCorrection aW S V w -
    gauge (Sparse.flat m).idx (trans (2*m) false) (trans (2*m) true) V.T

theorem cached_eq {aW : ℕ} {S : SectorBoxes m} (V : Data m (Coord (2*m)))
    (w : Fin (2*m) → Bool)
    (hW : S.W = fun i j => FrameData.interval aW (i.val - j.val)) :
    cached aW S V w = accel S V w := by
  simp only [cached,cachedCorrection,accel,accelCorrection,adjacentSum_eq,cacheEnergy_eq hW]

theorem valid_cached (w : Fin (2*m) → Bool) {aW : ℕ} {S : SectorBoxes m} {D : SectorData m}
    {V : Data m (Coord (2*m))} {U : Rows m (Coord (2*m))} (hs : S.Holds D) (hv : Covers V U)
    (hsign : ∀ j, D.σ j = Secant.sign w j) (hr : Supported (Sparse.flat m) U)
    (hW : S.W = fun i j => FrameData.interval aW (i.val - j.val)) :
    Valid (cached aW S V w) (correctionMatrix (2*m : ℕ) D U -
      gaugeMatrix (translation (2*m) false) (translation (2*m) true) U.T) := by
  rw [cached_eq V w hW]
  exact valid_accel w hs hv hsign hr

end Erdos1045.SecantMatrix.Fixed.Direct
