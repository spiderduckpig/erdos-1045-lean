module

public import Diameter.MatrixBalancedData
public import Diameter.ProjectionBalancedPacked

/-!
# Reusing compressed matrix checks

For a distant pair of slots the compressed sector calculation preserves
the center and rounds the error bound upwards. On all other pairs it
is exact. Thus a successful compressed scan certifies the original
entrywise test, including when the scan is assembled from blocks.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix

namespace Fixed

def Refines (a b : Ball) : Prop := a.c = b.c ∧ a.r ≤ b.r

theorem Refines.add_left {a b : Ball} (h : Refines a b) (d : Ball) :
    Refines (d + a) (d + b) :=
  ⟨congrArg (d.c + ·) h.1, add_le_add le_rfl h.2⟩

theorem Refines.fits {a b : Ball} (h : Refines a b) {s : ℕ} {z : ℤ}
    (ht : Fits s b z) : Fits s a z := by
  unfold Fits at ht ⊢
  rw [h.1]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.2 (by decide))).trans ht

namespace Direct

open Enclosure Sparse

theorem remote_refines {a b c d x y : Ball} (u v : Bool)
    (ha : FrameSmall a) (hb : FrameSmall b) (hc : FrameSmall c) (hd : FrameSmall d)
    (hx : CoeffSmall x) (hy : CoeffSmall y) :
    Refines (remote a b c d x y u v) (estimate a b c d x y u v) := by
  constructor
  · change (a.c * b.c * -x.c - c.c * d.c * -y.c) -
        ((axisPenalty u v).c + a.c * b.c * (4 * (scale:ℤ))) =
      c.c * d.c * y.c - a.c * b.c * (x.c + 4 * (scale:ℤ)) - (axisPenalty u v).c
    ring
  · have hz : (axisPenalty u v).r = 0 := by rw [axisPenalty]; split <;> rfl
    change (rawMul (rawMul a b) (-x)).r + (rawMul (rawMul c d) (-y)).r +
      ((axisPenalty u v).r + (rawMul (rawMul a b) four).r) ≤ (12 * 10^55 : ℤ)
    rw [hz, zero_add]
    exact (add_le_add (add_le_add (frame_radius ha hb hx.neg) (frame_radius hc hd hy.neg))
      (frame_radius ha hb (show CoeffSmall four by decide))).trans (by decide)

variable {m : ℕ} [NeZero m]

theorem accel_refines {aW : ℕ} {S : SectorBoxes m} {V : Data m (Coord (2*m))}
    (hW : S.W = fun i j => FrameData.interval aW (i.val - j.val))
    (hm : Mild aW S V) (w : Fin (2*m) → Bool) (p q : Coord (2*m)) :
    Refines (accel S V w p q) (packedSector aW S V w p q) := by
  rw [← cached_eq V w hW]
  simp only [packedSector]
  split
  · next h =>
    let u := (Sparse.flat m).idx p
    let v := (Sparse.flat m).idx q
    have hne : u ≠ v := fun he => h (Or.inl he)
    have hv : u.val ≠ v.val := fun he => hne (Fin.ext he)
    have hk : 0 < distance u v ∧ distance u v < m := by
      unfold distance
      split <;> omega
    have hxy := hm.2 ⟨distance u v, hk.2⟩ hk.1
    have hp := hm.1 p.1 p.2
    have hq := hm.1 q.1 q.2
    rw [away_eq aW S V w p q h]
    exact remote_refines p.2 q.2 hp.1 hq.1 hp.2 hq.2 hxy.1 hxy.2
  · exact ⟨rfl, le_rfl⟩

end Direct

theorem plain_refines {n : ℕ} {A B : FTable (Coord n)}
    (h : ∀ p q, Refines (A p q) (B p q)) (i j : ℕ) :
    Refines (plain A i j) (plain B i j) := by
  unfold plain
  cases coordinate n i <;> cases coordinate n j <;> first | exact h _ _ | exact ⟨rfl, le_rfl⟩

theorem scan_refines {A B : ℕ → ℕ → Ball} {C : ℕ → ℕ → ℤ} {a b : ℕ}
    (h : ∀ i j, Refines (A i j) (B i j))
    (ht : scan B C a b = true) : scan A C a b = true :=
  scan_iff.mpr fun i hi hi' j hj => (h i j).fits (scan_iff.mp ht i hi hi' j hj)

end Fixed

namespace Balanced.Input

open Fixed

variable {m : ℕ} [NeZero m] {X : Input m} {C : ℕ → ℕ → ℤ}

theorem fast_of_packed (hm : X.Mild) {a b : ℕ}
    (ht : scan (plain X.packedEntries) C a b = true) :
    scan (plain X.fastEntries) C a b = true := by
  refine scan_refines (plain_refines fun p q => ?_) ht
  exact (Direct.accel_refines (aW := X.F.W) (S := X.sector)
    (V := Direct.frame X.F m) rfl hm (Word.canonical m) p q).add_left (X.fastMain p q)

theorem certify_of_scan (hf : X.F.Good m 40) (hr : X.Ready)
    (hc : Cholesky.Slim.test (2*(2*m)) C = true)
    (ht : scan (plain X.fastEntries) C 0 (2*(2*m)) = true) :
    X.certify C = true := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hf, hr⟩, hc⟩, ht⟩

theorem certify_of_packed (hf : X.F.Good m 40) (hr : X.Ready) (hm : X.Mild)
    (hc : Cholesky.Slim.test (2*(2*m)) C = true)
    (ht : scan (plain X.packedEntries) C 0 (2*(2*m)) = true) :
    X.certify C = true :=
  certify_of_scan hf hr hc (fast_of_packed hm ht)

end Balanced.Input

end Erdos1045.SecantMatrix
