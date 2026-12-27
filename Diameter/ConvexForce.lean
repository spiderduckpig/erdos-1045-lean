module

public import Diameter.ConvexPolygon
public import Diameter.GraphOrder
import Diameter.BuildGroup0051

@[expose] public section

noncomputable section

namespace Erdos1045

variable {n m : ℕ} {z : Fin n → ℂ}

/-- Two different diagonals in weakly interlaced position turn strictly left.
Endpoints of the diagonals are allowed to coincide. -/
theorem BoundaryOrder.interlaced_det (ho : BoundaryOrder z) {a b c d : Fin n}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hac : a < c) (hbd : b < d)
    (hne : (a,c) ≠ (b,d)) :
    0 < planeDet (z a - z c) (z b - z d) := by
  have he : planeDet (z a - z c) (z b - z d) =
      orient (z a) (z b) (z c) + orient (z a) (z c) (z d) := by
    simp only [orient, planeDet, Complex.sub_re, Complex.sub_im]
    ring
  rw [he]
  rcases hcd.eq_or_lt with h | h
  · subst d
    have hab' : a < b := hab.lt_of_ne fun he => hne (Prod.ext he rfl)
    have hz : orient (z a) (z c) (z c) = 0 := by unfold orient planeDet; ring
    rw [hz, add_zero]
    exact ho hab' hbd
  apply add_pos_of_nonneg_of_pos _ (ho hac h)
  rcases hab.eq_or_lt with ha | ha
  · subst b
    simp [orient, planeDet]
  rcases hbc.eq_or_lt with hb | hb
  · subst c
    have hz : orient (z a) (z b) (z b) = 0 := by unfold orient planeDet; ring
    exact hz.ge
  exact (ho ha hb).le

theorem planeDet_smul (a b : ℝ) (u v : ℂ) :
    planeDet (a • u) (b • v) = a * b * planeDet u v := by
  simp [planeDet]
  ring

namespace ContactOrder

variable [NeZero n] [NeZero m] {G : SimpleGraph (Fin n)}

/-- The first half of the ordered directed contacts lies in a single open
semicircle in increasing angular order. -/
theorem first_det (o : ContactOrder G m) (ho : BoundaryOrder z) {r s : Fin (2*m)}
    (hrs : r < s) (hs : s.val < m) :
    0 < planeDet (z (o.source r) - z (o.target r))
      (z (o.source s) - z (o.target s)) := by
  have hr : r.val < m := by omega
  have hrs' : s ≤ r + Word.half m := by
    rw [Fin.le_def, Word.val_add_half, ite_eq_left hr]
    omega
  have ht : r + Word.half m ≤ s + Word.half m := by
    rw [Fin.le_def, Word.val_add_half, Word.val_add_half, ite_eq_left hr, ite_eq_left hs]
    omega
  have hbc := o.source_mono hrs'
  have hcd := o.source_mono ht
  rw [o.source_half] at hbc
  rw [o.source_half, o.source_half] at hcd
  exact ho.interlaced_det (o.source_mono hrs.le) hbc hcd (o.first r hr) (o.first s hs)
    (o.inj.ne hrs.ne)

/-- The polygon whose sides are the contact forces is strictly convex. -/
theorem force_polygon (o : ContactOrder G m) (ho : BoundaryOrder z)
    (w : Fin (2*m) → ℝ) (hw : ∀ r, 0 < w r)
    (hper : ∀ r, w (r + Word.half m) = w r) :
    ∃ q : Fin (2*m) → ℂ, BoundaryOrder q ∧ ∀ r,
      q (r + 1) - q r = w r • (z (o.source r) - z (o.target r)) := by
  apply exists_polygon_of_half_turn (fun r => w r • (z (o.source r) - z (o.target r)))
  · intro r
    rw [hper, o.source_half, o.target_half, ← smul_neg, neg_sub]
  · intro r s hrs hs
    rw [planeDet_smul]
    exact mul_pos (mul_pos (hw r) (hw s)) (o.first_det ho hrs hs)

end ContactOrder

end Erdos1045
