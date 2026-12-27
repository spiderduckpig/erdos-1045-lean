module

public import Diameter.FrozenStep
import Diameter.BuildAfterPerimeterCell

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

namespace Row

/-- Tests with common denominators cleared for the maxima of the two quadratics. -/
def Test (r : Row) (Y Z d : ℝ) : Prop :=
  0 ≤ r.alpha ∧
  0 < r.A' ∧ 0 < r.B' ∧ 0 < det r.A' r.B' r.C' ∧
  coord r.B' r.C' r.P' r.Q' < det r.A' r.B' r.C' * Y ∧
  coord r.A' r.C' r.Q' r.P' < det r.A' r.B' r.C' * Z ∧
  4 * r.B' * top r.A' r.B' r.C' r.P' r.Q' r.R' <
    (det r.A' r.B' r.C' * Y - coord r.B' r.C' r.P' r.Q') ^ 2 ∧
  4 * r.A' * top r.A' r.B' r.C' r.P' r.Q' r.R' <
    (det r.A' r.B' r.C' * Z - coord r.A' r.C' r.Q' r.P') ^ 2 ∧
  (r.useWord = true → 0 < r.alpha ∧
    top r.A' r.B' r.C' r.P' r.Q' r.R' < det r.A' r.B' r.C' * (r.alpha * d))

def Link (r : Row) (b : Region) (d : ℝ) : Prop :=
  b.v ≤ 0.256 ∧ 0 < r.B ∧ 0 < det r.A r.B 0 ∧
  top r.A r.B 0 r.P r.Q r.R < det r.A r.B 0 * (128 ^ 2 * (0.256 - b.v)) ∧
  (r.box.p ≤ b.p ∨ (0 ≤ b.p ∧ 0.251 / 2 * (r.q ^ 2 - b.p ^ 2) ≤ b.v) ∨
     (r.useWord = true ∧ d ≤ 27 ∧ 25 / 128 + r.diff ≤ b.p)) ∧
  (b.sharp = true → r.useWord = true ∧ d ≤ 50)

variable {a : State} {r : Row} {b : Region} {Y Z d : ℝ}

theorem test_sound (ha : Inputs a) (hr : r.Valid) (hb : Ready a r)
    (h : r.Test Y Z d) :
    r.scale a.n * a.S < Y ∧ r.scale a.n * a.W < Z ∧ (r.useWord = true → a.d < d) := by
  obtain ⟨hα, hA, hB, hD, hu, hv, hy, hz, hm⟩ := h
  have e : Ellipse r.A' r.B' r.C' r.P' r.Q' r.R' Y Z := ⟨hA, hB, hD, hu, hv, hy, hz⟩
  obtain ⟨h₁, h₂⟩ := bounds ha hr hb hα e
  exact ⟨h₁, h₂, fun hw => deficit ha hr hb (hm hw).1 e (hm hw).2⟩

theorem advance (ha : Inputs a) (hr : r.Valid) (hb : Ready a r)
    (h : r.Test (128 * b.s) (128 * b.w) d) (hlink : r.Link b d) : Inside a b ∧ kappa a.n * a.S ≤ b.s := by
  obtain ⟨hy, hz, hloss⟩ := test_sound ha hr hb h
  obtain ⟨hv, hB, hD, hM, hP, hs⟩ := hlink
  have hv' := energy ha hr hb hv hB hD hM
  have hn := scale_ge r ha
  refine ⟨⟨?_, ?_, ?_, hv', ?_⟩, ?_⟩
  · exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hn ha.angle₀).trans hy.le)
      (by norm_num)
  · exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hn ha.free₀).trans hz.le)
      (by norm_num)
  · rcases hP with hh | ⟨hp, hc⟩ | ⟨hw, hd, hdiff⟩
    · exact hb.first.trans hh
    · exact first_mode ha hr hb hv' hp hc
    · exact (ha.discrepancy r hr hb hw ((hloss hw).trans_le hd)).trans hdiff
  · intro hsharp
    exact (hloss (hs hsharp).1).le.trans (hs hsharp).2
  · apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 128)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (r.scale_range ha.order).2.1 ha.angle₀).trans hy.le

theorem ready_next {s : Row} (h : Inside a s.box ∧ kappa a.n * a.S ≤ s.box.s) :
    Ready a s := ⟨h.1, fun _ => h.2⟩

end Row

end Erdos1045.Frozen
