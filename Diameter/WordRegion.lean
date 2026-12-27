module

public import Diameter.WordAngles
public import Diameter.WordSecant
import Diameter.BuildAfterMatrixJointGram22

/-!
# From layer estimates to the secant comparison region

All positional hypotheses refer to positive boundary order and to
the centered positive Fourier gauge.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real Secant GridAngle
open scoped Fin.NatCast

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Distance of two labels along the shorter boundary arc, for j < i. -/
def layer (i j : Fin n) := min (i.val - j.val) (n - (i.val - j.val))

def angles (n : ℕ) : PairArray n := fun i j => angleCap n (layer i j)
def radii (n : ℕ) : PairArray n := fun i j => radiusCap n (layer i j)

omit [NeZero n] in
theorem layer_bounds {i j : Fin n} (h : j < i) : 1 ≤ layer i j ∧ layer i j ≤ n / 2 := by
  unfold layer
  omega

theorem chord_layer (z : Fin n → ℂ) {i j : Fin n} (h : j < i) :
    ∃ l, (z i - z j) / (grid i - grid j) = Cone.ratio z (layer i j) l := by
  have hk := layer_bounds h
  have hval : ((layer i j : ℕ) : Fin n).val = layer i j := Fin.val_cast_of_lt (by omega)
  rw [grid_eq_regular]
  by_cases hle : i.val - j.val ≤ n - (i.val - j.val)
  · have he : j + (layer i j : Fin n) = i := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite, hval, layer, min_eq_left hle]
      split <;> omega
    exact ⟨j, by rw [Cone.ratio, Cone.chord, Cone.displacement, Cone.displacement, he]⟩
  · have he : i + (layer i j : Fin n) = j := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite, hval, layer, min_eq_right (le_of_not_ge hle)]
      split <;> omega
    refine ⟨i, ?_⟩
    rw [Cone.ratio, Cone.chord, Cone.displacement, Cone.displacement, he,
      ← neg_sub (z i), ← neg_sub (regular n i), neg_div_neg_eq]

/-- The two numerical inequalities used for the optimizer in the finite range. -/
def LayerBounds (z : Fin n → ℂ) : Prop :=
  Cone.alignment z (regular n) ≤ ((table n).D : ℝ) ∧
  Perimeter.V z 1 1 ≤ ((table n).U : ℝ)

def Localizes (m : ℕ) [NeZero m] : Prop :=
  ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Gauge x → LayerBounds x

set_option maxRecDepth 8000 in
omit [NeZero m] in
private theorem table_bounds (hl : 8 ≤ m) (hu : m ≤ 63) :
    ((table (2 * m)).U : ℝ) ≤ 0.09 ∧ ((2 * m : ℕ) : ℝ) * (table (2 * m)).D ≤ 9.5 := by
  have ht : ∀ a : Fin 64, 8 ≤ a.val →
      (table (2 * a.val)).U ≤ 9 / 100 ∧
      ((2 * a.val : ℕ) : ℚ) * (table (2 * a.val)).D ≤ 19 / 2 := by decide +kernel
  obtain ⟨h₁,h₂⟩ := ht ⟨m, by omega⟩ hl
  change (table (2 * m)).U ≤ 9 / 100 at h₁
  change ((2 * m : ℕ) : ℚ) * (table (2 * m)).D ≤ 19 / 2 at h₂
  have ha := Rat.cast_le (K := ℝ) |>.mpr h₁
  have hb := Rat.cast_le (K := ℝ) |>.mpr h₂
  norm_num at ha hb ⊢
  exact ⟨ha, hb⟩

theorem Localizes.noLong (h : Localizes m) (hl : 8 ≤ m) (hu : m ≤ 63) : NoLong m := by
  apply NoLong.of_alignment hl
  intro z hz ho hg
  obtain ⟨hd, he⟩ := h z hz ho hg
  obtain ⟨hu', hd'⟩ := table_bounds hl hu
  exact ⟨he.trans hu', (mul_le_mul_of_nonneg_left hd (by positivity)).trans hd'⟩

/-- Only intermediate angles and length bounds need be supplied. -/
theorem Realization.caps {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}
    (h : Realization s z) (hl : 8 ≤ m) (hu : m ≤ 63) (hz : Optimal z) (hb : LayerBounds z)
    (hlen : ∀ k, 1 ≤ k → k ≤ m → ∀ i, ‖Cone.ratio z k i‖ ≤ (radiusCap (2 * m) k : ℝ))
    (hang : ∀ k, 2 ≤ k → k < m → ∀ i,
      |(Cone.ratio z k i).arg| ≤ (angleCap (2 * m) k : ℝ)) :
    ChordCaps grid z (angles (2 * m)) (radii (2 * m)) := by
  intro i j hij
  obtain ⟨k,hk⟩ := chord_layer z hij
  rw [hk]
  obtain ⟨h₁,h₂⟩ := layer_bounds hij
  have h₂' : layer i j ≤ m := by omega
  refine ⟨hlen _ h₁ h₂' k, ?_⟩
  unfold angles
  rcases h₁.eq_or_lt with he | he
  · rw [← he]
    exact edge_angle hl hu h.order hz h.contacts hb.1 hb.2 k
  rcases h₂'.eq_or_lt with he' | he'
  · rw [he']
    exact half_angle hl hu h.order hz h.contacts hb.1 hb.2 k
  exact hang _ he he' k

theorem Localizes.region (h : Localizes m) (hl : 8 ≤ m) (hu : m ≤ 63)
    (hlen : ∀ (z : Fin (2 * m) → ℂ), Optimal z → LayerBounds z →
      ∀ k, 1 ≤ k → k ≤ m → ∀ i, ‖Cone.ratio z k i‖ ≤ (radiusCap (2 * m) k : ℝ))
    (hang : ∀ (z : Fin (2 * m) → ℂ), Optimal z → BoundaryOrder z → Gauge z → LayerBounds z →
      ∀ k, 2 ≤ k → k < m → ∀ i, |(Cone.ratio z k i).arg| ≤ (angleCap (2 * m) k : ℝ)) :
    Region m (angles (2 * m)) (radii (2 * m)) (table (2 * m)).tau (table (2 * m)).delta := by
  constructor
  · have hb := bounds (even_two_mul m) (by omega) (by omega)
    linarith only [hb.delta, hb.sum, Real.pi_gt_three]
  · intro s z hz hr
    have hb := h z hz hr.order hr.gauge
    exact hr.caps hl hu hz hb (hlen z hz hb) (hang z hz hr.order hr.gauge hb)
  · intro s z hz hr
    obtain ⟨hd, he⟩ := h z hz hr.order hr.gauge
    exact rotations hl hu hr.order hr.injective hr.contacts hd he

end Erdos1045.Word
