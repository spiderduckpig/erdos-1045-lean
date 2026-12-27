module

public import Diameter.ConvexChartSlot
public import Diameter.TailRecover
public import Diameter.TailLine
public import Diameter.WordRephase

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Real
open Frozen (axis norm_axis regular_step turn_sum applied_omega center_increment half_equiv)
open Tail (grid radial transverse complete positions Half Free AntiField)
open Word (half cis crossing)
open scoped Fin.NatCast

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Radius vector after displacement by the angle coordinate. -/
def ray (θ : Fin n → ℝ) (i : Fin n) := regular n i * cis (θ i)

def point (θ : Fin n → ℝ) (C : ZMod n → ℂ) (i : Fin n) :=
  C (ZMod.finEquiv n i) + ray θ i

omit [NeZero n] in
theorem ray_norm (θ : Fin n → ℝ) (i : Fin n) : ‖ray θ i‖ = 1 := by
  rw [ray, norm_mul, norm_regular, Frozen.cis_norm, one_mul]

theorem ray_sum (θ : Fin n → ℝ) (i : Fin n) :
    ray θ (i+1) + ray θ i = axis i * cis (h θ i) * (D θ i : ℂ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [ray, ray, regular_step, turn_sum, D, Tail.omegaField, applied_omega hn,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

theorem positions_point (θ q : Fin n → ℝ) (v : ZMod n → ℂ) :
    positions θ q v ∘ ZMod.finEquiv n = point θ (complete n q + v) := by
  funext i
  rw [Function.comp_apply, positions, point, Pi.add_apply, Cone.w_finEquiv, Tail.grid_apply,
    add_comm]
  rfl

variable {θ q : Fin (2*m) → ℝ} {s : Fin (2*m) → Bool} {C v : ZMod (2*m) → ℂ}

theorem point_half (hθ : Half θ m) (hC : ∀ i, C (i+m) = C i) (i : Fin (2*m)) :
    point θ C (i+half m) = C (ZMod.finEquiv _ i) - ray θ i := by
  rw [point, map_add, half_equiv, hC, ray, regular_add, Word.regular_half,
    Tail.half_word_iff.mp hθ i, ray]
  ring

theorem point_opposite (hθ : Half θ m) (hC : ∀ i, C (i+m) = C i) (i : Fin (2*m)) :
    ‖point θ C i - point θ C (i+half m)‖ = 2 := by
  rw [point_half hθ hC, point, show C (ZMod.finEquiv _ i) + ray θ i -
      (C (ZMod.finEquiv _ i) - ray θ i) = 2 * ray θ i by ring,
    norm_mul, Complex.norm_ofNat, ray_norm, mul_one]

theorem crossing_eq (s : Fin (2*m) → Bool)
    (hθ : Half θ m) (hC : ∀ i, C (i+m) = C i) (hr : radial C = q)
    (hp : transverse C = p v q) (i : Fin (2*m)) :
    point θ C (crossing s i).1 - point θ C (crossing s i).2 =
      axis i * seam s θ v q i := by
  have he : point θ C (crossing s i).1 - point θ C (crossing s i).2 =
      (ray θ (i+1) + ray θ i) +
        (σ s i : ℂ) * (C (ZMod.finEquiv _ (i+1)) - C (ZMod.finEquiv _ i)) := by
    cases hs : s i
    · simp only [crossing, hs, Bool.false_eq_true, ite_false, σ, Complex.ofReal_neg,
        Complex.ofReal_one]
      rw [add_right_comm i (half m) 1, point_half hθ hC, point]
      ring
    · simp only [crossing, hs, ite_true, σ, Complex.ofReal_one]
      rw [point_half hθ hC, point]
      ring
  rw [he, ray_sum, center_increment, hr, hp, seam]
  ring

theorem crossing_norm (s : Fin (2*m) → Bool)
    (hθ : Half θ m) (hC : ∀ i, C (i+m) = C i) (hr : radial C = q)
    (hp : transverse C = p v q) (i : Fin (2*m)) :
    ‖point θ C (crossing s i).1 - point θ C (crossing s i).2‖ =
      ‖seam s θ v q i‖ := by
  rw [crossing_eq s hθ hC hr hp, norm_mul, norm_axis, one_mul]

theorem point_adj (hθ : Half θ m) (hC : ∀ i, C (i+m) = C i)
    (hc : ∀ i, ‖point θ C (crossing s i).1 - point θ C (crossing s i).2‖ = 2)
    (i j : Fin (2*m)) (hij : Word.Adj s i j) : ‖point θ C i - point θ C j‖ = 2 := by
  rcases hij with rfl | ⟨hi,rfl⟩ | ⟨hi,rfl⟩
  · exact point_opposite hθ hC i
  · simpa only [crossing, hi, Bool.false_eq_true, ite_false] using hc i
  · have he : i-1 + half m = i + half m - 1 := by rw [sub_add_eq_add_sub]
    simpa only [crossing, hi, ite_true, sub_add_cancel, he] using hc (i-1)

/-- The chart enforces all contacts for every solution on the real square-root branch. -/
theorem positions_contacts (hn : 3 ≤ 2*m) (hθ : Half θ m)
    (hv : Free v m) (ha : AntiField q m) (he : q = rhs s θ v q)
    (hE : ∀ i, |Box.Chart.E (D θ i) (h θ i) (r s v q i)| ≤ 2)
    (i j : Fin (2*m)) (hij : Word.Adj s i j) :
    ‖(positions θ q v ∘ ZMod.finEquiv _) i - (positions θ q v ∘ ZMod.finEquiv _) j‖ = 2 := by
  have hC := (Tail.complete_split rfl hn ha hv).period
  rw [positions_point]
  refine point_adj hθ hC ?_ i j hij
  intro a
  rw [crossing_norm s hθ hC (Tail.complete_add_radial rfl hn ha hv)
    (Tail.complete_add_transverse rfl hn ha hv)]
  exact seam_of_fixed hn (congrFun he a) (hE a)

end Erdos1045.EvenContact

