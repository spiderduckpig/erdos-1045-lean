module

public import Diameter.Defs
public import Diameter.FrozenActual

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (grid)
open Word (matchDirection)
open Secant (diameter center)
open Erdos1045.Spectral (chord)

variable {n m : ℕ} [NeZero n] [NeZero m] {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}

omit [NeZero n] in
theorem applied_pos (hn : 128 ≤ n) {x y : ℝ} (hx : |x| ≤ 0.078) (hy : |y| ≤ 0.078) :
    0 < cos (applied n ((n : ℝ) / 2 * (y - x))) := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn']
  have ha : π / n ≤ 0.025 := (div_le_iff₀ hn₀).mpr (by linarith only [pi_lt_d4, hn'])
  rw [applied_omega hn₀, halfTurn]
  apply cos_pos_of_mem_Ioo
  have h₀ : 0 ≤ π / n := by positivity
  rw [abs_le] at hx hy
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2, h₀, ha, pi_gt_d2]

theorem slots (hn : 128 ≤ 2 * m) (hc : Word.Contacts s z) (hf : Feasible z)
    (ht : ∀ i, |matchDirection z i| ≤ 0.078) (i : Fin (2 * m)) :
    Slot (2 * m) ((data z s).sign i) ((data z s).q i) ((data z s).p i)
      ((data z s).ω i) ((data z s).h i) ((data z s).b i) := by
  have h := diagonal_norms z s hc hf i
  have hs : |(data z s).sign i| = 1 := by unfold Fields.sign; split <;> norm_num
  have ha : 0 < cos (applied (2 * m) ((data z s).ω i)) := applied_pos hn (ht i) (ht (i + 1))
  exact slot_of_diagonals (norm_axis i) hs ha (diameter_sum z s hc i)
    (center_diff z s i) h.1 h.2

theorem actual_edges (hn : 128 ≤ 2 * m) (hc : Word.Contacts s z) (hf : Feasible z)
    (ht : ∀ i, |matchDirection z i| ≤ 0.078) : EdgeData (edges z) (data z s) := by
  constructor
  · intro i
    change Tail.transverse (grid (center z)) i =
      ((2 * m : ℕ) : ℝ) * ((Cone.ratio z 1 i).re - (Cone.ratio z 1 (i + Word.half m)).re) / 2
    rw [(ratio_split z i).1, (ratio_split z i).2, Complex.add_re, Complex.sub_re,
      Tail.transverse, Tail.edgeReal]
    ring
  · intro i
    have hp : (data z s).p i =
        ((2 * m : ℕ) : ℝ) * (chord (grid (center z)) 1 (ZMod.finEquiv _ i)).re := rfl
    have hq : (data z s).q i =
        -((2 * m : ℕ) : ℝ) * (chord (grid (center z)) 1 (ZMod.finEquiv _ i)).im :=
      (neg_mul _ _).symm
    have hd : Direction (2 * m) ((data z s).h i) ((data z s).ω i)
        (chord (grid (diameter z)) 1 (ZMod.finEquiv _ i)) :=
      actual_direction z (by omega) hc i
    have he : (edges z).prod i =
        ‖Cone.ratio z 1 i‖ * ‖Cone.ratio z 1 (i + Word.half m)‖ := rfl
    rw [he, (ratio_split z i).1, (ratio_split z i).2]
    exact (slots hn hc hf ht i).product hn hd hp hq

end Erdos1045.Frozen
