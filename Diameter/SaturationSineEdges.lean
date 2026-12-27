module

public import Diameter.SaturationSineArc

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Fin.NatCast Real

theorem det_segment (a b c d : ℝ) :
    planeDet (segment a b) (segment c d) =
      4 * sin ((b-a)/2) * sin ((d-c)/2) * sin ((c+d)/2 - (a+b)/2) := by
  rw [segment_midpoint,segment_midpoint,sin_sub]
  simp only [planeDet,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,ray_re,ray_im]
  ring

theorem Blocks.h_le {n : ℕ} (b : Blocks n) : b.h ≤ n := by
  calc
    _ = ∑ _j : Fin b.h, (1 : ℕ) := by simp
    _ ≤ ∑ j, b.c j := sum_le_sum fun j _ => b.c_pos j
    _ = _ := b.sum_c

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

def index (k : ℕ) : Fin n := d.ccw.symm (d.σ k)

def point (i : Fin n) : ℂ := (z (d.ccw i) - d.origin) / d.scale

def edge (k : ℕ) : ℂ := d.point (d.index k + 1) - d.point (d.index k)

def inc (k : ℕ) : ℂ := d.u (k+1) - d.u k

theorem point_index (k : ℕ) : d.point (d.index k) = d.site k := by
  simp [point,index,site]

theorem point_dist (i j : Fin n) :
    ‖d.point i - d.point j‖ = ‖z (d.ccw i) - z (d.ccw j)‖ / 2 := by
  rw [point,point,← sub_div,sub_sub_sub_cancel_right,norm_div,d.scale_norm]

theorem point_le (i j : Fin n) : ‖d.point i - d.point j‖ ≤ 1 := by
  rw [d.point_dist,div_le_one (by norm_num : (0 : ℝ) < 2)]
  exact d.feasible _ _

theorem index_period (k : ℕ) : d.index (k+n) = d.index k := by simp [index,Nat.cast_add]

theorem edge_period (k : ℕ) : d.edge (k+n) = d.edge k := by rw [edge,edge,d.index_period]

theorem inc_neg (k : ℕ) : d.inc (k+n) = -d.inc k := by
  rw [inc,inc,show k+n+1 = k+1+n by omega,d.u_neg,d.u_neg]
  abel

theorem edge_block (j k : ℕ) (hj : j < d.h) (hl : d.J j ≤ k) (hu : k < d.J (j+1)) :
    d.edge k = -((-1 : ℂ)^j) * d.inc k := by
  have hnext : d.point (d.index k + 1) = d.P (j+1) - (-1 : ℂ)^j * d.u (k+1) := by
    have h := d.next j k hj hl hu
    rw [index,h]
    split
    next h' =>
      rw [← index,d.point_index]
      exact d.site_eq j (k+1) hj (by omega) h'
    next h' =>
      have hm := Nat.mod_lt (j+2) (show 0 < d.h by have := d.h_min; omega)
      rw [← index,d.point_index,d.site_start _ hm,d.block_end j hj,
        show k+1 = d.J (j+1) by omega,u]
  rw [edge,hnext,d.point_index,d.site_eq j k hj hl hu,inc]
  ring

theorem edge_sign (k : ℕ) : d.edge k = d.inc k ∨ d.edge k = -d.inc k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · obtain ⟨j,⟨hj,hl,hu⟩,_⟩ := d.locate k hk
      rw [d.edge_block j k hj hl hu]
      rcases neg_one_pow_eq_or ℂ j with h|h <;> simp [h]
    · have hn := NeZero.ne n
      have he := d.edge_period (k-n)
      have hi := d.inc_neg (k-n)
      rw [Nat.sub_add_cancel (le_of_not_gt hk)] at he hi
      rw [he,hi,neg_neg]
      exact (ih (k-n) (by omega)).symm

theorem inc_det {k l : ℕ} (hkl : k < l) (hl : l < k+n) :
    0 < planeDet (d.inc k) (d.inc l) := by
  change 0 < planeDet (segment (d.t k) (d.t (k+1))) (segment (d.t l) (d.t (l+1)))
  rw [det_segment]
  have ha := d.strict_t (Nat.lt_succ_self k)
  have hb := d.strict_t.monotone (show k+1 ≤ l from hkl)
  have hc := d.strict_t (Nat.lt_succ_self l)
  have he := d.strict_t.monotone (show l+1 ≤ k+n from hl)
  rw [d.t_period] at he
  apply mul_pos
  · apply mul_pos
    · exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem edge_det {k l : ℕ} (hs : d.index k + 1 = d.index l) :
    0 < planeDet (d.edge k) (d.edge l) := by
  have hn := d.h_min.trans d.h_le
  have hc := d.boundary.chord_det (d.index k).val (r := 1) (k := 1)
    (by decide) le_rfl (by omega)
  simp only [boundaryChord,Function.comp_apply,Fin.cast_val_eq_self,Nat.cast_add,Nat.cast_one] at hc
  have he (a b c : ℂ) : planeDet (a/c) (b/c) = planeDet a b * ‖c⁻¹‖^2 := by
    simp only [div_eq_mul_inv,planeDet,Complex.mul_re,Complex.mul_im,Complex.sq_norm,
      Complex.normSq_apply]
    ring
  rw [edge,edge,← hs]
  simp only [point,← sub_div,sub_sub_sub_cancel_right,he,norm_inv,d.scale_norm]
  exact mul_pos hc (by norm_num)

/-- A single choice of sign applies to adjacent edges when their slots
are lifted in increasing order within a half-turn. -/
theorem sign_agrees {k l : ℕ} (hkl : k < l) (hl : l < k+n) (hs : d.index k+1 = d.index l) :
    d.edge k = d.inc k ↔ d.edge l = d.inc l := by
  have hi := d.inc_det hkl hl
  have he := d.edge_det hs
  constructor
  · intro h
    by_contra h'
    rw [h,(d.edge_sign l).resolve_left h'] at he
    simp only [planeDet,Complex.neg_re,Complex.neg_im] at he hi
    linarith
  · intro h
    by_contra h'
    rw [h,(d.edge_sign k).resolve_left h'] at he
    simp only [planeDet,Complex.neg_re,Complex.neg_im] at he hi
    linarith

end Chart

end Erdos1045.Sine
