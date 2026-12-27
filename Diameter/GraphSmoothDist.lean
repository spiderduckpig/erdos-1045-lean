module

public import Diameter.GraphEval
public import Diameter.GraphSlotValue

/-!
# A lifted chord as a closed linear combination of unit directions
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real

namespace Smooth

/-- The oriented chord i minus j with an arbitrary multiple of closure. -/
def E (c : List ℕ) (i j : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  (Coeff.slot c i k : ℝ) - (Coeff.slot c j k : ℝ) + r * (Coeff.prefix c c.length k : ℝ)

def dist (n : ℕ) (e t : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range n, e j ^ 2) +
    2 * ∑ l ∈ range n, ∑ j ∈ range l, e j * e l * cos (t l - t j)

theorem triangle (f : ℕ → ℕ → ℝ) (hs : ∀ i j, f i j = f j i) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i j) =
      (∑ i ∈ range n, f i i) + 2 * ∑ i ∈ range n, ∑ j ∈ range i, f j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,sum_add_distrib]
    rw [ih,show (∑ i ∈ range n, f n i) = ∑ i ∈ range n, f i n from
      sum_congr rfl (fun i _ => hs n i)]
    ring

theorem dot_ray (u v a b : ℝ) :
    planeDot ((u:ℂ) * ray a) ((v:ℂ) * ray b) = u*v*cos (b-a) := by
  simp only [planeDot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    ray_re,ray_im,cos_sub]
  ring

theorem dist_eq_norm (n : ℕ) (e t : ℕ → ℝ) :
    dist n e t = ‖∑ k ∈ range n, (e k : ℂ) * ray (t k)‖^2 := by
  let v (k : ℕ) := (e k : ℂ) * ray (t k)
  rw [norm_sum_sq,triangle (fun i j => planeDot (v i) (v j)) (fun _ _ => dot_swap _ _)]
  simp only [v,dist,dot_ray,sub_self,cos_zero,mul_one,sq]

end Smooth

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z) {c : List ℕ}

theorem chord_closed (hc : List.ofFn d.c = c) (i j : Fin n) (r : ℝ) :
    (∑ k ∈ range n, (Smooth.E c i.val j.val r k : ℂ) * ray (d.t k)) =
      d.slotsFn i - d.slotsFn j := by
  have hi := Coeff.valid_of_lt (c := c) (i := i.val) (by rw [d.word_sum hc]; exact i.isLt)
  have hj := Coeff.valid_of_lt (c := c) (i := j.val) (by rw [d.word_sum hc]; exact j.isLt)
  have he : (∑ k ∈ range n, (Smooth.E c i.val j.val r k : ℂ) * ray (d.t k)) =
      d.eval (Coeff.slot c i.val) - d.eval (Coeff.slot c j.val) +
        (r:ℂ) * d.eval (Coeff.prefix c c.length) := by
    simp only [Smooth.E,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_intCast,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,eval]
    rfl
  rw [he,d.eval_slot hc i hi,d.eval_slot hc j hj,d.word_length hc,d.eval_prefix hc _ le_rfl,
    d.P_end,d.P_zero,mul_zero,add_zero]

theorem smooth_dist (hc : List.ofFn d.c = c) (i j : Fin n) (r : ℝ) :
    Smooth.dist n (Smooth.E c i.val j.val r) d.t = ‖d.slotsFn i - d.slotsFn j‖^2 := by
  rw [Smooth.dist_eq_norm,d.chord_closed hc]

end Chart

end Erdos1045.Sine
