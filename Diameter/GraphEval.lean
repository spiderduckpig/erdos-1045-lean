module

public import Diameter.GraphContact

/-!
# Evaluating integer combinations of lifted unit directions
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Coeff

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z) {c : List ℕ}

def eval (r : ℕ → ℤ) : ℂ := ∑ k ∈ range n, (r k : ℂ) * d.u k

theorem eval_add (r s : ℕ → ℤ) :
    d.eval (fun k => r k + s k) = d.eval r + d.eval s := by
  simp only [eval,Int.cast_add,add_mul,sum_add_distrib]

theorem eval_sub (r s : ℕ → ℤ) :
    d.eval (fun k => r k - s k) = d.eval r - d.eval s := by
  simp only [eval,Int.cast_sub,sub_mul,sum_sub_distrib]

theorem eval_scale (a : ℤ) (r : ℕ → ℤ) :
    d.eval (fun k => a * r k) = (a : ℂ) * d.eval r := by
  simp only [eval,Int.cast_mul,mul_assoc,mul_sum]

theorem eval_unit (i : ℕ) (hi : i < n) : d.eval (Coeff.unit i) = d.u i := by
  simp [eval,Coeff.unit,ite_mul,hi]

theorem eval_signed (i j : ℕ) (hi : i < n) :
    d.eval (fun k => (-1 : ℤ)^j * Coeff.unit i k) = (-1:ℂ)^j * d.u i := by
  rw [d.eval_scale,d.eval_unit i hi,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem u_add_mul (i q : ℕ) : d.u (i+n*q) = (-1:ℂ)^q * d.u i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,d.u_neg,ih,pow_succ]
    ring

theorem eval_lift (i : ℕ) : d.eval (Coeff.lift n i) = d.u i := by
  unfold Coeff.lift
  rw [d.eval_signed _ _ (Nat.mod_lt _ (NeZero.pos n)),← d.u_add_mul,Nat.mod_add_div]

theorem eval_prefix (hc : List.ofFn d.c = c) (j : ℕ) (hj : j ≤ d.h) :
    d.eval (Coeff.prefix c j) = d.P j := by
  induction j with
  | zero =>
    simp [eval,Coeff.prefix,d.P_zero]
  | succ j ih =>
    have h : j < d.h := hj
    have hs : Coeff.start c j = d.J j := (d.J_eq_take_of_word hc j h.le).symm
    have hp : Coeff.prefix c (j+1) =
        fun k => Coeff.prefix c j k + (-1:ℤ)^j * Coeff.unit (Coeff.start c j) k := by
      funext k
      rw [Coeff.prefix]
    rw [hp,d.eval_add,ih h.le,hs,d.eval_signed _ _ (d.J_lt_n h),d.P_step _ h,u]

theorem eval_slot (hc : List.ofFn d.c = c) (i : Fin n) (h : valid c i.val = true) :
    d.eval (Coeff.slot c i.val) = d.slotsFn i := by
  obtain ⟨hb,hl,hu⟩ := d.valid_block hc h
  unfold Coeff.slot
  rw [d.eval_sub,d.eval_prefix hc _ hb,d.eval_signed _ _ i.isLt,slotsFn,d.site_eq _ _ hb hl hu]

theorem eval_multiple (hc : List.ofFn d.c = c) (r : ℕ → ℤ)
    (h : multiple c r = true) : d.eval r = 0 := by
  have hm : d.eval r = d.eval (fun k => r 0 * Coeff.prefix c c.length k) := by
    simp only [multiple,List.all_eq_true,List.mem_range,beq_iff_eq,d.word_sum hc] at h
    exact sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]
  rw [hm,d.eval_scale,d.word_length hc,d.eval_prefix hc _ le_rfl,d.P_end,d.P_zero,mul_zero]

end Erdos1045.Sine.Chart
