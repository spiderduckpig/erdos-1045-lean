module

public import Diameter.GraphMatrixLower
public import Diameter.MatrixPacked
public import Diameter.MatrixFixed
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Radix

open Finset SecantMatrix

variable {n d k : ℕ}

/-- Positions of the constant, gradient, quadratic and residual coefficients. -/
abbrev Cell (d k : ℕ) := Fin 1 ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin k

abbrev width (d k : ℕ) := 1 + (d + (d*d + k))

def order (d k : ℕ) : Cell d k ≃ Fin (width d k) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def bias : ℤ := 2^511
def base : ℤ := 2*bias

theorem bias_pos : 0 < bias := by unfold bias; positivity

theorem base_pos : 0 < base := by unfold base; exact mul_pos (by decide) bias_pos

def write (v : Cell d k → ℤ) : ℤ := ∑ i, v i * base ^ (order d k i).val

def read (v : ℤ) (i : Cell d k) : ℤ :=
  Packed.read base (v + Packed.encode base (width d k) (fun _ => bias)) (order d k i).val - bias

theorem read_write {v : Cell d k → ℤ} (hv : ∀ i, |v i| < bias) (i : Cell d k) :
    read (write v) i = v i := by
  let f := fun j => if hj : j < width d k then v ((order d k).symm ⟨j,hj⟩) else 0
  have hf (u : Cell d k) : f (order d k u).val = v u := by
    simp only [f,dite_eq_left (order d k u).isLt,Fin.eta,Equiv.symm_apply_apply]
  have hs : write v = Packed.encode base (width d k) f := by
    rw [Packed.encode, sumZ_eq, ← Equiv.sum_comp (order d k)]
    simp only [write,hf]
  have hp (j : ℕ) (hj : j < width d k) : 0 ≤ f j + bias ∧ f j + bias < base := by
    have he : |f j| < bias := by
      rw [show f j = v ((order d k).symm ⟨j,hj⟩) from dite_eq_left hj]
      exact hv _
    unfold base
    rw [abs_lt] at he
    omega
  rw [read,hs,← Packed.encode_add,
    Packed.read_encode base_pos hp _ (order d k i).isLt,hf,add_sub_cancel_right]

theorem write_add (a b : Cell d k → ℤ) :
    write (fun i => a i + b i) = write a + write b := by
  simp only [write,add_mul,sum_add_distrib]

theorem write_sub (a b : Cell d k → ℤ) :
    write (fun i => a i - b i) = write a - write b := by
  simp only [write,sub_mul,sum_sub_distrib]

theorem write_scale (a : ℤ) (v : Cell d k → ℤ) :
    write (fun i => a * v i) = a * write v := by
  simp only [write,mul_assoc,mul_sum]

def channel {α : Type*} (c : α) (g : Fin d → α) (m : Fin d → Fin d → α) (r : Fin k → α) :
    Cell d k → α
  | .inl _ => c
  | .inr (.inl i) => g i
  | .inr (.inr (.inl (i,j))) => m i j
  | .inr (.inr (.inr i)) => r i

theorem map_channel {α β : Type*} (f : α → β) (c : α) (g : Fin d → α)
    (m : Fin d → Fin d → α) (r : Fin k → α) :
    (fun i => f (channel c g m r i)) =
    channel (f c) (fun i => f (g i)) (fun i j => f (m i j)) (fun i => f (r i)) := by
  funext i
  rcases i with i | i | ⟨i,j⟩ | i <;> rfl

theorem write_channel (c : ℤ) (g : Fin d → ℤ) (m : Fin d → Fin d → ℤ) (r : Fin k → ℤ) :
    write (channel c g m r) = c + ((∑ i, g i * base ^ (1+i.val)) +
    ((∑ i, ∑ j, m i j * base ^ (1+(d+(j.val+d*i.val)))) +
     (∑ i, r i * base ^ (1+(d+(d*d+i.val))))) ) := by
  simp only [write,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_one,
    channel,order,Equiv.trans_apply,Equiv.sumCongr_apply,Equiv.refl_apply,
    Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,pow_zero,mul_one]
  rfl

end Erdos1045.Sine.Radix
