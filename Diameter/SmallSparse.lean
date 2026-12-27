module

public import Diameter.SmallBox
import Diameter.BuildGroup0144

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Box

open Finset

/-- Interval equality to zero can suppress evaluation of the other factor. -/
def isZero (b : Box) := b.ok && decide (b.q.lo = 0) && decide (b.q.hi = 0)

theorem isZero_sound {b : Box} (h : b.isZero = true) : b.x = 0 := by
  simp only [isZero,Bool.and_eq_true,decide_eq_true_eq] at h
  have h' := b.sound h.1.1
  simp only [QI.Holds,h.1.2,h.2,Rat.cast_zero] at h'
  exact le_antisymm h'.2 h'.1

def sparseMul (a b : Box) : Box :=
  ⟨a.x*b.x,if b.isZero then QI.point 0 else a.q*b.q,
    b.isZero || (a.ok && b.ok), fun h => by
      by_cases hb : b.isZero = true
      · rw [ite_eq_left hb,isZero_sound hb,mul_zero]
        exact (0 : Box).sound rfl
      rw [ite_eq_right hb]
      simp [hb] at h
      exact (a.sound h.1).mul (b.sound h.2)⟩

def sparseAdd (a b : Box) : Box :=
  ⟨a.x+b.x,if b.isZero then a.q else if a.isZero then b.q else a.q+b.q,
    a.ok && b.ok, fun h => by
      rw [Bool.and_eq_true] at h
      split
      · rename_i hb
        rw [isZero_sound hb,add_zero]
        exact a.sound h.1
      split
      · rename_i ha
        rw [isZero_sound ha,zero_add]
        exact b.sound h.2
      exact (a.sound h.1).add (b.sound h.2)⟩

def sparseSub (a b : Box) : Box :=
  ⟨a.x-b.x,if b.isZero then a.q else if a.isZero then -b.q else a.q-b.q,
    a.ok && b.ok, fun h => by
      rw [Bool.and_eq_true] at h
      split
      · rename_i hb
        rw [isZero_sound hb,sub_zero]
        exact a.sound h.1
      split
      · rename_i ha
        rw [isZero_sound ha,zero_sub]
        exact (b.sound h.2).neg
      exact (a.sound h.1).sub (b.sound h.2)⟩

def sparseAcc (f : ℕ → Box) : ℕ → Box
  | 0 => 0
  | n+1 => sparseAdd (sparseAcc f n) (f n)

theorem sparseAcc_x (f : ℕ → Box) (n : ℕ) : (sparseAcc f n).x = ∑ i ∈ range n, (f i).x := by
  induction n with
  | zero => simp [sparseAcc]
  | succ n ih => rw [sparseAcc,sum_range_succ,← ih]; rfl

def sparseSum {n : ℕ} (f : Fin n → Box) : Box :=
  let p := sparseAcc (fun i => if hi : i < n then f ⟨i,hi⟩ else 0) n
  ⟨∑ i, (f i).x,p.q,p.ok,fun h => by
    have he := p.sound h
    dsimp only [p] at he
    rw [sparseAcc_x,← Fin.sum_univ_eq_sum_range] at he
    simpa only [dite_eq_left (Fin.isLt _)] using he⟩

end Erdos1045.Sine.Box
