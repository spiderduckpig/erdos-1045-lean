module

public import Diameter.ProjectionRadixTape

/-!
# Combining local enclosures of a quadratic certificate

A slice records interval bounds on the coefficients in a consecutive group
of rows. Summing these short intervals is enough for the final definiteness
test. Each group can thus be checked in a separate kernel reduction.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Slice

open SecantMatrix SecantMatrix.Fixed

variable {d k : ℕ} {a b : PForm d k} {α : Type*}

structure Spec where
  C : ℕ → ℤ
  R : ℤ

def witness (w : ℕ) : Spec := ⟨signedDigit 64 w,8⟩

instance : Add Spec := ⟨fun p q => ⟨fun i => p.C i + q.C i,p.R+q.R⟩⟩

def Covers (a : PForm d k) (w : Spec) : Prop :=
  ∀ i : Radix.Cell d k,
    Holds ⟨w.C (Radix.order d k i).val,w.R⟩ 1000000000 (a.source.cells i)

def test (v : Ball) (s : ℕ) (c r : ℤ) : Bool :=
  decide (|1000000000 * v.c - (s : ℤ) * c| + 1000000000 * v.r ≤ (s : ℤ) * r)

theorem test_sound {v : Ball} {s : ℕ} {c r : ℤ} {x : ℝ} (hs : 0 < s)
    (hv : Holds v s x) (h : test v s c r = true) :
    Holds ⟨c,r⟩ 1000000000 x := by
  have hr : |1000000000 * (v.c : ℝ) - (s:ℝ)*c| + 1000000000*v.r ≤ (s:ℝ)*r := by
    exact_mod_cast (show |1000000000 * v.c - (s:ℤ) * c| + 1000000000 * v.r ≤
      (s:ℤ)*r from of_decide_eq_true h)
  change |1000000000 * x - (c:ℝ)| ≤ (r:ℝ)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs : (0:ℝ) < s)
  have hh : |(s:ℝ)| = s := Nat.abs_cast s
  rw [← hh,← abs_mul,hh]
  rw [show (s:ℝ) * (1000000000*x-c) =
      (1000000000*v.c - (s:ℝ)*c) + 1000000000*((s:ℝ)*x-v.c) by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (le_refl _) ?_) hr)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1000000000)]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

def check (a : PForm d k) (w : Spec) : Bool :=
  a.code.valid && allRows (fun i => test (a.tape.cell i) a.tape.s (w.C i) w.R) (Radix.width d k)

variable {u v : Spec}

theorem verify (h : check a u = true) : Covers a u := by
  rw [check,Bool.and_eq_true] at h
  intro i
  exact test_sound a.scale_pos (PForm.cell_sound h.1 i)
    (allRows_sound h.2 _ (Radix.order d k i).isLt)

def total (g : α → PForm d k) (L : List α) : PForm d k :=
  PForm.total fun i : Fin L.length => g (L.get i)

theorem total_cells (g : α → PForm d k) (L : List α) (i : Radix.Cell d k) :
    (total g L).source.cells i = (L.map fun x => (g x).source.cells i).sum := by
  rw [list_sum]
  rcases i with i | i | ⟨i,j⟩ | i <;> rfl

theorem Covers.add (ha : Covers a u) (hb : Covers b v) : Covers (a+b) (u+v) := by
  intro i
  have he : (a+b).source.cells i = a.source.cells i + b.source.cells i := by
    rcases i with i | i | ⟨i,j⟩ | i <;> rfl
  rw [he]
  exact (ha i).add (hb i)

theorem Covers.append {g : α → PForm d k} {A B : List α}
    (ha : Covers (total g A) u) (hb : Covers (total g B) v) :
    Covers (total g (A++B)) (u+v) := by
  intro i
  rw [total_cells,List.map_append,List.sum_append,← total_cells,← total_cells]
  exact (ha i).add (hb i)

def entry {c r : ℤ} {x : ℝ} (h : Holds ⟨c,r⟩ 1000000000 x) : Box :=
  ⟨x,⟨((c-r:ℤ):ℚ)/1000000000,((c+r:ℤ):ℚ)/1000000000⟩,true,fun _ => by
    change |1000000000 * x - (c:ℝ)| ≤ (r:ℝ) at h
    rw [abs_le] at h
    simp only [QI.Holds,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_add,Rat.cast_sub,Int.cast_add,Int.cast_sub,
      div_le_iff₀ (by norm_num : (0:ℝ) < 1000000000),
      le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000)]
    constructor <;> linarith only [h.1,h.2]⟩

def Covers.form (h : Covers a u) : BForm d k :=
  ⟨entry (h (.inl 0)),fun i => entry (h (.inr (.inl i))),
    fun i j => entry (h (.inr (.inr (.inl (i,j))))),
    fun i => entry (h (.inr (.inr (.inr i)))),a.source.symm⟩

@[simp] theorem Covers.form_real (h : Covers a u) : h.form.real = a.asForm.real := rfl

end Erdos1045.Sine.Slice
