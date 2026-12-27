module

public import Diameter.GraphContact
import Diameter.BuildAfterGraphPairs

/-!
# Exact accounting of the logarithmic chord objective

Rows may split a noncontact across several estimates. Contact rows have
log length zero, so their cumulative weight is unrestricted.
-/

@[expose] public section

namespace Erdos1045.Sine

open Finset Fin.NatCast

variable {α : Type*} {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ}

def pairTotal (i j w : α → ℕ) (a b : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (if i x = a ∧ j x = b then w x else 0) + pairTotal i j w a b xs

def CoversTest (c : List ℕ) (rows : List α) (i j w : α → ℕ) (den : ℕ) : Bool :=
  (decide (0 < den) && rows.all (fun x => decide (j x < i x ∧ i x < c.sum))) &&
    (List.range c.sum).all (fun a => (List.range a).all (fun b =>
      Contact c a b || (pairTotal i j w a b rows == den)))

def rowIndex (n : ℕ) [NeZero n] (rows : List α) (f : α → ℕ) (k : Fin rows.length) : Fin n :=
  (f (rows.get k) : Fin n)

theorem pairTotal_eq (i j w : α → ℕ) (a b : ℕ) (rows : List α) :
    pairTotal i j w a b rows =
      ∑ k : Fin rows.length, if i (rows.get k) = a ∧ j (rows.get k) = b then
        w (rows.get k) else 0 := by
  let f (x : α) := if i x = a ∧ j x = b then w x else 0
  have he : pairTotal i j w a b rows = (rows.map f).sum := by
    induction rows with
    | nil => rfl
    | cons x xs ih => rw [pairTotal,ih,List.map_cons,List.sum_cons]
  rw [he,← List.ofFn_getElem_eq_map,List.sum_ofFn]
  rfl

namespace CoversTest

variable {rows : List α} {i j w : α → ℕ} {den : ℕ}

theorem den_pos (h : CoversTest c rows i j w den = true) : 0 < den :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem bounds (h : CoversTest c rows i j w den = true) (k : Fin rows.length) :
    j (rows.get k) < i (rows.get k) ∧ i (rows.get k) < c.sum :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).2 _ (List.get_mem rows k))

theorem total (h : CoversTest c rows i j w den = true) {a b : ℕ}
    (ha : a < c.sum) (hb : b < a) (hn : Contact c a b ≠ true) :
    pairTotal i j w a b rows = den := by
  have hh := (Bool.and_eq_true_iff.mp h).2
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at hh
  exact (hh a ha b hb).resolve_left hn

end CoversTest

namespace Chart

variable (d : Chart z)

theorem covers_sound (hc : List.ofFn d.c = c) (rows : List α) (i j w : α → ℕ) (den : ℕ)
    (h : CoversTest c rows i j w den = true) :
    Covers univ (rowIndex n rows i) (rowIndex n rows j)
      (fun k => (w (rows.get k) : ℝ) / den) d.slotsFn := by
  have hbd (k) : j (rows.get k) < i (rows.get k) ∧ i (rows.get k) < n := by
    rw [← d.word_sum hc]
    exact CoversTest.bounds h k
  have hi (k) : (rowIndex n rows i k).val = i (rows.get k) :=
    Fin.val_cast_of_lt (hbd k).2
  have hj (k) : (rowIndex n rows j k).val = j (rows.get k) :=
    Fin.val_cast_of_lt ((hbd k).1.trans (hbd k).2)
  constructor
  · intro k _
    rw [Fin.lt_def,hi,hj]
    exact (hbd k).1
  intro a b hb hn
  have hs := CoversTest.total h (a := a.val) (b := b.val) (by rw [d.word_sum hc]; exact a.isLt)
    hb (fun h' => hn (d.contact_sound hc a b h'))
  rw [pairTotal_eq] at hs
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast (CoversTest.den_pos h).ne'
  calc
    _ = ((∑ k : Fin rows.length, if i (rows.get k) = a.val ∧ j (rows.get k) = b.val
          then w (rows.get k) else 0 : ℕ) : ℝ) / den := by
      rw [Nat.cast_sum,sum_div]
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.ext_iff,hi,hj]
      split <;> simp
    _ = 1 := by rw [hs,div_self hd]

end Chart

end Erdos1045.Sine
