module

public import Diameter.SmallRow
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterMatrixPackedCheck

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset

inductive Extra (k : ℕ)
  | transfer (i j l : Fin k)
  | displace (i : Fin k) (j : ℕ)

structure Bonus (k : ℕ) where
  w : ℕ
  op : Extra k

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ}

def boxLevel (n : ℕ) (μ : ℚ) : Box :=
  let m := Box.exactRat n
  (Box.exactRat μ + m * m.log - m*(m-1) * (Box.exactRat 2).log) / Box.exactRat 2

@[simp] theorem boxLevel_x (n : ℕ) (μ : ℚ) : (boxLevel n μ).x = level n μ := by
  simp [boxLevel,level]

namespace Frame

variable (f : Frame d k)

def moved (i : Fin k) (j : ℕ) := (f.angle i).a * Box.exactRat ((j:ℚ)/100)

def bonusOK (b : Bonus k) : Bool :=
  match b.op with
  | .transfer i j l => decide (((f.keys j).slots ++ (f.keys l).slots).Perm (f.keys i).slots)
  | .displace i j => Box.lt 0 (f.moved i j) &&
      Box.lt (f.moved i j) (Box.pi / Box.exactRat 2)

def bonusForm (b : Bonus k) : BForm d k :=
  match b.op with
  | .transfer i j l => BSpan.splitCost f.angle i j l
  | .displace i j => BSpan.displace f.angle i (f.moved i j)

def added (B : List (Bonus k)) (den : ℕ) : BForm d k :=
  BForm.total fun i : Fin B.length =>
    BForm.scale (Box.exactRat ((B.get i).w/(den:ℚ))) (f.bonusForm (B.get i))

def basic (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :=
  f.bound R den + f.added B den

def basicOK (c : List ℕ) (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :=
  f.frameOK c && f.rowsOK c R den && B.all f.bonusOK

variable {f} {p : Chart z}

theorem key_split {a b e : List ℕ} (ha : a.Nodup) (hb : b.Nodup) (he : e.Nodup)
    (hp : (a++b).Perm e) (q : ℕ → ℝ) :
    keyAt q a + keyAt q b = keyAt q e := by
  simp only [keyAt,List.sum_toFinset q ha,List.sum_toFinset q hb,List.sum_toFinset q he,
    ← (hp.map q).sum_eq,List.map_append,List.sum_append,add_div]

namespace Supports

variable (h : f.Supports p c)
include h

theorem bonus_nonneg {b : Bonus k} (hb : f.bonusOK b = true) :
    0 ≤ f.eval p.t (f.bonusForm b) := by
  unfold bonusOK at hb
  unfold eval bonusForm
  cases h₀ : b.op with
  | transfer i j l =>
    rw [h₀,decide_eq_true_eq] at hb
    rw [BSpan.split_real]
    apply Span.val_split _ _ _ _ _ h.valid
    · rw [h.reference,h.reference,h.reference]
      exact key_split (h.legal_key _).1 (h.legal_key _).1 (h.legal_key _).1 hb _
    · rw [h.measured,h.measured,h.measured]
      exact key_split (h.legal_key _).1 (h.legal_key _).1 (h.legal_key _).1 hb p.q
  | displace i j =>
    rw [h₀] at hb
    have hl := Bool.and_eq_true_iff.mp hb
    rw [BSpan.displace_real]
    exact Span.val_displace _ _ _ (h.valid _) ⟨Box.lt_sound hl.1, by
      simpa only [Box.div_x,Box.pi_x,Box.rat_x,Rat.cast_ofNat] using Box.lt_sound hl.2⟩

theorem added_nonneg {B : List (Bonus k)} {den : ℕ} (hb : B.all f.bonusOK = true) :
    0 ≤ f.eval p.t (f.added B den) := by
  rw [eval,added,BForm.real_total,Form.val_total]
  refine sum_nonneg fun i _ => ?_
  rw [BForm.real_scale,Form.val_scale,Box.rat_x]
  exact mul_nonneg (by positivity) (h.bonus_nonneg (List.all_eq_true.mp hb _ (B.get_mem i)))

theorem basic_upper {R : List (Row k)} {B : List (Bonus k)} {den : ℕ}
    (hr : f.rowsOK c R den = true) (hb : B.all f.bonusOK = true)
    (hi : Function.Injective z) : F p.slotsFn ≤ f.eval p.t (f.basic R B den) := by
  rw [eval,basic,BForm.real_add,Form.val_add]
  exact (h.rows_upper hr hi).trans (le_add_of_nonneg_right (h.added_nonneg hb))

theorem lose {R : List (Row k)} {B : List (Bonus k)} {den : ℕ} {t : Box}
    {τ : Type*} [Fintype τ] {Z : Option (Fin d) → τ → ℤ} {b : ℕ}
    (hr : f.rowsOK c R den = true) (hb : B.all f.bonusOK = true)
    (hi : Function.Injective z) (hm : (f.basic R B den).losing t Z b = true) :
    F p.slotsFn < t.x :=
  (h.basic_upper hr hb hi).trans_lt
    (BForm.losing_sound hm _ _ (Span.remainder_nonneg _ _ h.valid))

end Supports

theorem triangle (p : Chart z) (hc : List.ofFn p.c = c) (hh : c.length = 3) :
    p.t ((c.take 1).sum) = π/3 ∧ p.t ((c.take 2).sum) = 2*π/3 := by
  have hl := (p.word_length hc).symm.trans hh
  have h₁ := p.block_sum_three hl 0 (by omega)
  have h₂ := p.block_sum_three hl 1 (by omega)
  rw [p.sum_interval (p.J_step 0 (by omega)).le,p.J_zero,p.t_zero,sub_zero,
    p.J_eq_take_of_word hc 1 (by omega)] at h₁
  rw [p.sum_interval (p.J_step 1 (by omega)).le,p.J_eq_take_of_word hc 1 (by omega),
    p.J_eq_take_of_word hc 2 (by omega)] at h₂
  exact ⟨h₁,by linarith⟩

end Frame

end Erdos1045.Sine
