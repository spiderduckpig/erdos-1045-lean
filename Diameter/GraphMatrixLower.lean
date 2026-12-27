module

public import Diameter.SmallBound

/-!
# Lower triangular certificate for symmetric interval forms
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open SecantMatrix Finset

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- Allocate the same amount of possible residual error to each off-diagonal
entry. The diagonal pays for the other entries in its row, with one unit left. -/
def lowerRow (A : ι → ι → Box) (Z : ι → τ → ℤ) (b t : ℕ) (r : ι → ℕ) (i : ι) : Bool :=
  decide (∀ j, r j ≤ r i → (A i j).ok = true ∧
    ((if i = j then (Fintype.card ι : ℤ) * t + 1 else 0) - t) ≤
      margin (decide (i = j)) ((A i j).bounds b) (gram Z i j))

theorem lower_sound {A : ι → ι → Box} {Z : ι → τ → ℤ} {b t : ℕ} {r : ι → ℕ}
    (h : ∀ i, lowerRow A Z b t r i = true) {m : ι → ι → ℝ}
    (hs : ∀ i j, m i j = m j i) (he : ∀ i j, (A i j).x = m i j) : NegDef m := by
  simp only [lowerRow,decide_eq_true_eq] at h
  let B := fun i j => (if r j ≤ r i then A i j else A j i).bounds b
  refine negDef_of_passes (b := (b:ℤ)) (Z := Z) (B := B) hs ?_ ?_
  · intro i j
    push_cast
    by_cases hij : r j ≤ r i
    · rw [← he]
      simpa only [B,ite_eq_left hij] using Box.bounds_sound b _ (h i j hij).1
    · rw [hs i j,← he]
      simpa only [B,ite_eq_right hij] using Box.bounds_sound b _ (h j i (le_of_not_ge hij)).1
  intro i
  have hm (j : ι) :
      ((if i = j then (Fintype.card ι : ℤ) * t + 1 else 0) - t) ≤
        margin (decide (i = j)) (B i j) (gram Z i j) := by
    by_cases hij : r j ≤ r i
    · simpa only [B,ite_eq_left hij] using (h i j hij).2
    · have hn : i ≠ j := by intro heq; subst j; exact hij le_rfl
      simpa only [B,ite_eq_right hij,hn,Ne.symm hn,gram_symm Z i j] using
        (h j i (le_of_not_ge hij)).2
  refine lt_of_lt_of_le ?_ (sum_le_sum (s := univ) fun j _ => hm j)
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  omega

namespace BForm

variable {d k : ℕ} {a : BForm d k}

def number (i : Option (Fin d)) : ℕ := i.elim 0 (fun j => j.val+1)

def losing_lower (a : BForm d k) (x : Box) (Z : Option (Fin d) → τ → ℤ) (b t : ℕ) : Bool :=
  a.chargeOK && decide (∀ i, lowerRow (a.aug x) Z b t number i = true)

def winning_lower (a q : BForm d k) (Z : Fin d → τ → ℤ) (b t : ℕ) : Bool :=
  a.chargeOK && decide (∀ i, lowerRow (a+q).m Z b t Fin.val i = true)

theorem losing_lower_of_rows {x : Box} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (h : a.chargeOK = true) (hr : ∀ i, lowerRow (a.aug x) Z b t number i = true) :
    a.losing_lower x Z b t = true :=
  Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true hr⟩

theorem winning_lower_of_rows {q : BForm d k} {Z : Fin d → τ → ℤ} {b t : ℕ}
    (h : a.chargeOK = true) (hr : ∀ i, lowerRow (a+q).m Z b t Fin.val i = true) :
    a.winning_lower q Z b t = true :=
  Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true hr⟩

theorem losing_lower_sound {w : Box} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (h : a.losing_lower w Z b t = true) (x : Fin d → ℝ) (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Form.val x u a.real < w.x := by
  simp only [losing_lower,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Form.exclude (lower_sound h.2 (a.aug_symm w) (a.aug_real w)) (charge_sound h.1) hu

theorem winning_lower_sound {q : BForm d k} {Z : Fin d → τ → ℤ} {b t : ℕ}
    (h : a.winning_lower q Z b t = true) (x : Fin d → ℝ) (u : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : dot a.real.g x ≤ quad q.real.m x)
    (hl : a.real.c ≤ Form.val x u a.real) : x = 0 := by
  simp only [winning_lower,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Form.sharp rfl hg (lower_sound h.2 (a+q).symm (fun _ _ => rfl)) (charge_sound h.1) hu hl

end BForm

namespace Frame

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} (f : Frame d k) (l : Plan k)

theorem exclude_lower (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.verified l = true) {μ : ℚ} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (hm : (f.budget l).losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  rw [← boxLevel_x]
  exact (f.major l p hc hi hf ht hn h).trans_lt
    (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Frame
end Erdos1045.Sine
