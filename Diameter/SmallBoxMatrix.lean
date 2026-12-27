module

public import Diameter.SmallBoxArc

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open SecantMatrix Finset

def Box.bounds (b : ℕ) (a : Box) : Bounds :=
  ⟨-(a.q.ceilHi (b^2)),-(a.q.floorLo (b^2))⟩

theorem Box.bounds_sound (b : ℕ) (a : Box) (h : a.ok = true) :
    (a.bounds b).Holds (-((b:ℝ)^2) * a.x) := by
  have hc := (a.sound h).scaled (b^2)
  simp only [Bounds.Holds,bounds,Int.cast_neg]
  push_cast at hc
  constructor <;> linarith [hc.1,hc.2]

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

def matrixOK (a : ι → ι → Box) (Z : ι → τ → ℤ) (b : ℕ) :=
  decide (∀ i j, (a i j).ok = true) &&
    decide (Passes Z fun i j => (a i j).bounds b)

theorem matrix_sound {a : ι → ι → Box} {Z : ι → τ → ℤ} {b : ℕ}
    (h : matrixOK a Z b = true) {m : ι → ι → ℝ}
    (hs : ∀ i j, m i j = m j i) (he : ∀ i j, (a i j).x = m i j) : NegDef m := by
  simp only [matrixOK,Bool.and_eq_true,decide_eq_true_eq] at h
  refine negDef_of_passes (b := b) hs ?_ h.2
  intro i j
  rw [← he]
  push_cast
  exact Box.bounds_sound b _ (h.1 i j)

namespace BForm

variable {d k : ℕ}

def losing (a : BForm d k) (t : Box) (Z : Option (Fin d) → τ → ℤ) (b : ℕ) :=
  a.chargeOK && matrixOK (a.aug t) Z b

theorem losing_sound {a : BForm d k} {t : Box} {Z : Option (Fin d) → τ → ℤ} {b : ℕ}
    (h : a.losing t Z b = true) (x : Fin d → ℝ) (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Form.val x u a.real < t.x := by
  rw [losing,Bool.and_eq_true] at h
  exact Form.exclude (matrix_sound h.2 (a.aug_symm t) (a.aug_real t)) (charge_sound h.1) hu

def winning (a q : BForm d k) (Z : Fin d → τ → ℤ) (b : ℕ) :=
  a.chargeOK && matrixOK (a+q).m Z b

theorem winning_sound {a q : BForm d k} {Z : Fin d → τ → ℤ} {b : ℕ}
    (h : a.winning q Z b = true) (x : Fin d → ℝ) (u : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : dot a.real.g x ≤ quad q.real.m x)
    (hl : a.real.c ≤ Form.val x u a.real) : x = 0 := by
  rw [winning,Bool.and_eq_true] at h
  exact Form.sharp rfl hg (matrix_sound h.2 (a+q).symm (fun _ _ => rfl)) (charge_sound h.1) hu hl

end BForm

end Erdos1045.Sine
