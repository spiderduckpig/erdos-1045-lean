module

public import Diameter.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterSecantTicks48

@[expose] public section

noncomputable section

namespace Erdos1045.Box

variable {ι : Type*} [Fintype ι]

/-- A quadratic form in the coordinates of a finite real field. -/
def energy (H : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * f i * f j

def potential (H : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, H i j * f j

def pair (H : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i, f i * potential H g i

def IsSign (A : ℝ) (f : ι → ℝ) : Prop := ∀ i, f i = A ∨ f i = -A

def InBox (A : ℝ) (f : ι → ℝ) : Prop := ∀ i, |f i| ≤ A

def Symmetric (H : ι → ι → ℝ) : Prop := ∀ i j, H i j = H j i

def Positive (H : ι → ι → ℝ) : Prop := ∀ f, 0 ≤ energy H f

variable {H : ι → ι → ℝ} {f g : ι → ℝ} {A : ℝ}

omit [Fintype ι] in
theorem IsSign.inBox (hf : IsSign A f) (hA : 0 ≤ A) : InBox A f := by
  intro i
  rcases hf i with h | h <;> simp [h, abs_of_nonneg hA]

theorem pair_eq (H : ι → ι → ℝ) (f g : ι → ℝ) :
    pair H f g = ∑ i, ∑ j, H i j * f i * g j := by
  unfold pair potential
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pair_self (H : ι → ι → ℝ) (f : ι → ℝ) : pair H f f = energy H f :=
  pair_eq H f f

theorem Symmetric.pair_comm (h : Symmetric H) (f g : ι → ℝ) :
    pair H f g = pair H g f := by
  rw [pair_eq, pair_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

theorem pair_add_left (H : ι → ι → ℝ) (f g k : ι → ℝ) :
    pair H (f + g) k = pair H f k + pair H g k := by
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pair_sub_left (H : ι → ι → ℝ) (f g k : ι → ℝ) :
    pair H (f - g) k = pair H f k - pair H g k := by
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pair_add_right (H : ι → ι → ℝ) (f g k : ι → ℝ) :
    pair H f (g + k) = pair H f g + pair H f k := by
  simp only [pair, potential, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pair_sub_right (H : ι → ι → ℝ) (f g k : ι → ℝ) :
    pair H f (g - k) = pair H f g - pair H f k := by
  simp only [pair, potential, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem energy_neg (H : ι → ι → ℝ) (f : ι → ℝ) : energy H (-f) = energy H f := by
  simp [energy]

theorem energy_scale (H : ι → ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    energy H (fun i => c * f i) = c ^ 2 * energy H f := by
  simp only [energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Symmetric.energy_add (h : Symmetric H) (f g : ι → ℝ) :
    energy H (f + g) = energy H f + 2 * pair H g f + energy H g := by
  rw [← pair_self, pair_add_left, pair_add_right, pair_add_right,
    h.pair_comm f g, pair_self, pair_self]
  ring

theorem Symmetric.energy_sub (h : Symmetric H) (f g : ι → ℝ) :
    energy H (f - g) = energy H f - 2 * pair H g f + energy H g := by
  rw [← pair_self, pair_sub_left, pair_sub_right, pair_sub_right,
    h.pair_comm f g, pair_self, pair_self]
  ring

theorem Symmetric.support (h : Symmetric H) (hp : Positive H) (f g : ι → ℝ) :
    2 * pair H g f - energy H f ≤ energy H g := by
  have h₀ := hp (f - g)
  rw [h.energy_sub] at h₀
  linarith

/-- A supporting corner of the box, chosen by the signs of the potential. -/
def corner (H : ι → ι → ℝ) (A : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  if 0 ≤ potential H f i then A else -A

theorem corner_sign (H : ι → ι → ℝ) (A : ℝ) (f : ι → ℝ) : IsSign A (corner H A f) := by
  intro i
  unfold corner
  split <;> simp

theorem pair_corner (H : ι → ι → ℝ) (A : ℝ) (f : ι → ℝ) :
    pair H (corner H A f) f = A * ∑ i, |potential H f i| := by
  rw [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ potential H f i
  · simp [corner, h, abs_of_nonneg h]
  · simp [corner, h, abs_of_neg (lt_of_not_ge h)]

theorem InBox.pair_le (hg : InBox A g) (H : ι → ι → ℝ) (f : ι → ℝ) :
    pair H g f ≤ A * ∑ i, |potential H f i| := by
  rw [pair, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)))

theorem Symmetric.energy_le_corner (h : Symmetric H) (hp : Positive H) (hf : InBox A f) :
    energy H f ≤ energy H (corner H A f) := by
  have h₀ := h.support hp f (corner H A f)
  have h₁ := hf.pair_le H f
  rw [pair_self] at h₁
  rw [pair_corner] at h₀
  linarith

theorem Symmetric.box_upper (h : Symmetric H) (hp : Positive H) {B : ℝ}
    (hb : ∀ g, IsSign A g → energy H g ≤ B) (hf : InBox A f) : energy H f ≤ B :=
  (h.energy_le_corner hp hf).trans (hb _ (corner_sign _ _ _))

theorem Symmetric.potential_bound (h : Symmetric H) (hp : Positive H) {B : ℝ}
    (hb : ∀ g, IsSign A g → energy H g ≤ B) (f : ι → ℝ) :
    2 * A * (∑ i, |potential H f i|) ≤ B + energy H f := by
  have h₀ := (h.support hp f _).trans (hb _ (corner_sign H A f))
  rw [pair_corner] at h₀
  linarith

end Erdos1045.Box
