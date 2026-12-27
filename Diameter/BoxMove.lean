module

public import Diameter.Defs
public import Diameter.Box
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Positivity
import Diameter.BuildAfterSecantTicks50

@[expose] public section

noncomputable section

namespace Erdos1045.Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → ι → ℝ} {f : ι → ℝ} {A : ℝ}

def spike (i : ι) (x : ℝ) : ι → ℝ := fun j => if i = j then x else 0

def flip (f : ι → ℝ) (i : ι) : ι → ℝ := fun j => if i = j then -f j else f j

omit [Fintype ι] in
theorem IsSign.flip (hf : IsSign A f) (i : ι) : IsSign A (Box.flip f i) := by
  intro j
  by_cases hij : i = j
  · rcases hf j with h | h <;> simp [Box.flip, hij, h]
  · simpa [Box.flip, hij] using hf j

omit [Fintype ι] in
theorem flip_eq_add (f : ι → ℝ) (i : ι) : flip f i = f + spike i (-2 * f i) := by
  funext j
  by_cases hij : i = j
  · subst j
    simp only [flip, spike, Pi.add_apply, ite_true]
    ring
  · simp [flip, spike, hij]

theorem pair_spike (H : ι → ι → ℝ) (f : ι → ℝ) (i : ι) (x : ℝ) :
    pair H (spike i x) f = x * potential H f i := by
  simp [pair, spike, ite_mul]

theorem potential_spike (H : ι → ι → ℝ) (i j : ι) (x : ℝ) :
    potential H (spike i x) j = H j i * x := by
  simp [potential, spike, mul_ite]

theorem energy_spike (H : ι → ι → ℝ) (i : ι) (x : ℝ) :
    energy H (spike i x) = H i i * x ^ 2 := by
  rw [← pair_self, pair_spike, potential_spike]
  ring

theorem Symmetric.energy_change (h : Symmetric H) (f : ι → ℝ) (i : ι) (x : ℝ) :
    energy H (f + spike i x) - energy H f =
      2 * x * potential H f i + H i i * x ^ 2 := by
  rw [h.energy_add, pair_spike, energy_spike]
  ring

theorem Symmetric.energy_flip (h : Symmetric H) (f : ι → ℝ) (i : ι) :
    energy H (flip f i) - energy H f =
      -4 * f i * potential H f i + 4 * H i i * f i ^ 2 := by
  rw [flip_eq_add, h.energy_change]
  ring

theorem Symmetric.energy_exchange (h : Symmetric H) (f : ι → ℝ) (i j : ι) (x : ℝ) :
    energy H (f + (spike i x - spike j x)) - energy H f =
      2 * x * (potential H f i - potential H f j) +
        (H i i + H j j - 2 * H i j) * x ^ 2 := by
  rw [h.energy_add, h.energy_sub, pair_sub_left, pair_spike, pair_spike,
    pair_spike, potential_spike, energy_spike, energy_spike, h j i]
  ring

theorem Symmetric.flip_gain (h : Symmetric H) {i : ι} {d : ℝ}
    (hi : f i = -A) (hA : 0 < A)
    (hpot : d / (4 * A) - H i i * A < potential H f i) :
    d < energy H (flip f i) - energy H f := by
  rw [h.energy_flip, hi]
  have h₀ := (div_lt_iff₀ (show 0 < 4 * A by positivity)).mp
    (show d / (4 * A) < potential H f i + H i i * A by linarith)
  linarith

theorem Symmetric.flip_cutoff (h : Symmetric H) (hf : IsSign A f) {B d : ℝ}
    (hb : ∀ g, IsSign A g → energy H g ≤ B) (hd : B - energy H f ≤ d)
    {i : ι} (hi : f i = -A) (hA : 0 < A) :
    potential H f i ≤ d / (4 * A) - H i i * A := by
  by_contra! hpot
  linarith [h.flip_gain hi hA hpot, hb _ (hf.flip i)]

theorem Symmetric.sign_of_max (h : Symmetric H) (hd : ∀ i, 0 < H i i)
    (hf : InBox A f) (hm : ∀ g, InBox A g → energy H g ≤ energy H f) :
    IsSign A f := by
  intro i
  rcases abs_le.mp (hf i) with ⟨hlo, hhi⟩
  by_contra! hi
  have h₁ : f i < A := lt_of_le_of_ne hhi hi.1
  have h₂ : -A < f i := lt_of_le_of_ne hlo (Ne.symm hi.2)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf i)
  have step : ∀ x : ℝ, f i + x = A ∨ f i + x = -A →
      2 * x * potential H f i + H i i * x ^ 2 ≤ 0 := by
    intro x hx
    rw [← h.energy_change]
    apply sub_nonpos.mpr
    apply hm
    intro j
    by_cases hji : i = j
    · subst j
      rcases hx with hx | hx <;> simp [spike, hx, abs_of_nonneg hA]
    · simpa [spike, hji] using hf j
  rcases le_total 0 (potential H f i) with hg | hg
  · have hv := step (A - f i) (Or.inl (by ring))
    have hp := mul_pos (hd i) (sq_pos_of_pos (sub_pos.mpr h₁))
    linarith [mul_nonneg (sub_pos.mpr h₁).le hg]
  · have hv := step (-A - f i) (Or.inr (by ring))
    have hp := mul_pos (hd i) (sq_pos_of_pos (sub_pos.mpr h₂))
    linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₂.le) hg]

end Erdos1045.Box
