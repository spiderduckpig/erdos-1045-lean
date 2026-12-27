module

public import Diameter.Defs
public import Diameter.EvenTrialEdge
import Diameter.BuildAfterFourierPairEstimates

/-!
# Geometry of a half-periodic trial

The two arcs from an edge to its opposite have identical center increments.
A center difference at separation k can thus be estimated using at most a
quarter of the full polygon. The neighboring diameter inequalities come from
the radial and transverse projections at a single edge.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Real Spectral

variable {n m : ℕ} [NeZero n] {C : ZMod n → ℂ}

def sites (C : ZMod n → ℂ) (i : ZMod n) : ℂ := w i + (shrink n : ℂ) * C i

def trial (C : ZMod n → ℂ) (i : Fin n) : ℂ := sites C (ZMod.finEquiv n i)

theorem sites_diff (C : ZMod n → ℂ) (i j : ZMod n) :
    sites C i - sites C j = w i - w j + (shrink n : ℂ) * (C i - C j) := by
  unfold sites
  ring

private theorem offset_cases (hm : n = 2 * m) {P : ZMod n → ZMod n → Prop}
    (base : ∀ k : ℕ, k ≤ m → ∀ i, P k i)
    (flip : ∀ a i, P (-a) (i + a) → P a i) (a i : ZMod n) : P a i := by
  by_cases ha : a.val ≤ m
  · simpa only [ZMod.natCast_zmod_val] using base a.val ha i
  · let : NeZero a := ⟨by intro h; simp [h] at ha⟩
    have h : (-a).val ≤ m := by rw [ZMod.val_neg_of_ne_zero]; omega
    apply flip
    simpa only [ZMod.natCast_zmod_val] using base (-a).val h (i + a)

theorem EdgeBound.steps (hb : EdgeBound C) (hn : 128 ≤ n) (i : ZMod n) (k : ℕ) :
    ‖C (i + (k : ZMod n)) - C i‖ ≤ k * (2 * sin (π / n) * (1.6 / n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, add_mul, one_mul]
    calc
      _ ≤ ‖C (i + (k : ZMod n) + 1) - C (i + (k : ZMod n))‖ + ‖C (i + (k : ZMod n)) - C i‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [add_comm]; exact add_le_add ih (hb.edge_length hn _)

theorem EdgeBound.steps_back (hb : EdgeBound C) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) (i : ZMod n) {k : ℕ} (hk : k ≤ m) :
    ‖C (i + (k : ZMod n)) - C i‖ ≤ (m - k : ℕ) * (2 * sin (π / n) * (1.6 / n)) := by
  have h := hb.steps hn (i + (k : ZMod n)) (m - k)
  rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hk, hper, norm_sub_rev] at h
  exact h

omit [NeZero n] in
private theorem step_comparison (hn : 128 ≤ n) {d k : ℕ} (hd : d ≤ k)
    (hd' : 4 * d ≤ n) (hk : 2 * k ≤ n) :
    d * (2 * sin (π / n) * (1.6 / n)) ≤ 1.8 / n * (2 * sine n k) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ : π * d / n ≤ π / 4 := by
    rw [div_le_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left
      (show (4 : ℝ) * d ≤ n by exact_mod_cast hd') pi_pos.le]
  have h₂ : π * k / n ≤ π / 2 := by
    rw [div_le_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left
      (show (2 : ℝ) * k ≤ n by exact_mod_cast hk) pi_pos.le]
  have h₃ : π * d / n ≤ π * k / n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) pi_pos.le) hn₀.le
  have h₄ : 0.89 * (π * d / n) ≤ sine n k :=
    (quarter_sine (by positivity) h₁).trans
      (sin_le_sin_of_le_of_le_pi_div_two
        ((by linarith only [pi_pos] : -(π / 2) ≤ 0).trans (by positivity)) h₂ h₃)
  have h₅ : d * sin (π / n) ≤ π * d / n := by
    rw [mul_comm π, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sin_le (by positivity)) (by positivity)
  calc
    _ = 3.2 * (d * sin (π / n)) / n := by ring
    _ ≤ 1.8 * (2 * sine n k) / n := by
      apply div_le_div_of_nonneg_right _ hn₀.le
      linarith only [h₄, h₅, show 0 ≤ π * d / n by positivity]
    _ = _ := by ring

/-- A bound on all chord ratios from the one-step bound and half-periodicity. -/
theorem EdgeBound.chord_le (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) (a i : ZMod n) : ‖chord C a i‖ ≤ 1.8 / n := by
  refine offset_cases hm (P := fun a i => ‖chord C a i‖ ≤ 1.8 / n) ?_ ?_ a i
  · intro k hk j
    by_cases hk₀ : k = 0
    · simp only [hk₀, Nat.cast_zero, chord_zero, norm_zero]
      positivity
    have hkn : k < n := by omega
    have hpos := sine_pos (Nat.pos_of_ne_zero hk₀) hkn
    rw [chord, norm_div, chord_length hkn, div_le_iff₀ (by positivity)]
    by_cases h : 2 * k ≤ m
    · exact (hb.steps hn j k).trans (step_comparison hn le_rfl (by omega) (by omega))
    · exact (hb.steps_back hn hper j hk).trans (step_comparison hn (by omega) (by omega) (by omega))
  · intro b j h
    rwa [chord_reverse] at h

private theorem complementary_sine (hm : n = 2 * m) {k : ℕ} (hk : k ≤ m) :
    sine n k = cos (π * (m - k : ℕ) / n) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h : (n : ℝ) = 2 * m := by exact_mod_cast hm
  have he : π * (k : ℝ) / n = π / 2 - π * (m - k : ℕ) / n := by
    rw [Nat.cast_sub hk]
    field_simp
    linarith only [h]
  rw [sine, he, sin_pi_div_two_sub]

private theorem other_pair (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) (i : ZMod n) {k : ℕ} (hk : k + 2 ≤ m) :
    ‖sites C (i + (k : ZMod n)) - sites C i‖ ≤ 2 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have ht := shrink_mem hn'
  let j := m - k
  have hlo : 2 * π / n ≤ π * j / n := by
    rw [mul_comm 2 π]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (2 : ℝ) ≤ j by exact_mod_cast (show 2 ≤ j by unfold j; omega)) pi_pos.le) hn₀.le
  have hhi : π * j / n ≤ π / 2 := by
    rw [div_le_iff₀ hn₀]
    have h : (2 : ℝ) * j ≤ n := by exact_mod_cast (show 2 * j ≤ n by unfold j; omega)
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
  have hback : ‖C (i + (k : ZMod n)) - C i‖ ≤ 2 * (1.6 * (π * j / n) / n) := by
    refine (hb.steps_back hn hper i (show k ≤ m by omega)).trans ?_
    calc
      _ ≤ j * (2 * (π / n) * (1.6 / n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sin_le (by positivity)) (by norm_num))
            (by positivity)) (by positivity)
      _ = _ := by ring
  rw [sites_diff]
  refine (norm_add_le _ _).trans ?_
  rw [chord_length (show k < n by omega), complementary_sine hm (show k ≤ m by omega),
    norm_mul, Complex.norm_of_nonneg ht.1]
  have hh := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hback
  linarith only [hh, far_slack hn₀ hlo hhi]

theorem EdgeBound.diameter (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) (a i : ZMod n) :
    ‖sites C (i + a) - sites C i‖ ≤ 2 := by
  refine offset_cases hm (P := fun a i => ‖sites C (i + a) - sites C i‖ ≤ 2) ?_ ?_ a i
  · intro k hk j
    rcases (show k = m ∨ k + 1 = m ∨ k + 2 ≤ m by omega) with hk' | hk' | hk'
    · rw [hk', sites_diff, w_opposite hm, hper, sub_self, mul_zero, add_zero,
        show -w j - w j = -(2 * w j) by ring, norm_neg, norm_mul, Complex.norm_two, norm_w, mul_one]
    · have he : j + (k : ZMod n) = (j - 1) + m := by
        rw [← hk', Nat.cast_add, Nat.cast_one]
        abel
      rw [sites_diff, he, w_opposite hm, hper]
      have h := hb.neighbor hn (j - 1)
      rw [sub_add_cancel] at h
      rw [show -w (j - 1) - w j + (shrink n : ℂ) * (C (j - 1) - C j) =
        -(w j + w (j - 1) + (shrink n : ℂ) * (C j - C (j - 1))) by ring, norm_neg]
      exact h
    · exact other_pair hb hm hn hper j hk'
  · intro b j h
    rwa [add_neg_cancel_right, norm_sub_rev] at h

theorem EdgeBound.feasible (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) : Feasible (trial C) := by
  intro i j
  have h := hb.diameter hm hn hper (ZMod.finEquiv n i - ZMod.finEquiv n j) (ZMod.finEquiv n j)
  rwa [add_sub_cancel] at h

end Erdos1045.EvenTrial
