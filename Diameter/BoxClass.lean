module

public import Diameter.Defs
public import Diameter.BoxTransfer
import Diameter.BuildAfterEvenTrialLog

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word

/-- Scaled loss relative to the explicit palindromic triple. -/
def loss {m : ℕ} (s : Fin (2 * m) → Bool) : ℝ := scaledGain s (canonical m)

theorem loss_trans {m : ℕ} (s t : Fin (2 * m) → Bool) :
    loss s = scaledGain s t + loss t := by
  unfold loss scaledGain
  ring

/-- An oriented three-run list, recorded in increasing order of its lengths. -/
structure Sorted {m : ℕ} [NeZero m] (s : Fin (2 * m) → Bool) (r u t : ℕ) : Prop where
  pos : 0 < r
  left : r ≤ u
  right : u ≤ t
  total : r + u + t = m
  runs : Runs s r t ∨ Runs s t r

/-- The runner-up run lengths, with either orientation of their cyclic order. -/
def Runner {m : ℕ} [NeZero m] (s : Fin (2 * m) → Bool) : Prop :=
  ∃ r u, Sorted s r u (r + 2)

def runner (m : ℕ) : Fin (2 * m) → Bool := triple m (width m - 1) (width m + 1)

def variance (m a b c : ℕ) : ℝ :=
  ((a : ℝ) - m / 3) ^ 2 + ((b : ℝ) - m / 3) ^ 2 + ((c : ℝ) - m / 3) ^ 2

def HasVariance {m : ℕ} [NeZero m] (s : Fin (2 * m) → Bool) (v : ℝ) : Prop :=
  ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = m ∧ Runs s a b ∧ variance m a b c ≤ v

variable {m a b c r u t : ℕ} [NeZero m] {s : Fin (2 * m) → Bool}

theorem loss_balanced (hs : Balanced s) : loss s = 0 := by
  simp [loss, scaledGain, score_of_balanced hs]

theorem sort_runs (h : Runs s a b) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = m) :
    ∃ u, Sorted s (min a (min b c)) u (max a (max b c)) := by
  have h' := h.rotate hs
  have h'' := h'.rotate (show b + c + a = m by omega)
  have cases₆ : a ≤ b ∧ b ≤ c ∨ a ≤ c ∧ c ≤ b ∨ b ≤ a ∧ a ≤ c ∨
      b ≤ c ∧ c ≤ a ∨ c ≤ a ∧ a ≤ b ∨ c ≤ b ∧ b ≤ a := by omega
  rcases cases₆ with h₀ | h₀ | h₀ | h₀ | h₀ | h₀
  · rw [show min a (min b c) = a by omega, show max a (max b c) = c by omega]
    exact ⟨b, ha, h₀.1, h₀.2, hs, Or.inr h''⟩
  · rw [show min a (min b c) = a by omega, show max a (max b c) = b by omega]
    exact ⟨c, ha, h₀.1, h₀.2, by omega, Or.inl h⟩
  · rw [show min a (min b c) = b by omega, show max a (max b c) = c by omega]
    exact ⟨a, hb, h₀.1, h₀.2, by omega, Or.inl h'⟩
  · rw [show min a (min b c) = b by omega, show max a (max b c) = a by omega]
    exact ⟨c, hb, h₀.1, h₀.2, by omega, Or.inr h⟩
  · rw [show min a (min b c) = c by omega, show max a (max b c) = b by omega]
    exact ⟨a, hc, h₀.1, h₀.2, by omega, Or.inr h'⟩
  · rw [show min a (min b c) = c by omega, show max a (max b c) = a by omega]
    exact ⟨b, hc, h₀.1, h₀.2, by omega, Or.inl h''⟩

theorem Sorted.anti (h : Sorted s r u t) : Anti s :=
  h.runs.elim Runs.anti Runs.anti

theorem Sorted.balanced (h : Sorted s r u t) (ht : t ≤ r + 1) : Balanced s := by
  obtain ⟨hr, hl, hu, hs, h | h⟩ := h
  · exact ⟨r, t, u, by unfold Lengths; omega, h⟩
  · exact ⟨t, r, u, by unfold Lengths; omega, h⟩

theorem Sorted.variance_le (h : Sorted s r u t) {k : ℕ} (hk : t ≤ r + k) :
    HasVariance s (2 * (k : ℝ) ^ 2 / 3) := by
  obtain ⟨hr, hl, hu, hs, h⟩ := h
  have hs' : (r : ℝ) + u + t = m := by exact_mod_cast hs
  have hl' : (r : ℝ) ≤ u := by exact_mod_cast hl
  have hu' : (u : ℝ) ≤ t := by exact_mod_cast hu
  have hk' : (t : ℝ) ≤ r + k := by exact_mod_cast hk
  have h₁ := mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu')
  have h₂ : ((t : ℝ) - r) ^ 2 ≤ (k : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  rcases h with h | h
  · refine ⟨r, t, u, hr, by omega, by omega, by omega, h, ?_⟩
    unfold variance
    rw [← hs']
    linarith
  · refine ⟨t, r, u, by omega, hr, by omega, by omega, h, ?_⟩
    unfold variance
    rw [← hs']
    linarith

theorem Sorted.transfer (h : Sorted s r u t) (ht : r + 2 ≤ t) :
    ∃ i, (Runs (switch s i) (r + 1) (t - 1) ∨ Runs (switch s i) (t - 1) (r + 1)) ∧
      scaledGain s (switch s i) = transferGain m r (t - 1) := by
  obtain ⟨hr, hl, hu, hs, h | h⟩ := h
  · obtain ⟨i, h₁, h₂⟩ := transfer_right (b := t - 1)
      (show Runs s r (t - 1 + 1) by rw [show t - 1 + 1 = t by omega]; exact h) (by omega)
    exact ⟨i, Or.inl h₁, h₂⟩
  · obtain ⟨i, h₁, h₂⟩ := transfer_left (b := t - 1)
      (show Runs s (t - 1 + 1) r by rw [show t - 1 + 1 = t by omega]; exact h) (by omega)
    exact ⟨i, Or.inr h₁, h₂⟩

theorem Sorted.step (h : Sorted s r u t) (ht : r + 2 ≤ t) :
    ∃ i r' u' t', Sorted (switch s i) r' u' t' ∧ r ≤ r' ∧ t' ≤ t ∧
      t' - r' < t - r ∧ t ≤ t' + 1 ∧ r' ≤ r + 1 ∧
      scaledGain s (switch s i) = transferGain m r (t - 1) := by
  obtain ⟨i, hi, he⟩ := h.transfer ht
  obtain ⟨hr, hl, hu, hs, _⟩ := h
  rcases hi with hi | hi
  · obtain ⟨u', h'⟩ := sort_runs (c := u) hi (by omega) (by omega) (by omega) (by omega)
    exact ⟨i, _, u', _, h', by omega, by omega, by omega, by omega, by omega, he⟩
  · obtain ⟨u', h'⟩ := sort_runs (c := u) hi (by omega) (by omega) (by omega) (by omega)
    exact ⟨i, _, u', _, h', by omega, by omega, by omega, by omega, by omega, he⟩

theorem Sorted.gap_two (h : Sorted s r u (r + 2)) : loss s = price m (width m) := by
  obtain ⟨i, hi, he⟩ := h.transfer le_rfl
  obtain ⟨hr, hl, hu, hs, _⟩ := h
  have hh : width m = r + 1 := by unfold width; omega
  have hi' : Runs (switch s i) (r + 1) (r + 1) := by simpa using hi
  have hb : Balanced (switch s i) :=
    ⟨r + 1, r + 1, u, by unfold Lengths; omega, hi'⟩
  rw [loss_trans s (switch s i), he, loss_balanced hb, add_zero, hh]
  exact transferGain_succ m r

theorem Runner.gap (h : Runner s) : loss s = price m (width m) := by
  obtain ⟨_, _, h⟩ := h
  exact h.gap_two

theorem runner_spec (hm : 5 ≤ m) : Runner (runner m) := by
  have he : width m - 1 + 2 = width m + 1 := by unfold width; omega
  refine ⟨width m - 1, m - 2 * width m, ?_⟩
  rw [he]
  refine ⟨?_, ?_, ?_, ?_, Or.inl ⟨0, fun i => by rw [add_zero]; rfl⟩⟩ <;>
    unfold width <;> omega

theorem runner_gap (hm : 5 ≤ m) :
    ((2 * m : ℕ) : ℝ) ^ 2 * (score (canonical m) - score (runner m)) =
    -32 * amplitude (2 * m) ^ 2 * kernel (2 * m) (width m) :=
  (runner_spec hm).gap

end Erdos1045.Box
