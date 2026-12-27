module

public import Diameter.Defs
public import Diameter.BoxExchange

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset
open scoped Fin.NatCast

/-- Widths w and v of consecutive uncertain intervals with starting points a apart. -/
structure Span (m a w v : ℕ) : Prop where
  pos : 0 < w
  narrow : 12 * (w - 1) < m
  gap : w < a
  distances : Between m (a - w) (a + v)

structure KernelTest (m : ℕ) : Prop where
  far : FarBound m
  near_pos : ∀ i : ℕ, 12 * i < m → 0 ≤ kernel (2 * m) i
  near_mono : ∀ i j : ℕ, i ≤ j → 12 * j < m → kernel (2 * m) j ≤ kernel (2 * m) i
  far_mono : ∀ i j : ℕ, Far m i → Far m j → i ≤ j → kernel (2 * m) i ≤ kernel (2 * m) j

theorem last_block (F : ℕ → Bool) (w : ℕ) :
    (∃ i ≤ w, ∀ k < w, F k = true ↔ k < i) ∨
    ∃ u v, u < v ∧ v < w ∧ F u = false ∧ (∀ k, u < k → k ≤ v → F k = true) ∧
      ∀ k, v < k → k < w → F k = false := by
  let P := (range w).filter fun k => F k = true
  by_cases hp : P.Nonempty
  · let v := P.max' hp
    obtain ⟨hv, he⟩ := mem_filter.mp (P.max'_mem hp)
    have hvw : v < w := mem_range.mp hv
    have hend (k : ℕ) (hk : v < k) (hk' : k < w) : F k = false := by
      by_contra! h
      have hk'' : F k = true := by simpa using h
      exact hk.not_ge (P.le_max' k (mem_filter.mpr ⟨mem_range.mpr hk', hk''⟩))
    let N := (range v).filter fun k => F k = false
    by_cases hn : N.Nonempty
    · let u := N.max' hn
      obtain ⟨hu, he'⟩ := mem_filter.mp (N.max'_mem hn)
      refine Or.inr ⟨u, v, mem_range.mp hu, hvw, he', ?_, hend⟩
      intro k h₀ h₁
      rcases h₁.eq_or_lt with h | h
      · rw [h]
        exact he
      by_contra! h'
      have hk : F k = false := by simpa using h'
      exact h₀.not_ge (N.le_max' k (mem_filter.mpr ⟨mem_range.mpr h, hk⟩))
    · refine Or.inl ⟨v + 1, by omega, fun k hk => ⟨?_, ?_⟩⟩
      · intro h
        exact Nat.lt_succ_of_le (P.le_max' k (mem_filter.mpr ⟨mem_range.mpr hk, h⟩))
      · intro h
        by_cases heq : k = v
        · rw [heq]
          exact he
        by_contra! h'
        exact hn ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using h'⟩⟩
  · refine Or.inl ⟨0, Nat.zero_le _, fun k hk => ⟨?_, by omega⟩⟩
    intro he
    exact False.elim (hp ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, he⟩⟩)

variable {m a b c w y z : ℕ} [NeZero m]

/-- Three uncertain intervals in one half-period, with the first one descending. -/
structure Window (s : Fin (2 * m) → Bool) (a b c w y z : ℕ) : Prop where
  anti : Anti s
  total : a + b + c = m
  first : Span m a w y
  second : Span m b y z
  third : Span m c z w
  minus : ∀ k : ℕ, w ≤ k → k < a → s (k : Fin (2 * m)) = false
  plus : ∀ k : ℕ, a + y ≤ k → k < a + b → s (k : Fin (2 * m)) = true
  last : ∀ k : ℕ, a + b + z ≤ k → k < m → s (k : Fin (2 * m)) = false

variable {s : Fin (2 * m) → Bool}

theorem Window.flux_le (h : Window s a b c w y z) (hk : KernelTest m)
    {u v : ℕ} (huv : u < v) (hvw : v < w) (hu : s (u : Fin (2 * m)) = false)
    (hp : ∀ k : ℕ, u < k → k ≤ v → s (k : Fin (2 * m)) = true)
    (hn : ∀ k : ℕ, v < k → k < w → s (k : Fin (2 * m)) = false)
    (j : ℕ) (huj : u ≤ j) (hjv : j < v) :
    flux (weights m j) (signs s) m ≤
      -0.332 + 2 * weights m j (u + 1) - 2 * weights m j (v + 1) := by
  have hw := h.first.gap
  have h₀ := h.first.narrow
  have hy := h.second.gap
  have hz := h.third.gap
  have ht := h.total
  have hF₁ (i : ℕ) (hi : a ≤ i) (hi' : i < a + y + 1) :
      Far m (i - (j + 1)) ∧ weights m j i = kernel (2 * m) (↑(i - (j + 1)) : ℤ) := by
    refine ⟨h.first.distances _ (by omega) (by omega), ?_⟩
    rw [weights, show (j : ℤ) + 1 - i = -(↑(i - (j + 1)) : ℤ) by omega, kernel_neg]
  have hF₂ (i : ℕ) (hi : a + b ≤ i) (hi' : i < a + b + z + 1) :
      Far m (m + j + 1 - i) ∧ weights m j i = -kernel (2 * m) (↑(m + j + 1 - i) : ℤ) := by
    refine ⟨h.third.distances _ (by omega) (by omega), ?_⟩
    rw [weights, show (j : ℤ) + 1 - i = (↑(m + j + 1 - i) : ℤ) - m by omega,
      kernel_sub_half]
  apply flux_drop (a := a) (b := a + y + 1) (c := a + b) (d := a + b + z + 1)
    huv (by omega) (by omega) (by omega) (by omega) (by omega)
    (signs_lower s) rfl (by simp [signs, hu])
  · rintro (_ | k) h₁ h₂
    · omega
    · simp [signs, hp k (by omega) (by omega)]
  · rintro (_ | k) h₁ h₂
    · omega
    · have e : s (k : Fin (2 * m)) = false := by
        by_cases h' : k < w
        · exact hn k (by omega) h'
        · exact h.minus k (by omega) (by omega)
      simp [signs, e]
  · rintro (_ | k) h₁ h₂
    · omega
    · simp [signs, h.plus k (by omega) (by omega)]
  · rintro (_ | k) h₁ h₂
    · omega
    · simp [signs, h.last k (by omega) (by omega)]
  · rw [weights, show (j : ℤ) + 1 - ↑(0 : ℕ) = (↑(j + 1) : ℤ) by omega]
    exact hk.near_pos _ (by omega)
  · obtain ⟨h₁, h₂⟩ := hF₁ (a + y + 1 - 1) (by omega) (by omega)
    rw [h₂]
    exact (hk.far _ h₁).le
  · obtain ⟨h₁, h₂⟩ := hF₂ (a + b) (by omega) (by omega)
    rw [h₂]
    linarith [hk.far _ h₁]
  · intro i _ hi
    rw [weights, weights,
      show (j : ℤ) + 1 - i = (↑(j + 1 - i) : ℤ) by omega,
      show (j : ℤ) + 1 - ↑(i + 1) = (↑(j - i) : ℤ) by omega]
    exact hk.near_mono _ _ (by omega) (by omega)
  · intro i hi hi'
    obtain ⟨h₁, h₂⟩ := hF₁ i hi (by omega)
    obtain ⟨h₃, h₄⟩ := hF₁ (i + 1) (by omega) hi'
    rw [h₂, h₄]
    exact hk.far_mono _ _ h₁ h₃ (by omega)
  · intro i hi hi'
    obtain ⟨h₁, h₂⟩ := hF₂ i hi (by omega)
    obtain ⟨h₃, h₄⟩ := hF₂ (i + 1) (by omega) hi'
    rw [h₂, h₄]
    exact neg_le_neg (hk.far_mono _ _ h₃ h₁ (by omega))

theorem Window.initial_or_exchange (h : Window s a b c w y z) (hk : KernelTest m) :
    (∃ i ≤ w, ∀ k : ℕ, k < w → (s (k : Fin (2 * m)) = true ↔ k < i)) ∨
    ∃ t, ShortMove s t ∧ 13 < scaledGain s t := by
  rcases last_block (fun k => s (k : Fin (2 * m))) w with h' | ⟨u, v, huv, hvw, hu, hp, hn⟩
  · exact Or.inl h'
  have h₀ := h.first.narrow
  have h₁ := h.third.gap
  have ht := h.total
  have hu' : signs s (u + 1) = -1 := by simp [signs, hu]
  have hv' : signs s (v + 1) = 1 := by simp [signs, hp v huv le_rfl]
  have hx : signs s m = -1 := by
    have hm := NeZero.pos m
    conv_lhs => arg 2; rw [show m = m - 1 + 1 by omega]
    simp [signs, h.last (m - 1) (by omega) (by omega)]
  refine Or.inr ⟨_, short_of_block huv (by omega) hu' hv', ?_⟩
  exact exchange_block h.anti huv (by omega) hu' hv' hx (h.flux_le hk huv hvw hu hp hn)

end Erdos1045.Box
