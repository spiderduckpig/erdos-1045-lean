module

public import Diameter.Defs
public import Diameter.BoxWindow
public import Diameter.BoxConsequences

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {a b c w y z : ℕ}

def nextWindow (s : Fin (2 * m) → Bool) (a : ℕ) : Fin (2 * m) → Bool :=
  fun i => s (i + ((a : Fin (2 * m)) + half m))

theorem cast_half (m : ℕ) [NeZero m] : (m : Fin (2 * m)) = half m := by
  have hm := NeZero.pos m
  exact Fin.ext (by rw [Fin.val_natCast, val_half, Nat.mod_eq_of_lt (by omega)])

theorem nextWindow_apply (hs : Anti s) (a k : ℕ) :
    nextWindow s a (k : Fin (2 * m)) = !(s (↑(a + k) : Fin (2 * m))) := by
  rw [nextWindow, ← add_assoc, hs _, Nat.cast_add, add_comm (a : Fin (2 * m))]

theorem sign_wrap (hs : Anti s) {k : ℕ} (hk : m ≤ k) :
    s (k : Fin (2 * m)) = !(s (↑(k - m) : Fin (2 * m))) := by
  have h : (k : Fin (2 * m)) = (↑(k - m) : Fin (2 * m)) + half m := by
    rw [← cast_half, ← Nat.cast_add, Nat.sub_add_cancel hk]
  rw [h, hs _]

theorem Window.rotate (h : Window s a b c w y z) :
    Window (nextWindow s a) b c a y z w := by
  have ht := h.total
  refine ⟨h.anti.shift _, by omega, h.second, h.third, h.first, ?_, ?_, ?_⟩
  · intro k hk hk'
    rw [nextWindow_apply h.anti, h.plus _ (by omega) (by omega)]
    rfl
  · intro k hk hk'
    rw [nextWindow_apply h.anti, h.last _ (by omega) (by omega)]
    rfl
  · intro k hk hk'
    rw [nextWindow_apply h.anti, sign_wrap h.anti (by omega),
      h.minus _ (by omega) (by omega)]
    rfl

def NoExchange (s : Fin (2 * m) → Bool) : Prop :=
  ∀ t, ShortMove s t → scaledGain s t ≤ 13

theorem NoExchange.shift (h : NoExchange s) (k : Fin (2 * m)) :
    NoExchange (fun i => s (i + k)) := by
  intro t ht
  obtain ⟨u, hu, he⟩ := ShortMove.unshift k ht
  have h' := h u hu
  rw [scaledGain, he] at h'
  rw [scaledGain, score_shift]
  exact h'

theorem Window.initial (h : Window s a b c w y z) (hk : KernelTest m) (hn : NoExchange s) :
    ∃ i ≤ w, ∀ k : ℕ, k < w → (s (k : Fin (2 * m)) = true ↔ k < i) := by
  rcases h.initial_or_exchange hk with hi | ⟨t, ht, hg⟩
  · exact hi
  · exact False.elim (hg.not_ge (hn _ ht))

theorem Window.cuts (h : Window s a b c w y z) (hk : KernelTest m) (hn : NoExchange s) :
    ∃ i j l, i ≤ w ∧ j ≤ y ∧ l ≤ z ∧
      ∀ k : ℕ, k < m → (s (k : Fin (2 * m)) = true ↔
        k < i ∨ a + j ≤ k ∧ k < a + b + l) := by
  have h₁ : NoExchange (nextWindow s a) := hn.shift _
  have h₂ : NoExchange (nextWindow (nextWindow s a) b) := h₁.shift _
  obtain ⟨i, hi, hi'⟩ := h.initial hk hn
  obtain ⟨j, hj, hj'⟩ := h.rotate.initial hk h₁
  obtain ⟨l, hl, hl'⟩ := h.rotate.rotate.initial hk h₂
  have hw := h.first.gap
  have hy := h.second.gap
  have hz := h.third.gap
  have ht := h.total
  refine ⟨i, j, l, hi, hj, hl, ?_⟩
  intro k hkm
  by_cases h₀ : k < w
  · rw [hi' k h₀]
    omega
  by_cases h₀' : k < a
  · rw [h.minus k (by omega) h₀']
    simp
    omega
  by_cases h₃ : k < a + y
  · have hh := hj' (k - a) (by omega)
    rw [nextWindow_apply h.anti, show a + (k - a) = k by omega] at hh
    cases hsk : s (k : Fin (2 * m)) <;> simp [hsk] at hh ⊢ <;> omega
  by_cases h₄ : k < a + b
  · rw [h.plus k (by omega) h₄]
    simp
    omega
  by_cases h₅ : k < a + b + z
  · have hh := hl' (k - (a + b)) (by omega)
    rw [nextWindow_apply h.rotate.anti, nextWindow_apply h.anti, Bool.not_not,
      show a + (b + (k - (a + b))) = k by omega] at hh
    rw [hh]
    omega
  rw [h.last k (by omega) hkm]
  simp
  omega

theorem runs_of_cuts (hs : Anti s) {i j k : ℕ} (hi : i < j) (hj : j < k) (hk : k < m)
    (h : ∀ l : ℕ, l < m → (s (l : Fin (2 * m)) = true ↔ l < i ∨ j ≤ l ∧ l < k)) :
    Runs s (j - i) (k - j) := by
  apply Runs.of_neg_half hs (i : Fin (2 * m))
  intro l hl
  have he : l + (i : Fin (2 * m)) = (↑(l.val + i) : Fin (2 * m)) := by
    rw [Nat.cast_add, show (l.val : Fin (2 * m)) = l by
      apply Fin.ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt l.isLt]]
  rw [he]
  by_cases hli : l.val + i < m
  · apply sign_eq_iff.mpr
    rw [h _ hli]
    simp [run]
    omega
  · rw [sign_wrap hs (by omega)]
    have hh := (h (l.val + i - m) (by omega)).mpr (Or.inl (by omega))
    rw [hh]
    simp [run]
    omega

omit [NeZero m] in
theorem Span.ends (h : Span m a w y) (hy : 0 < y) :
    m < 4 * (a - w + 1) ∧ 12 * (a + y - 1) < 5 * m := by
  have hw := h.pos
  have ha := h.gap
  exact ⟨(h.distances (a - w + 1) (by omega) (by omega)).1,
    (h.distances (a + y - 1) (by omega) (by omega)).2⟩

omit [NeZero m] in
theorem Span.segment (h : Span m a w y) (hy : 0 < y) {i j : ℕ} (hi : i ≤ w) (hj : j ≤ y) :
    m < 4 * (a + j - i + 1) ∧ 12 * (a + j - i) < 5 * m + 12 := by
  have hh := h.ends hy
  have := h.gap
  omega

omit [NeZero m] in
theorem between_extremes
    (ha : m < 4 * (a + 1) ∧ 12 * a < 5 * m + 12)
    (hb : m < 4 * (b + 1) ∧ 12 * b < 5 * m + 12)
    (hc : m < 4 * (c + 1) ∧ 12 * c < 5 * m + 12) :
    Between m (min a (min b c)) (max a (max b c)) := by
  intro k hk hk'
  rw [min_lt_iff, min_lt_iff] at hk
  rw [lt_max_iff, lt_max_iff] at hk'
  constructor
  · rcases hk with h | h | h <;> omega
  · rcases hk' with h | h | h <;> omega

theorem Window.localTriple (h : Window s a b c w y z) (hk : KernelTest m)
    (hn : NoExchange s) : LocalTriple s := by
  obtain ⟨i, j, l, hi, hj, hl, hc⟩ := h.cuts hk hn
  have hw := h.first.gap
  have hy := h.second.gap
  have hz := h.third.gap
  have ht := h.total
  have hr := runs_of_cuts h.anti (by omega) (by omega) (by omega) hc
  obtain ⟨u, hu⟩ := sort_runs (c := c + i - l) hr (by omega) (by omega) (by omega) (by omega)
  have h₁ := h.first.segment h.second.pos hi hj
  have h₂ := h.second.segment h.third.pos hj hl
  have h₃ := h.third.segment h.first.pos hl hi
  refine ⟨_, _, _, hu, ?_⟩
  rw [show a + b + l - (a + j) = b + l - j by omega]
  exact between_extremes h₁ h₂ h₃

theorem Window.conclusion (h : Window s a b c w y z) (hk : KernelTest m) :
    ArcConclusion s := by
  by_cases hn : NoExchange s
  · exact Or.inl (h.localTriple hk hn)
  · unfold NoExchange at hn
    push Not at hn
    exact Or.inr hn

theorem ArcConclusion.unshift (k : Fin (2 * m)) (h : ArcConclusion (fun i => s (i + k))) :
    ArcConclusion s := by
  have hh {x y : ℕ} (hr : Runs (fun i => s (i + k)) x y) : Runs s x y := by
    obtain ⟨t, ht⟩ := hr
    exact ⟨t + k, fun i => by rw [← add_assoc]; exact ht i⟩
  rcases h with ⟨r, u, v, ⟨h₁,h₂,h₃,h₄,h₅⟩, hb⟩ | ⟨t, ht, hg⟩
  · exact Or.inl ⟨r, u, v, ⟨h₁,h₂,h₃,h₄,h₅.imp hh hh⟩, hb⟩
  · obtain ⟨t', ht', he⟩ := ShortMove.unshift k ht
    rw [scaledGain, score_shift] at hg
    exact Or.inr ⟨t', ht', by rw [scaledGain, he]; exact hg⟩

end Erdos1045.Box
