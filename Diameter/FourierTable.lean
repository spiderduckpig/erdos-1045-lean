module

public import Diameter.FourierGridA

/-!
# Coverage of the short-prefix tests
-/

@[expose] public section

namespace Erdos1045.Spectral.Grid

theorem block_get {start stride count i : ℕ} (h : block start stride count = true)
    (hi : i < count) : test (start + stride * i) = true := by
  induction count with
  | zero => omega
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with he|hl
    · rw [he]
      exact h.1
    exact ih h.2 hl

private theorem block_one {start count n : ℕ} (h : block start 1 count = true)
    (h₁ : start ≤ n) (h₂ : n < start + count) : test n = true := by
  simpa only [one_mul, Nat.add_sub_of_le h₁] using
    block_get h (show n - start < count by omega)

theorem test_high {n : ℕ} (hn : 128 ≤ n) (hu : n ≤ 256) : test n = true := by
  by_cases h : n < 192
  · by_cases h₁ : n < 160
    · by_cases h₂ : n < 144
      · exact block_one checked_128 hn h₂
      · exact block_one checked_144 (by omega) h₁
    · by_cases h₂ : n < 176
      · exact block_one checked_160 (by omega) h₂
      · exact block_one checked_176 (by omega) h
  · by_cases h₁ : n < 224
    · by_cases h₂ : n < 208
      · exact block_one checked_192 (by omega) h₂
      · exact block_one checked_208 (by omega) h₁
    · by_cases h₂ : n < 240
      · exact block_one checked_224 (by omega) h₂
      · by_cases h₃ : n < 256
        · exact block_one checked_240 (by omega) h₃
        · rw [show n = 256 by omega]
          exact checked_256

theorem test_odd {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 256) (ho : Odd n) : test n = true := by
  by_cases h : 128 ≤ n
  · exact test_high h hu
  obtain ⟨k,hk⟩ := ho
  have ht := block_get checked_13 (show k-6 < 58 by omega)
  rwa [show 13 + 2 * (k-6) = n by omega] at ht

end Erdos1045.Spectral.Grid
