module

public import Diameter.Defs
public import Diameter.RegularFilter
public import Diameter.RegularSlope
public import Diameter.FiltersPriced
import Diameter.BuildGroup0312

@[expose] public section

noncomputable section

namespace Erdos1045.Filters.Band

variable {q : Band ℝ} {n : ℕ} [NeZero n] {G H τ δ b R L P : ℝ} {s : Fin n → Bool}

theorem Valid.effective (h : q.Valid n G H τ δ b R L) (hn : 6 ≤ n) (he : Even n)
    (rates : Rates n G H) (hp : P^2 = 2 * ‖Tail.first (Box.field s)‖ ^ 2)
    (hl : q.lo ≤ P) (hu : P ≤ q.hi) : q.Effective s P := by
  obtain ⟨_, hV, hT, hvar⟩ := coarse hn he rates h.positive s hp
  have hG := h.positive
  have hK : 0 ≤ q.K := zero_le_one.trans h.odd.weight
  have hA := rates.low
  have hb := pow_le_pow_left₀ hA.le rates.high 2
  have hP := h.lo₀.trans hl
  have hPl := pow_le_pow_left₀ h.lo₀ hl 2
  have hPu := pow_le_pow_left₀ hP hu 2
  refine ⟨hu, ?_, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h.fourth
    linarith only [mul_le_mul_of_nonneg_left hV hK,
      mul_le_mul_of_nonneg_left hb (mul_nonneg hK hG),
      mul_nonneg (sub_nonneg.mpr h.mass) (sub_nonneg.mpr hPu)]
  · intro i
    apply le_of_sq_le_sq _ h.g₀
    rw [sq_abs]
    exact (hT i).trans ((mul_le_mul_of_nonneg_left
      (sub_le_sub hb hPl) (sq_nonneg H)).trans h.operator)
  · intro t S hS _ht hω
    have ho := h.o₀
    have hv := potential_sd (by positivity : 0 ≤ G * Box.amplitude n / 2) hvar hω
    refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.slope hS)
    linarith only [mul_le_mul_of_nonneg_left rates.high
      (show 0 ≤ G * q.o * (n:ℝ) * S by positivity)]

theorem Valid.score_upper (h : q.Valid n G H τ δ b R L) (hn : 6 ≤ n) (he : Even n)
    (rates : Rates n G H) (hp : P^2 = 2 * ‖Tail.first (Box.field s)‖ ^ 2)
    (hl : q.lo ≤ P) : Box.score s ≤ G * (1.572^2 - q.lo^2) / 2 := by
  have hV := (coarse hn he rates h.positive s hp).2.1
  exact hV.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_left₀ rates.low.le rates.high 2)
      (pow_le_pow_left₀ h.lo₀ hl 2)) h.positive) zero_le_two)

theorem Valid.target_bound (h : q.Valid n G H τ δ b R L) (hn : 6 ≤ n) (he : Even n)
    (rates : Rates n G H) (hp : P^2 = 2 * ‖Tail.first (Box.field s)‖ ^ 2)
    (hl : q.lo ≤ P) {B : ℝ} (hb : 0.245 ≤ B) :
    q.target + 0.3 ≤ L ∨ q.target ≤ (n:ℝ)^2 * (B - Box.score s) :=
  h.goal.imp_right fun hu => hu.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hb (h.score_upper hn he rates hp hl)) (sq_nonneg _))

end Erdos1045.Filters.Band
