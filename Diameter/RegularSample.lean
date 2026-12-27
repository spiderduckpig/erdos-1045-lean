module

public import Diameter.Defs
public import Diameter.RegularSlope
public import Diameter.FiltersPriced
import Diameter.BuildGroup0312

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

theorem Sample.effective {m : ℕ} [NeZero m] {P G τ δ b R : ℝ} {a : Sample} {q : Band ℝ}
    (hq : q.Priced (2*m) G τ δ b R) (hp : 0 ≤ P)
    (hp' : P^2 = 2 * ‖Tail.first (Box.field (word m a.x))‖^2)
    (hv : a.PV m) (hd : a.TD m) (hi : (a.p:ℝ)/10000000 ≤ q.hi)
    (hg : (a.g:ℝ)/10000000 ≤ q.g)
    (hs : (if a.diff then (2*(m:ℝ))/2*1.031 else 2*(m:ℝ)*q.o) *
      ((a.d:ℝ)/10000000) ≤ q.s)
    (hf : (2*(m:ℝ)*q.x)^2 * (q.K*((a.v:ℝ)/10000000) + q.hi^2/2) ≤ q.F^2) :
    q.Effective (word m a.x) P := by
  have hP : P ≤ q.hi :=
    (le_of_sq_le_sq (hp'.trans_le hv.1) (by positivity)).trans hi
  have hK : 0 ≤ q.K := zero_le_one.trans hq.odd.weight
  obtain ⟨ho, hd⟩ := hd
  refine ⟨hP, ?_, fun i => (ho i).trans hg, ?_⟩
  · push_cast
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hf
    exact add_le_add (mul_le_mul_of_nonneg_left hv.2 hK)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hP 2) zero_le_two)
  · intro t S hS ht hω
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hd₀ : 0 ≤ (a.d:ℝ)/10000000 := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right hs hS)
    by_cases hdiff : a.diff = true
    · rw [ite_eq_left hdiff] at hd ⊢
      have hc := potential_diff hd₀ hd ht
      refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq ?_
      push_cast
      field_simp
    · rw [ite_eq_right hdiff] at hd ⊢
      have hc := potential_sd hd₀ hd hω
      refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq ?_
      push_cast
      ring

end Erdos1045.Filters
