module

public import Diameter.FiltersField
public import Diameter.FiltersUsable

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Tail

theorem scale_radial {N ε δ o S ξ e J : ℝ}
    (hn : 0 < N) (he : 0 < ε) (hl : 6.27 ≤ N^2*ε) (hd : 0 ≤ δ) (hs : 0 ≤ S)
    (hr : ε*ξ ≤ ε*(o*S)+1.006*δ*(1.031*S/N)+ε*e*J) :
    N*ξ ≤ (o+1.006*δ*N*1.031/6.27)*(N*S)+e*(N*J) := by
  have hd' := mul_le_mul_of_nonneg_right hl (show 0 ≤ (1.006*δ*1.031/6.27)*S by positivity)
  have h := mul_le_mul_of_nonneg_left hr hn.le
  rw [show N*(ε*(o*S)+1.006*δ*(1.031*S/N)+ε*e*J) =
    N*ε*(o*S)+1.006*δ*1.031*S+N*ε*e*J by field_simp] at h
  apply le_of_mul_le_mul_left _ he
  linear_combination h + hd'

theorem scale_potential {N ε g o S J μ σ s : ℝ}
    (hn : 0 < N) (he : 0 < ε) (hl : 6.27 ≤ N^2*ε) (hu : N^2*ε ≤ 6.284)
    (hg : 0 ≤ g) (hs : N*σ ≤ s*S)
    (hp : ε*μ ≤ ε*σ+g*(((o*S)/N)^2+0.011*(1.031*S/N)^2+
      1.003*ε*(1.031*S/N*J)+1.003*ε^2/4*J^2)) :
    N^2*μ ≤ s*(N*S) + g*((o^2+0.011*1.031^2)/6.27*(N*S)^2 +
        1.003*1.031/N*(N*S)*(N*J)+1.003*6.284/4/N^2*(N*J)^2) := by
  have h₁ : N^2*(((o*S)/N)^2+0.011*(1.031*S/N)^2) ≤
      ε*((o^2+0.011*1.031^2)/6.27*(N*S)^2) := by
    rw [show N^2*(((o*S)/N)^2+0.011*(1.031*S/N)^2) =
      (o^2+0.011*1.031^2)*S^2 by field_simp]
    linear_combination mul_le_mul_of_nonneg_right hl
      (show 0 ≤ (o^2+0.011*1.031^2)/6.27*S^2 by positivity)
  have h₂ : N^2*(1.003*ε*(1.031*S/N*J)) =
      ε*(1.003*1.031/N*(N*S)*(N*J)) := by field_simp
  have h₃ : N^2*(1.003*ε^2/4*J^2) ≤ ε*(1.003*6.284/4/N^2*(N*J)^2) := by
    rw [show ε*(1.003*6.284/4/N^2*(N*J)^2) = ε*(1.003*6.284/4*J^2) by field_simp]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 1.003*ε/4*J^2 by positivity)]
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg N),
    mul_le_mul_of_nonneg_left hs (mul_pos hn he).le,
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂.le) h₃) hg]

variable {n : ℕ} [NeZero n] {G H τ δ b R P S W ξ : ℝ} {q : Band ℝ}
  {s : Fin n → Bool} {θ : Fin n → ℝ} {Y : ZMod n → ℂ}

theorem epsilon_data (r : Rates n G H) :
    0 < Frozen.eps n ∧ 6.27 ≤ (n:ℝ)^2*Frozen.eps n ∧ (n:ℝ)^2*Frozen.eps n ≤ 6.284 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have he : (n:ℝ)^2*Frozen.eps n = 2*n*sin (π/n) := by unfold Frozen.eps; field_simp
  have hl := r.left.trans_eq he.symm
  exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hl) (sq_nonneg _),
    hl, he.trans_le r.right⟩

theorem scaled_slots (r : Rates n G H) (hc : CrossingData s θ Y τ δ)
    (hq : q.Priced n G τ δ b R) (he : q.Usable s P)
    (ha : Angular (grid θ) τ q.t S)
    (ht : Frozen.RMS (transverse Y) (P+ξ+q.v*W))
    (hr : 0 ≤ ξ) (hr' : ξ^2 = mean (fun i => (radial Y i - Box.field s i)^2)) :
    let J := P+ξ+q.v*W+q.t*q.o*S
    0 ≤ (n:ℝ)*J ∧
    n*ξ ≤ (q.o+1.006*δ*n*1.031/6.27)*(n*S)+q.e*(n*J) ∧
    (n:ℝ)^2*mean (fun i => Box.T (Box.field s) i * (radial Y i - Box.field s i)) ≤
      q.s*(n*S) + q.g*((q.o^2+0.011*1.031^2)/6.27*(n*S)^2 +
        1.003*1.031/n*(n*S)*(n*J)+1.003*6.284/4/(n:ℝ)^2*(n*J)^2) := by
  obtain ⟨hsin,ho,hturn⟩ := angular_norms ha hq.o₀ hq.diff
  have hv := vertical_rms (s := s) ht hturn
  obtain ⟨hp,hl,hu⟩ := epsilon_data r
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have a := slots_of_crossing r hc hq.angles hq.tangent hq.delta
  have hi := a.rms hp.le hq.delta hq.e₀ hsin ho hv
  have hl' := hi.lower (mul_nonneg hp.le hr) (by
    rw [mul_pow, hr']
    simp only [mul_pow, mean_mul]
    exact le_rfl)
  exact ⟨mul_nonneg hn.le hv.pos, scale_radial hn hp hl hq.delta ha.norm hl',
    scale_potential hn hp hl hu hq.g₀ (he.slope _ S ha.norm hsin ho)
      (a.potential hp.le hq.g₀ he.operator hsin ho hv)⟩

end Erdos1045.Filters
