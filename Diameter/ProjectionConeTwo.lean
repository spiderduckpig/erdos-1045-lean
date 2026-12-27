module

public import Diameter.ProjectionConeScalar
import Diameter.BuildAfterFrozenChain

/-!
# The exceptional second harmonic of the cone estimate

The opposite-layer rank-one term suffices on a single interval for every
even order at least 128.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Real Spectral

variable {n : ℕ}

theorem u_three_bounds (hn : 128 ≤ n) : 2.99 ≤ u n 3 ∧ u n 3 ≤ 3 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hs := (sine_pos (by decide : 0 < 1) (by omega : 1 < n)).ne'
  have he : u n 3 = 3 - 4 * sin (π/n)^2 := by
    rw [u, div_eq_iff hs, sine, sine, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show π*3/n = 3*(π/n) by ring, sin_three_mul]
    ring
  have ht : (π/n)^2 ≤ (0.025:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr (by linarith [pi_lt_d4])) 2
  rw [he]
  constructor <;> linarith only [sq_nonneg (sin (π/n)),ht, sin_sq_le_sq (x := π/n)]

theorem second_g_bounds (hn : 128 ≤ n) :
    0.32 ≤ g n 2 ∧ g n 2 ≤ 0.34 ∧ 0.32 ≤ b n 3 ∧ b n 3 ≤ 0.34 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hu := u_pos (by decide : 0 < 3) (by omega : 3 < n)
  have h₁ : u n 1 = 1 := div_self (sine_pos (by decide) (by omega : 1 < n)).ne'
  have hu' := u_three_bounds hn
  have hg : 0.32 ≤ g n 2 := by
    rw [g, ite_eq_left ⟨by decide,by omega⟩]
    norm_num [h₁]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hn',mul_le_mul_of_nonneg_left hu'.2 hp.le]
  have hb : b n 3 ≤ 0.34 := by
    rw [b, div_le_iff₀ (by positivity)]
    push_cast
    linarith only [hn',mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hu'.1 2) hp.le]
  have he : g n 2 ≤ b n 3 := g_le_b (by decide : 2 ≤ 2) (by omega)
  exact ⟨hg,he.trans hb,hg.trans he,hb⟩

variable [NeZero n]

theorem second_q_bounds (hn : 128 ≤ n) :
    0.99 ≤ b n (n-2+1) ∧ b n (n-2+1) ≤ 1 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h₁ : u n 1 = 1 := div_self (sine_pos (by decide) (by omega : 1 < n)).ne'
  rw [show n-2+1 = n-1 by omega,b,u_reflect (by omega : 1 ≤ n),h₁,
    Nat.cast_sub (by omega), Nat.cast_one, sub_sub_cancel, one_pow, mul_one, mul_one,
    le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

theorem second_layer (hn : 128 ≤ n) (he : Even n) :
    0.33 ≤ layerA n 2 (n/2) ∧ layerA n 2 (n/2) ≤ 0.34 ∧
    0.66 ≤ -layerB n 2 (n/2) ∧ -layerB n 2 (n/2) ≤ 0.67 := by
  have h₁ := (sine_pos (by decide : 0 < 1) (by omega : 1 < n)).ne'
  have h₃ := (sine_pos (by decide : 0 < 3) (by omega : 3 < n)).ne'
  have hn' : (n:ℝ) ≠ 0 := NeZero.ne _
  have hs : sine n (n/2) = 1 := by
    have hm : 2*((n/2:ℕ):ℝ) = n := by
      obtain ⟨m,hm⟩ := he
      exact_mod_cast (show 2*(n/2)=n by omega)
    rw [sine, show π*((n/2:ℕ):ℝ)/n = π/2 by field_simp; linarith, sin_pi_div_two]
  have ht : sine n (n/2*3) = -1 := by
    unfold sine at hs ⊢
    rw [Nat.cast_mul, Nat.cast_ofNat, show π * (((n/2:ℕ):ℝ)*3) / n =
      3 * (π*((n/2:ℕ):ℝ)/n) by ring, sin_three_mul, hs]
    norm_num
  have hr : R n 3 (n/2) = -(1/u n 3) := by
    rw [R,ite_eq_right (by decide),hs,ht,u]
    field_simp
  have hr' : R n 1 (n/2) = 1 := by
    rw [R,ite_eq_right (by decide),Nat.mul_one,hs,one_mul,mul_one,div_self h₁]
  have hu := u_pos (by decide : 0 < 3) (by omega : 3 < n)
  have hL : 0.33 ≤ 1/u n 3 := (le_div_iff₀ hu).mpr (by linarith [(u_three_bounds hn).2])
  have hU : 1/u n 3 ≤ 0.34 := (div_le_iff₀ hu).mpr (by linarith [(u_three_bounds hn).1])
  simp only [layerA, layerB, show 2+1 = (3:ℕ) by decide, show 2-1 = (1:ℕ) by decide,hr,hr']
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith⟩

private theorem second_scalar {p q t v A B x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y)
    (hp : 0.32 ≤ p) (hp' : p ≤ 0.34) (hq : 0.99 ≤ q) (hq' : q ≤ 1)
    (ht : 0.32 ≤ t) (ht' : t ≤ 0.34) (hv : 0 ≤ v) (hv' : v ≤ 0.016)
    (ha : 0.33 ≤ A) (ha' : A ≤ 0.34) (hb : 0.66 ≤ -B) (hb' : -B ≤ 0.67) :
    let Y := (p+q-2*t)/4
    let W := Y+t-v
    let Z := (p-q)/4
    (1.145*Y-0.455*W)*x + 2*(1.145-0.455)*Z*z + (1.145*W-0.455*Y)*y ≤
      0.35*y + (A^2*x + 2*A*B*z + B^2*y)/2 := by
  let Y := (p+q-2*t)/4
  let W := Y+t-v
  let Z := (p-q)/4
  have h₁ : 0.02 ≤ A^2/2 - (1.145*Y-0.455*W) := by
    unfold W Y
    linarith only [hp',hq',ht,hv',pow_le_pow_left₀ (by norm_num) ha 2]
  have h₂ : 0.02 ≤ 0.35 + B^2/2 - (1.145*W-0.455*Y) := by
    unfold W Y
    linarith only [hp',hq',ht',hv,pow_le_pow_left₀ (by norm_num) hb 2]
  have h₃ : |0.69*Z - A*B/2| ≤ 0.02 := by
    unfold Z
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hp,hq',mul_le_mul ha hb (by norm_num) (by linarith)]
    · linarith only [hp',hq,mul_le_mul ha' hb' (by linarith) (by norm_num)]
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs, sq (0.02:ℝ)] at h₄
  have h₅ := covariance_bound (by norm_num) (by norm_num) h₄ hx hy hz
  dsimp
  unfold W Y at h₁ h₂
  unfold Z at h₅
  linarith only [mul_le_mul_of_nonneg_right h₁ hx,mul_le_mul_of_nonneg_right h₂ hy,h₅]

theorem coneQuad_two (hn : 128 ≤ n) (he : Even n)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    coneQuad n 2 x y z ≤ coneJ n 2 * y +
      (layerA n 2 (n/2)^2*x + 2*layerA n 2 (n/2)*layerB n 2 (n/2)*z +
        layerB n 2 (n/2)^2*y)/2 := by
  have hn' : 128 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : 2/(n:ℝ) ≤ 0.016 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
  obtain ⟨ht,ht',hp,hp'⟩ := second_g_bounds hn
  obtain ⟨hq,hq'⟩ := second_q_bounds hn
  obtain ⟨ha,ha',hb,hb'⟩ := second_layer hn he
  rw [show coneJ n 2 = 0.35 by norm_num [coneJ,min_eq_left (by omega : 2 ≤ n-2)]]
  exact second_scalar hx hy hz hp hp' hq hq' ht ht' (by positivity) hv ha ha' hb hb'

end Erdos1045.Projection
