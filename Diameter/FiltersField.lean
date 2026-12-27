module

public import Diameter.FiltersGeo
public import Diameter.FiltersPriced
public import Diameter.FiltersRates
public import Diameter.TailAngularFilter
import Diameter.BuildAfterBaseGreen

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Tail Frozen

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem polarity_sq (s : Fin n → Bool) (i : Fin n) : polarity s i ^ 2 = 1 := by
  unfold polarity
  split <;> norm_num

omit [NeZero n] in
theorem abs_polarity (s : Fin n → Bool) (i : Fin n) : |polarity s i| = 1 := by
  unfold polarity
  split <;> norm_num

theorem mean_shift (f : Fin n → ℝ) :
    mean (fun i => f (i+1)) = mean f := by
  rw [mean, mean]
  exact congrArg (fun a => (n:ℝ)⁻¹*a) (Equiv.sum_comp (Equiv.addRight 1) f)

theorem rms_shift {f : Fin n → ℝ} {a : ℝ} (hf : RMS f a) :
    RMS (fun i => f (i+1)) a := by
  exact ⟨hf.pos, (mean_shift (fun i => (f i)^2)).trans_le hf.sq⟩

theorem rms_mid {f : Fin n → ℝ} {a : ℝ} (hf : RMS f a) :
    RMS (fun i => (f i + f (i+1))/2) a := by
  have he := (hf.add (rms_shift hf)).smul (by norm_num : 0 ≤ (1:ℝ)/2)
  simpa only [one_div, inv_mul_eq_div, show (a+a)/2 = a by ring] using he

variable {s : Fin n → Bool} {θ : Fin n → ℝ} {Y : ZMod n → ℂ}
  {τ δ g e o t S P ξ v W J : ℝ}

theorem vertical_rms (hy : RMS (transverse Y) (P+ξ+v*W))
    (hr : RMS (omegaField (fun i => 1-cos (θ i))) (t*o*S)) :
    RMS (vertical s θ Y) (P+ξ+v*W+t*o*S) := by
  refine (hy.abs_list.add hr.abs_list).major (fun i => ?_)
  rw [vertical]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_polarity, one_mul]

theorem crossing_at {G H : ℝ} (r : Rates n G H) (h : CrossingData s θ Y τ δ)
    (ha : τ+δ ≤ 0.088) (he : 0.501*(τ+δ) ≤ e) (hd : 0 ≤ δ)
    (i : Fin n) :
    ∃ χ : ℝ, Crossing (θ i) (θ (i+1)) χ (cos (π/n)) (eps n) (vertical s θ Y i) δ e ∧
      eps n * (polarity s i * (radial Y i - Box.field s i) -
      omegaField (fun j => sin (θ j)) i) = residual (θ i) (θ (i+1)) χ (cos (π/n)) := by
  obtain ⟨χ,h₁,h₂,h₃,h₄⟩ := h.actual i
  have hc : |χ| ≤ τ+δ := by
    rw [← abs_sub_comm] at h₁
    linarith only [abs_sub_le χ (θ i) 0, h₁, h.turn i,
      show |χ-0| = |χ| by simp, show |θ i-0| = |θ i| by simp]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : 0 < sin (π/n) := pos_of_mul_pos_right
    (by linarith only [r.left] : 0 < 2*(n:ℝ)*sin (π/n)) (by positivity)
  exact ⟨χ, ⟨r.cos, cos_le_one _, by unfold eps; positivity, by linarith only [h.turn i,ha,hd],
    by linarith only [h.turn (i+1), ha,hd], hc.trans ha, by linarith only [hc,he],
    h₁,h₂,h₃⟩, h₄⟩

def Slots (s : Fin n → Bool) (t u J : Fin n → ℝ) (δ e ε : ℝ) : Prop :=
  ∀ i,
    |ε*(polarity s i * u i - omegaField t i)| ≤
      0.503*δ*(|t i|+|t (i+1)|) + ε*e*|J i| ∧
    |ε*(polarity s i * u i - omegaField t i)| ≤
      ((t (i+1) - t i)/2)^2 + 0.011*((t i^2+t (i+1)^2)/2) +
      1.003*ε*|((t i+t (i+1))/2)*J i| + 1.003*ε^2/4*J i^2

theorem slots_of_crossing {G H : ℝ} (r : Rates n G H) (h : CrossingData s θ Y τ δ)
    (ha : τ+δ ≤ 0.088) (he : 0.501*(τ+δ) ≤ e) (hd : 0 ≤ δ) :
    Slots s (fun i => sin (θ i)) (fun i => radial Y i - Box.field s i)
      (vertical s θ Y) δ e (eps n) := by
  intro i
  obtain ⟨χ,hc,he⟩ := crossing_at r h ha he hd i
  rw [he]
  exact ⟨hc.linear, hc.quadratic⟩

namespace Slots

variable {a O ε : ℝ} {T u j : Fin n → ℝ} (hc : Slots s T u j δ e ε)

include hc

theorem rms (hp : 0 ≤ ε) (hd : 0 ≤ δ) (he : 0 ≤ e)
    (ht : RMS T a) (ho : RMS (omegaField T) O) (hj : RMS j J) :
    RMS (fun i => ε * u i) (ε*O+1.006*δ*a+ε*e*J) := by
  have hs := (ht.abs_list.add (rms_shift ht.abs_list)).smul
    (show 0 ≤ 0.503*δ by positivity)
  rw [show 0.503*δ*(a+a) = 1.006*δ*a by ring] at hs
  refine (((ho.abs_list.smul hp).add hs).add (hj.abs_list.smul
    (mul_nonneg hp he))).major (fun i => ?_)
  have hi := (hc i).1
  rw [mul_sub] at hi
  have h := abs_sub_le (ε*(polarity s i*u i)) (ε*omegaField T i) 0
  rw [sub_zero, sub_zero, abs_mul ε (polarity s i*u i), abs_mul (polarity s i) (u i),
    abs_polarity, one_mul, abs_mul ε (omegaField T i), abs_of_nonneg hp] at h
  rw [abs_mul, abs_of_nonneg hp]
  linarith only [h,hi]

theorem potential (hp : 0 ≤ ε) (hg : 0 ≤ g) (hs : ∀ i, |Box.T (Box.field s) i| ≤ g)
    (ht : RMS T a) (ho : RMS (omegaField T) O) (hj : RMS j J) :
    ε * mean (fun i => Box.T (Box.field s) i * u i) ≤
      ε * mean (fun i => Sample.potential s i * omegaField T i) +
      g*((O/n)^2 + 0.011*a^2 + 1.003*ε*(a*J) + 1.003*ε^2/4*J^2) := by
  let F := Box.T (Box.field s)
  let D := fun i => ε*(polarity s i * u i - omegaField T i)
  have hd (i : Fin n) :
      ε*(F i * u i) - ε*(Sample.potential s i * omegaField T i) ≤ g*|D i| := by
    have hid : Sample.potential s i = polarity s i * F i := rfl
    rw [hid, show ε*(F i * u i) - ε*(polarity s i * F i * omegaField T i) =
        polarity s i * F i * D i by
      unfold D
      linear_combination -(ε * F i * u i) * (polarity_sq s i)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_polarity, one_mul]
    exact mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)
  have hv : mean (fun i => ((T (i+1) - T i)/2)^2) ≤ (O/n)^2 := by
    have hn : (n:ℝ) ≠ 0 := NeZero.ne _
    have hi (i : Fin n) : ((T (i+1) - T i)/2)^2 =
        (1/(n:ℝ)^2) * (omegaField T i)^2 := by unfold omegaField; field_simp
    simp only [hi, mean_mul]
    refine (mul_le_mul_of_nonneg_left ho.sq (by positivity : 0 ≤ 1/(n:ℝ)^2)).trans_eq ?_
    ring
  have hw : mean (fun i => (T i^2 + T (i+1)^2)/2) ≤ a^2 := by
    simp only [div_eq_inv_mul, mean_mul, mean_add, mean_shift (fun i => T i ^ 2)]
    linarith only [ht.sq,(rms_shift ht).sq]
  have he : mean (fun i => |D i|) ≤
      (O/n)^2 + 0.011*a^2 + 1.003*ε*(a*J) + 1.003*ε^2/4*J^2 := by
    apply (mean_le (fun i => (hc i).2)).trans
    rw [mean_add, mean_add, mean_add, mean_mul, mean_mul, mean_mul]
    exact add_le_add (add_le_add (add_le_add hv
      (mul_le_mul_of_nonneg_left hw (by norm_num)))
      (mul_le_mul_of_nonneg_left ((rms_mid ht).prod hj) (by positivity)))
      (mul_le_mul_of_nonneg_left hj.sq (by positivity))
  have hu := mean_le hd
  rw [mean_sub, mean_mul, mean_mul, mean_mul] at hu
  exact (sub_le_iff_le_add'.mp (hu.trans (mul_le_mul_of_nonneg_left he hg)))

end Slots
end Erdos1045.Filters
