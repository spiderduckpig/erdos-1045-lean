module

public import Diameter.FiltersLower
public import Diameter.FiltersOrientation
public import Diameter.BoxPrices

@[expose] public section

namespace Erdos1045.Filters.Local

open Box Grid Finset Real

def delta (t : Tables) : ℤ := (Grid.unit : ℤ) + t.c 3 - 1
def spread (t : Tables) : ℤ := t.w 3 - t.w 5 + 2

def excess (m limit : ℕ) (t : Tables) (p : List Price) : ℤ :=
  energyFloor m limit t p - (m : ℤ)^2 * (t.w 5 + 1)

/-- The coarse third-mode inequality and the adjacent projection test
combine to give a single comparison of integer products. -/
def thresholdCheck (m limit : ℕ) (t : Tables) (p : List Price) (target : ℕ) : Bool :=
  decide (0 ≤ delta t ∧ t.c 3 + 1 < (Grid.unit : ℤ) ∧ 0 ≤ spread t ∧
    4 * spread t * ((target : ℤ) + m)^2 < excess m limit t p * delta t * Grid.unit)

theorem scalar_threshold {u D H d P C T : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (he : H ≤ 2 * D * P) (hproj : d * P ≤ u * (2 * C^2))
    (hnum : 4 * D * T^2 < H * d * u) : T < u * C := by
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hd) hu
  have h₂ := mul_le_mul_of_nonneg_left hproj
    (show 0 ≤ 2 * D * u by positivity)
  have h₃ : 4 * D * T^2 < 4 * D * (u*C)^2 := by
    linarith only [hnum, h₁, h₂]
  by_contra! h
  have h₄ := pow_le_pow_left₀ (mul_nonneg hu hC) h 2
  exact (not_le.mpr h₃) (mul_le_mul_of_nonneg_left h₄ (by positivity))

theorem power_sigma {n : ℕ} (s : Fin n → Bool) (l : ℕ) :
    Box.power (field s) l = amplitude n ^ 2 * Box.power (sigma s) l := by
  have he (q : ℝ → ℝ) :
      (∑ i, q (wave n l i.val) * field s i) =
        amplitude n * ∑ i, q (wave n l i.val) * sigma s i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sigma_field]
    ring
  rw [Box.power, Box.power, he Real.cos, he Real.sin]
  ring

theorem coarse_energy {m scale : ℕ} (hm : 9 ≤ m) (s : Fin (2*m) → Bool) :
    (Grid.unit : ℝ) * (4 * (scale : ℝ) * (((2*m : ℕ) : ℝ)^2 * Box.score s)) ≤
    (m : ℝ)^2 * (Grid.unit * weight (2*m) scale 5) +
      2 * (Grid.unit * weight (2*m) scale 3 - Grid.unit * weight (2*m) scale 5) *
        ((m : ℝ)^2 * Box.power (sigma s) 3) := by
  have h := Box.score_coarse hm s
  rw [power_sigma] at h
  have hu : 0 ≤ (Grid.unit : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (sq_nonneg ((2*m : ℕ) : ℝ))) (by positivity)) hu).trans_eq ?_
  unfold weight
  push_cast
  ring

theorem excess_le {m scale limit x : ℕ} [NeZero m] {p : List Price} {t : Tables}
    (hm : 9 ≤ m) (ht : tablesCheck (2*m) scale t = true) (ha : Accurate m scale p)
    (hc : cost (fees m p) x ≤ limit) :
    (excess m limit t p : ℝ) ≤
      2 * (spread t : ℝ) * ((m : ℝ)^2 * Box.power (sigma (word m x)) 3) := by
  have h := (energyFloor_le ht ha hc).trans
    (coarse_energy (scale := scale) hm (word m x))
  have h₃ := abs_le.mp (tablesCheck_sound ht (show 3 < 2*m by omega)).1
  have h₅ := abs_le.mp (tablesCheck_sound ht (show 5 < 2*m by omega)).1
  have hw : Grid.unit * weight (2*m) scale 5 ≤ (t.w 5 : ℝ) + 1 := by linarith
  have hg : Grid.unit * weight (2*m) scale 3 - Grid.unit * weight (2*m) scale 5 ≤
      (spread t : ℝ) := by
    unfold spread
    push_cast
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hw (sq_nonneg (m : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg (m : ℝ))
    (Box.power_nonneg (sigma (word m x)) 3))
  rw [excess, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_add, Int.cast_one]
  linarith only [h, h₁, h₂]

theorem angle_error {m scale : ℕ} {t : Tables} (hm : 9 ≤ m)
    (ht : tablesCheck (2*m) scale t = true) :
    |(t.c 3 : ℝ) - Grid.unit * cos (stepAngle m)| ≤ 1 := by
  have h := (tablesCheck_sound ht (show 3 < 2*m by omega)).2
  have he : stepAngle m = 2 * (↑(3 : ℕ) : ℝ) / (↑(2*m : ℕ) : ℝ) * Real.pi := by
    unfold stepAngle Box.wave Box.angle
    push_cast
    ring
  rwa [he]

theorem thresholdCheck_sound {m scale limit target x : ℕ} [NeZero m] {t : Tables}
    {p : List Price} (hm : 9 ≤ m)
    (ht : tablesCheck (2*m) scale t = true) (ha : Accurate m scale p)
    (hc : cost (fees m p) x ≤ limit)
    (ho : Oriented (word m x))
    (hb : thresholdCheck m limit t p target = true) :
    (target : ℤ) ≤ projection m t x := by
  obtain ⟨hd, hu, hg, hnum⟩ := of_decide_eq_true hb
  have hunit : 0 < (Grid.unit : ℝ) := by unfold Grid.unit; positivity
  have hc₃ : (t.c 3 : ℝ) + 1 < (Grid.unit : ℝ) := by exact_mod_cast hu
  have hd' : 0 ≤ (delta t : ℝ) := by exact_mod_cast hd
  have hg' : 0 ≤ (spread t : ℝ) := by exact_mod_cast hg
  have hnum' : 4 * (spread t : ℝ) * ((target : ℝ) + m)^2 <
      (excess m limit t p : ℝ) * delta t * Grid.unit := by exact_mod_cast hnum
  have hcos := abs_le.mp (angle_error hm ht)
  have hang : cos (stepAngle m) < 1 := by
    apply (mul_lt_mul_iff_right₀ hunit).mp
    linarith only [hc₃, hcos.1]
  have hdcos : (delta t : ℝ) ≤ Grid.unit * (1 + cos (stepAngle m)) := by
    rw [delta, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith only [hcos.2]
  have hp := mul_le_mul_of_nonneg_right hdcos
    (mul_nonneg (sq_nonneg (m : ℝ)) (Box.power_nonneg (sigma (word m x)) 3))
  rw [mul_assoc (Grid.unit : ℝ)] at hp
  have hproj := hp.trans (mul_le_mul_of_nonneg_left (ho.bound hang) hunit.le)
  have hlev := scalar_threshold hunit.le hg' hd' (ho.nonneg (anti_word m x))
    (excess_le hm ht ha hc) hproj hnum'
  have herror := (abs_le.mp (projection_error ht x)).1
  have : (target : ℝ) ≤ (projection m t x : ℝ) := by linarith only [hlev, herror]
  exact_mod_cast this

end Erdos1045.Filters.Local
