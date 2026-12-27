module

public import Diameter.ProjectionLowOrderGrid
public import Diameter.ProjectionPSDCompare
public import Diameter.ProjectionPSDEntries
import Diameter.BuildGroup0384

/-!
# Box-free harmonic matrix test

An empty list of box prices kills both extra diagonal contributions and
the tangent correction in the off-diagonal term. The two remaining sums
are enclosed with the same reserve as in the general test.
-/

@[expose] public section

namespace Erdos1045.Cone.Low.Harmonic

open Spectral Plain.PSD Perimeter Finset

def diagonal (n h : ℕ) (X Y : ℕ → ℤ) (w : DualInput) : ℤ :=
  headTick h w + (w.radial h:ℤ) * (X (n/2))^2 -
    total (fun k => w.xiX k * (X k)^2 + w.xiI k * (Y k)^2) (n/2)

def mixed (n h : ℕ) (w : DualInput) : ℤ :=
  -2 * headTick h w + 2 * (w.radial h:ℤ) * aTick n h (n/2) * bTick n h (n/2) -
    total (fun k => 2 * (w.xiX k + w.xiI k) * aTick n h k * bTick n h k) (n/2)

def row (n h : ℕ) (w : DualInput) : Bool :=
  compareRow n h (diagonal n h (aTick n h) (bTick n h) w) (mixed n h w)
    (diagonal n h (bTick n h) (aTick n h) w)

def acceptable (n : ℕ) (w : DualInput) : Bool :=
  decide (w.boxes = []) &&
    all (fun k => bounded (w.xiX k) && bounded (w.xiI k) && bounded (w.radial k)) (n/2) &&
    all (fun h => all (fun k => small (aTick n h k) && small (bTick n h k)) (n/2)
      && row n h w) (n/2)

noncomputable section

variable {n h : ℕ} {w : DualInput}

structure Bounds (n h : ℕ) (w : DualInput) : Prop where
  size : n ≤ 126
  half : n/2 ∈ layers n
  x : ∀ k ∈ layers n, Price (w.real.xiX k) (w.xiX k)
  i : ∀ k ∈ layers n, Price (w.real.xiI k) (w.xiI k)
  r : Price (w.real.radial h) (w.radial h)

theorem Bounds.diag (u : Bounds n h w) {a b : ℕ → ℝ} {X Y : ℕ → ℤ}
    (ha : ∀ k ∈ layers n, Factor (a k) (X k))
    (hb : ∀ k ∈ layers n, Factor (b k) (Y k)) :
    Near (10^53)
      ((if h = 2 then w.real.proj / 2 else 0) + w.real.radial h * a (n/2)^2 -
        ∑ k ∈ layers n, (w.real.xiX k * a k ^ 2 + w.real.xiI k * b k ^ 2))
      (diagonal n h X Y w) := by
  have hs := Near.sum (n := n) (g := fun k => w.real.xiX k * a k ^ 2 + w.real.xiI k * b k ^ 2)
    (G := fun k => w.xiX k * (X k)^2 + w.xiI k * (Y k)^2)
    u.size (by positivity : (0:ℝ) ≤ 10^50 + 10^50)
    (fun k hk => (term_sq (u.x k hk) (ha k hk)).add (term_sq (u.i k hk) (hb k hk)))
  have he := (head_exact h w).add (term_sq u.r (ha _ u.half))
  exact (he.sub hs).enlarge (by norm_num)

theorem Bounds.off (u : Bounds n h w)
    (ha : ∀ k ∈ layers n, Factor (layerA n h k) (aTick n h k))
    (hb : ∀ k ∈ layers n, Factor (layerB n h k) (bTick n h k)) :
    Near (10^53)
      ((if h = 2 then -w.real.proj else 0) +
        2 * w.real.radial h * layerA n h (n/2) * layerB n h (n/2) -
        ∑ k ∈ layers n, 2 * (w.real.xiX k + w.real.xiI k) * layerA n h k * layerB n h k)
      (mixed n h w) := by
  have hs := Near.sum (n := n)
    (g := fun k => 2 * (w.real.xiX k + w.real.xiI k) * layerA n h k * layerB n h k)
    (G := fun k => 2 * (w.xiX k + w.xiI k) * aTick n h k * bTick n h k)
    u.size (by positivity : (0:ℝ) ≤ 4*10^50)
    (fun k hk => term_add (u.x k hk) (u.i k hk) (ha k hk) (hb k hk))
  have ht := (term u.r (ha _ u.half) (hb _ u.half)).twice
  simp only [← mul_assoc] at ht
  exact (((middle_head h w).add ht).sub hs).enlarge (by norm_num)

theorem sound (hl : 8 ≤ n) (hu : n ≤ 63) (hc : acceptable n w = true)
    (hh : h ∈ layers n) :
    MatrixCheck n h (w.real.P n h 0) (w.real.Q n h 0) (w.real.R n h 0) := by
  simp only [acceptable, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨he,hp⟩,ht⟩ := hc
  have hi (k : ℕ) (hk : k ∈ layers n) := all_layers hp k hk
  simp only [Bool.and_eq_true] at hi
  have u : Bounds n h w := by
    refine ⟨by omega,mem_layers.mpr ⟨by omega,le_rfl⟩,fun k hk => Price.exact (hi k hk).1.1,
      fun k hk => Price.exact (hi k hk).1.2,?_⟩
    simpa only [DualInput.real, Int.cast_natCast] using Price.exact (hi h hh).2
  have hrow := all_layers ht h hh
  rw [Bool.and_eq_true] at hrow
  obtain ⟨hg,hr⟩ := hrow
  have hAB (k : ℕ) (hk : k ∈ layers n) :
      Factor (layerA n h k) (aTick n h k) ∧ Factor (layerB n h k) (bTick n h k) := by
    have hsz := all_layers hg k hk
    rw [Bool.and_eq_true] at hsz
    have hh' := layer_spec hl hu hh hk
    simp only [RegularGrid.D, Nat.cast_pow, Nat.cast_ofNat] at hh'
    exact ⟨⟨hh'.1,hsz.1⟩,⟨hh'.2,hsz.2⟩⟩
  have ha := fun k hk => (hAB k hk).1
  have hb := fun k hk => (hAB k hk).2
  have hw : w.real.boxes = [] := by simp [DualInput.real,he]
  have hs : w.real.sWeight n h 0 = 0 := by simp [Dual.sWeight,Dual.sCoef,hw]
  have hv : w.real.vWeight n h = 0 := by simp [Dual.vWeight,Dual.vCoef,hw]
  simp only [Dual.P,Dual.Q,Dual.R,hs,hv,zero_mul,sub_zero,add_zero]
  exact compare_sound (u.diag ha hb) (u.off ha hb) (u.diag hb ha) hr

end

end Erdos1045.Cone.Low.Harmonic
