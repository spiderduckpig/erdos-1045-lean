module

public import Diameter.ProjectionPSDError

/-!
# Directed rounding for the two box prices in each matrix
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

open RegularGrid Spectral

variable {n h : ℕ}

private theorem quotient_error (a b : ℤ) (hb : 0 < b) :
    |(a:ℝ) / b - ((a/b:ℤ):ℝ)| ≤ 1 := by
  have h₁ : 0 ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have h₂ : ((a % b : ℤ) : ℝ) < (b:ℝ) := by exact_mod_cast Int.emod_lt_of_pos a hb
  have he : ((a % b : ℤ) : ℝ) = (a:ℝ) - b * ((a/b:ℤ):ℝ) := by
    rw [Int.emod_def,Int.cast_sub,Int.cast_mul]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [show (a:ℝ)/b - ((a/b:ℤ):ℝ) = ((a%b:ℤ):ℝ)/b by
    rw [he]; field_simp, abs_div,abs_of_pos hb',abs_of_nonneg h₁,div_le_iff₀ hb',one_mul]
  exact h₂.le

private theorem vTick_bound (b : Triple) :
    |10^13 * (b.2.2 / (10:ℝ)^13 * (1 - b.2.1 / (1000:ℝ)) * 1) - (vTick b:ℝ)| ≤ 1 := by
  rw [show 10^13 * (b.2.2 / (10:ℝ)^13 * (1 - b.2.1 / (1000:ℝ)) * 1) =
      (((b.2.2:ℤ) * (1000 - (b.2.1:ℤ)) : ℤ) : ℝ) / ((1000:ℤ):ℝ) by
        push_cast; ring]
  exact quotient_error _ _ (by decide)

private theorem sTick_bound (hn : 0 < n) (h : ℕ) (b : Triple) (hl : b.1 < 1000)
    (hr : 0 < b.2.1) :
    |10^13 * (b.2.2/(10:ℝ)^13 * constants2 n /
      (4 * (b.2.1/(1000:ℝ)) * (1 - b.1/(1000:ℝ)) * (n:ℝ)^2) *
      ((h:ℝ) * (n-h) / n)) - (sTick n h b:ℝ)| ≤ 1 := by
  have hp : 0 < 1000-(b.1:ℤ) := by omega
  have hp' : 0 < 1000-(b.1:ℝ) := by exact_mod_cast hp
  have h₁ : (0:ℝ) < b.2.1 := by exact_mod_cast hr
  have h₂ : (0:ℝ) < n := by exact_mod_cast hn
  have h₃ : 0 < 1 - b.1/(1000:ℝ) := by linarith
  let x := (b.2.2:ℤ) * constants2Num n * h * ((n:ℤ)-h) * 10^6
  let y := 4 * (b.2.1:ℤ) * (1000-(b.1:ℤ)) * (n:ℤ)^3 * 10^24
  have eq : 10^13 * (b.2.2/(10:ℝ)^13 * constants2 n /
      (4 * (b.2.1/(1000:ℝ)) * (1 - b.1/(1000:ℝ)) * (n:ℝ)^2) *
      ((h:ℝ) * (n-h) / n)) = (x:ℝ) / y := by
    unfold x y constants2
    push_cast
    field_simp
    ring
  rw [eq]
  exact quotient_error x y (by unfold y; positivity)

private theorem list_error (f : Triple → ℝ) (g : Triple → ℤ) (c : ℝ) (l : List Triple)
    (he : ∀ b ∈ l, |10^13*(f b*c)-(g b:ℝ)| ≤ 1) :
    |10^13*((l.map f).sum*c)-((l.map g).sum:ℝ)| ≤ (l.length:ℝ) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := he b (by simp)
    have ht := ih fun a ha => he a (List.mem_cons_of_mem _ ha)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,
      add_mul,mul_add,add_sub_add_comm,List.length_cons,Nat.cast_succ,add_comm (_:ℝ) 1]
    exact (abs_add_le _ _).trans (add_le_add hb ht)

structure BoxBounds (w : DualInput) : Prop where
  count : w.boxes.length ≤ 3
  bounds : ∀ b ∈ w.boxes, b.1 < 1000 ∧ 0 < b.2.1
  v : bounded (vTotal w) = true

theorem BoxBounds.price_v {w : DualInput} (hw : BoxBounds w) :
    Price (w.real.vCoef) (vTotal w) := by
  have h := list_error (fun b => b.2.2/(10:ℝ)^13 * (1-b.2.1/(1000:ℝ)))
    vTick 1 w.boxes (fun b _ => vTick_bound b)
  rw [mul_one] at h
  refine ⟨?_,hw.v⟩
  simp only [Dual.vCoef,DualInput.real,List.map_map,Function.comp_def,vTotal]
  exact h.trans (by exact_mod_cast hw.count)

theorem BoxBounds.price_s {w : DualInput} (hw : BoxBounds w) (hn : 0 < n)
    (hs : bounded (sTotal n h w) = true) :
    Price (w.real.sWeight n h (constants2 n)) (sTotal n h w) := by
  refine ⟨?_,hs⟩
  simp only [Dual.sWeight,sTotal,Nat.even_iff]
  split
  · have ht := list_error (fun b => b.2.2/(10:ℝ)^13 * constants2 n /
      (4 * (b.2.1/(1000:ℝ)) * (1 - b.1/(1000:ℝ)) * (n:ℝ)^2))
      (sTick n h) ((h:ℝ)*(n-h)/n) w.boxes
      (fun b hb => sTick_bound hn h b (hw.bounds b hb).1 (hw.bounds b hb).2)
    simp only [Dual.sCoef,DualInput.real,List.map_map,Function.comp_def]
    exact ht.trans (by exact_mod_cast hw.count)
  · norm_num

theorem gamma_factor (hg : |(RegularGrid.D:ℝ) * g n h - (G n h:ℝ)| ≤ 1)
    (hb : small (G n h) = true) : Factor (if Odd h then g n h else 0) (gammaTick n h) := by
  rcases Nat.even_or_odd h with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he),gammaTick,ite_eq_left (Nat.even_iff.mp he)]
    exact ⟨by norm_num, by decide⟩
  rw [ite_eq_left ho,gammaTick,ite_eq_right (show h % 2 ≠ 0 by
    rw [Nat.odd_iff.mp ho]; decide)]
  exact ⟨by simpa only [RegularGrid.D,Nat.cast_pow,Nat.cast_ofNat] using hg,hb⟩

end Erdos1045.Cone.Plain.PSD
