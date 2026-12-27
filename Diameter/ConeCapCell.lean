module

public import Diameter.ConeCapScalar

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Caps

open Finset Real Perimeter

def Cell (K L : ℕ) (H U b p l r u v D : ℝ) : Prop :=
  0 ≤ l ∧ r ≤ 1/2 ∧ 0 ≤ u ∧ 0 ≤ v ∧
  0 ≤ b ∧ b ≤ 1 ∧ 0 < p ∧ 0 ≤ H ∧ 0 ≤ U ∧ 0 ≤ D ∧
  (L = 0 → u = 0) ∧ u ^ 2 * L ≤ 1 ∧ 1 ≤ v ^ 2 * max (K : ℝ) (128*l) ∧
  2 * U * varHi l r u v b p ≤ D ^ 2 ∧
  v * (H / 128 / p + p * 0.5002 * (1-l) + D) +
    U * v ^ 2 * maxHi l r v b p < wLo r * sinLo b

def Covered (K L : ℕ) (H U b p l r : ℝ) : Prop :=
  ∀ {n k : ℕ} [NeZero n], 128 ≤ n → k ∈ layers n → K ≤ k → (L ≠ 0 → k ≤ L) →
    l ≤ (k : ℝ) / n → (k : ℝ) / n ≤ r → Cap n k H U b p

variable {K L n k : ℕ} {H U b p l m r u v D : ℝ}

theorem Cell.covers (c : Cell K L H U b p l r u v D) : Covered K L H U b p l r := by
  intro n k _ hn hk hlo hhi hsl hsr
  obtain ⟨hl, hr, hu, hv, hb, hb', hp, hH, hU, hD, hz, ha, hd, hs, hm⟩ := c
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (mem_layers.mp hk).1
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 ≤ 1 / √(k : ℝ) := by positivity
  have he : (1 / √(k : ℝ))^2 = 1 / k := by rw [div_pow, Real.sq_sqrt hk₀.le, one_pow]
  have hu' : u ≤ 1 / √(k : ℝ) := by
    rcases eq_or_ne L 0 with h|h
    · simpa only [hz h] using hx
    rw [← sq_le_sq₀ hu hx, he, le_div_iff₀ hk₀]
    exact (mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ L by exact_mod_cast hhi h) (sq_nonneg u)).trans ha
  have hv' : 1 / √(k : ℝ) ≤ v := by
    rw [← sq_le_sq₀ hx hv, he, div_le_iff₀ hk₀]
    have h : 128*l ≤ (k : ℝ) := by
      have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [mul_le_mul_of_nonneg_right hn' hl, (le_div_iff₀ hn₀).mp hsl]
    exact hd.trans (mul_le_mul_of_nonneg_left (max_le (by exact_mod_cast hlo) h) (sq_nonneg _))
  obtain ⟨hw,hw',hy,hy'⟩ := capW_bounds hn hk hsr
  have h : Box ((k:ℝ)/n) (1 / √(k:ℝ)) (capW n k 1) (capW n k 2) b p l r u v :=
    ⟨hl,hsl,hsr,hr,hu,hu',hv',hw,hw',hy,hy',hb,hb',hp⟩
  exact h.sufficient hH hU hD hs hm

theorem Covered.join (a : Covered K L H U b p l m) (c : Covered K L H U b p m r) :
    Covered K L H U b p l r := by
  intro n k _ hn hk hlo hhi hs ht
  rcases le_total ((k:ℝ)/n) m with h|h
  · exact a hn hk hlo hhi hs h
  · exact c hn hk hlo hhi h ht

theorem Covered.close [NeZero n] (c : Covered K L H U b p 0 r)
    (hn : 128 ≤ n) (hk : k ∈ layers n) (hlo : K ≤ k) (hhi : L ≠ 0 → k ≤ L)
    (hr : if L = 0 then 1/2 ≤ r else (L:ℝ) / 128 ≤ r) : Cap n k H U b p := by
  refine c hn hk hlo hhi (by positivity) ?_
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  split at hr
  · have h : 2*(k:ℝ) ≤ n := by
      have := (mem_layers.mp hk).2
      exact_mod_cast (show 2*k ≤ n by omega)
    exact le_trans ((div_le_iff₀ hn₀).mpr (by linarith : (k:ℝ) ≤ 1/2 * n)) hr
  · rename_i h
    refine le_trans ((div_le_div_iff₀ hn₀ (by norm_num : (0:ℝ) < 128)).mpr ?_) hr
    exact mul_le_mul (show (k:ℝ) ≤ L by exact_mod_cast hhi h) hn' (by norm_num) (Nat.cast_nonneg _)

end Erdos1045.Cone.Caps
