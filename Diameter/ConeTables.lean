module

public import Diameter.ConeCapSmall
public import Diameter.ConeCapRough
public import Diameter.ConeCapFine
public import Diameter.ConeTwelve
import Diameter.BuildAfterSmallSixFull

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

theorem Row.angle_positive {τ R W b : ℝ} (h : Row τ R W b) :
    0 < b ∧ b < π/2 ∧ b ≤ 1 := by
  cases h <;> exact ⟨by norm_num, by linarith [pi_gt_three], by norm_num⟩

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ}

private theorem rough_table (hn : 128 ≤ n) (hk : k ∈ layers n) (hk₀ : 3 ≤ k) :
    ∃ b, Row 0.25 2.26 (roughWeight k) b ∧ Cap n k 12.25 0.87 b 0.44 := by
  by_cases he : k ≤ 8
  · interval_cases k
    · refine ⟨0.8, ?_, ?_⟩
      · convert Row.rough3 using 1 <;> norm_num [roughWeight]
      · exact Caps.Covered.close Caps.rough3 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.55, ?_, ?_⟩
      · convert Row.rough4 using 1; norm_num [roughWeight]
      · exact Caps.Covered.close Caps.rough4 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.46, ?_, ?_⟩
      · convert Row.rough5 using 1; norm_num [roughWeight]
      · exact Caps.Covered.close Caps.rough5 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.4, ?_, ?_⟩
      · convert Row.rough6 using 1 <;> norm_num [roughWeight]
      · exact Caps.Covered.close Caps.rough6 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.375, ?_, ?_⟩
      · convert Row.rough7 using 1; norm_num [roughWeight]
      · exact Caps.Covered.close Caps.rough7 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.35, ?_, ?_⟩
      · convert Row.rough8 using 1; norm_num [roughWeight]
      · exact Caps.Covered.close Caps.rough8 hn hk (by omega) (by omega) (by norm_num)
  by_cases h : k ≤ 12
  · have hw : roughWeight k = 0.03 := by interval_cases k <;> rfl
    rw [hw]
    exact ⟨_, Row.rough9, Caps.Covered.close Caps.rough9 hn hk (by omega) (by omega) (by norm_num)⟩
  · have hw : roughWeight k = 0 := by
      simp only [roughWeight, ite_eq_right (by omega : k ≠ 1),
        ite_eq_right (by omega : k ≠ 2),
        ite_eq_right (by omega : k ≠ 3),
        ite_eq_right (by omega : k ≠ 4),
        ite_eq_right (by omega : k ≠ 5),
        ite_eq_right (by omega : k ≠ 6),
        ite_eq_right (by omega : k ≠ 7),
        ite_eq_right (by omega : k ≠ 8),
        ite_eq_right (by omega : k ≠ 9),
        ite_eq_right (by omega : k ≠ 10),
        ite_eq_right (by omega : k ≠ 11),
        ite_eq_right (by omega : k ≠ 12)]
    rw [hw]
    exact ⟨_, Row.rough13, Caps.Covered.close Caps.rough13 hn hk (by omega) (by omega) (by norm_num)⟩

private theorem fine_table (hn : 128 ≤ n) (hk : k ∈ layers n) (hk₀ : 2 ≤ k) :
    ∃ b, Row 0.60 1.80 (fineWeight k) b ∧ Cap n k 3.8 0.4 b 0.245 := by
  by_cases he : k ≤ 4
  · interval_cases k
    · refine ⟨0.41, ?_, ?_⟩
      · convert Row.fine2 using 1; norm_num [fineWeight]
      · exact Caps.Covered.close Caps.fine2 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.3, ?_, ?_⟩
      · convert Row.fine3 using 1 <;> norm_num [fineWeight]
      · exact Caps.Covered.close Caps.fine3 hn hk (by omega) (by omega) (by norm_num)
    · refine ⟨0.26, ?_, ?_⟩
      · convert Row.fine4 using 1; norm_num [fineWeight]
      · exact Caps.Covered.close Caps.fine4 hn hk (by omega) (by omega) (by norm_num)
  · have hw : fineWeight k = 0 := by
      simp only [fineWeight, ite_eq_right (by omega : k ≠ 1),
        ite_eq_right (by omega : k ≠ 2),
        ite_eq_right (by omega : k ≠ 3),
        ite_eq_right (by omega : k ≠ 4)]
    rw [hw]
    exact ⟨0.23, Row.fine5, Caps.Covered.close Caps.fine5 hn hk (by omega) (by omega) (by norm_num)⟩

/-- Turning a scalar angular certificate into pointwise chord bounds. -/
def SupportsCaps (z : Fin n → ℂ) : Prop :=
  ∀ {k : ℕ} {H U b p : ℝ}, k ∈ layers n → 2 ≤ k → edgeAngle z ≤ H → V z 1 1 ≤ U →
    0 < b → b < π/2 → 0 < p → Cap n k H U b p → ∀ i, |(ratio z k i).arg| < b

theorem rough_sectors (hn : 128 ≤ n) (hf : Feasible z) (hi : Function.Injective z)
    (hc : SupportsCaps z) (hH : edgeAngle z ≤ 12.25) (hU : V z 1 1 ≤ 0.87) :
    SectorBounds z 0.25 roughWeight := by
  intro k hk
  obtain ⟨h₁,hk⟩ := mem_erase.mp hk
  have hk₀ := (mem_layers.mp hk).1
  have hr := radius_rough hn hf hi hU hk (by omega)
  by_cases he : k = 2
  · subst k
    exact ⟨2.26, 2, rough_second_sector, hr, fun i => by
      linarith only [neg_one_le_cos (ratio z 2 i).arg]⟩
  obtain ⟨b,hrow,hb⟩ := rough_table hn hk (by omega)
  obtain ⟨hp,hπ,h1⟩ := hrow.angle_positive
  exact ⟨2.26, height b, hrow.sector, hr,
    fun i => height_bound (hc hk (by omega) hH hU hp hπ (by norm_num) hb i).le h1⟩

theorem fine_sectors (hn : 128 ≤ n) (hf : Feasible z) (hi : Function.Injective z)
    (hc : SupportsCaps z) (hH : edgeAngle z ≤ 3.8) (hU : V z 1 1 ≤ 0.40) :
    SectorBounds z 0.60 fineWeight := by
  intro k hk
  obtain ⟨h₁,hk⟩ := mem_erase.mp hk
  have hk₀ := (mem_layers.mp hk).1
  have hr := radius_fine hn hf hi hU hk (by omega)
  obtain ⟨b,hrow,hb⟩ := fine_table hn hk (by omega)
  obtain ⟨hp,hπ,h1⟩ := hrow.angle_positive
  exact ⟨1.80, height b, hrow.sector, fun i => by linarith only [hr i],
    fun i => height_bound (hc hk (by omega) hH (by linarith only [hU] : V z 1 1 ≤ 0.4) hp hπ (by norm_num) hb i).le h1⟩

theorem cut_angles (hn : 128 ≤ n) (hc : SupportsCaps z) (hH : edgeAngle z ≤ 2)
    (hU : V z 1 1 ≤ 0.20) (hk : k ∈ layers n) (hk₀ : 2 ≤ k) (i : Fin n) :
    |(ratio z k i).arg| < 0.27 :=
  hc (p := 0.177) hk hk₀ hH (by linarith only [hU] : V z 1 1 ≤ 0.2) (by norm_num) (by linarith [pi_gt_three]) (by norm_num)
    (Caps.Covered.close Caps.cut2 hn hk hk₀ (by omega) (by norm_num)) i

end Erdos1045.Cone
