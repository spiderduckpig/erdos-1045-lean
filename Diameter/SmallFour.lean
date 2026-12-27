module

public import Diameter.SmallWitness
public import Diameter.EvenCut
public import Mathlib.Data.Fintype.EquivFin
import Diameter.BuildAfterFiltersBatch

@[expose] public section

noncomputable section

namespace Erdos1045
namespace Small

/-- Every nontrivial cut of a maximizing configuration contains a diameter. -/
theorem cut {n : ℕ} {z : Fin n → ℂ} (hz : Optimal z)
    (s : Set (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    ∃ i ∈ s, ∃ j ∉ s, d (z i) (z j) = 1 := by
  by_contra hn
  have hl : ∀ i ∈ s, ∀ j ∉ s, ‖z i - z j‖ < 2 := by
    intro i hi j hj
    exact (hz.1 i j).lt_of_ne fun h => hn ⟨i, hi, j, hj, (d_one_iff _ _).2 h⟩
  obtain ⟨w, hw, h⟩ := exists_improvement_of_cut hz.1 hz.Δ_pos s hs ht hl
  exact (hz.maximal hw).not_gt h

private theorem enum_four {a b c e : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = e := by
  have hinj : Function.Injective (![a,b,c,e] : Fin 4 → Fin 4) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, rfl⟩), rfl, rfl, rfl, rfl⟩

theorem fork_four {z : Fin 4 → ℂ} (hz : Optimal z) :
    ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d (z a) (z b) = 1 ∧ d (z a) (z c) = 1 := by
  obtain ⟨a, b, h⟩ := hz.has_diameter (by decide)
  have hab : a ≠ b := by
    rintro rfl
    norm_num at h
  have hd := (d_one_iff _ _).2 h
  have ht : ∀ a b : Fin 4, ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hc, hc'⟩ := ht a b
  obtain ⟨i, hi, j, hj, hij⟩ := cut hz {a,b} ⟨a, by simp⟩ ⟨c, by simp [hc, hc']⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi hj
  rcases hi with rfl | rfl
  · exact ⟨i,b,j,hab,(Ne.symm hj.1),(Ne.symm hj.2),hd,hij⟩
  · exact ⟨i,a,j,hab.symm,(Ne.symm hj.2),(Ne.symm hj.1),(d_comm _ _).trans hd,hij⟩

/-- A spanning tree on four sites is either a star or a path. -/
theorem tree_four {z : Fin 4 → ℂ} (hz : Optimal z) :
    ∃ σ : Equiv.Perm (Fin 4), d (z (σ 0)) (z (σ 1)) = 1 ∧
      ((d (z (σ 0)) (z (σ 2)) = 1 ∧ d (z (σ 0)) (z (σ 3)) = 1) ∨
       (d (z (σ 1)) (z (σ 2)) = 1 ∧ d (z (σ 2)) (z (σ 3)) = 1)) := by
  obtain ⟨a,b,c,hab,hac,hbc,h1,h2⟩ := fork_four hz
  have ht : ∀ a b c : Fin 4, ∃ e : Fin 4, e ≠ a ∧ e ≠ b ∧ e ≠ c := by decide
  obtain ⟨e, he, he', he''⟩ := ht a b c
  obtain ⟨i, hi, j, hj, hij⟩ :=
    cut hz {a,b,c} ⟨a, by simp⟩ ⟨e, by simp [he, he', he'']⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi hj
  rcases hi with rfl | rfl | rfl
  · obtain ⟨σ,h0,h1',h2',h3⟩ :=
      enum_four hab hac (Ne.symm hj.1) hbc (Ne.symm hj.2.1) (Ne.symm hj.2.2)
    exact ⟨σ, by rw [h0,h1',h1], .inl ⟨by rw [h0,h2',h2], by rw [h0,h3,hij]⟩⟩
  · obtain ⟨σ,h0,h1',h2',h3⟩ :=
      enum_four hac.symm hbc.symm (Ne.symm hj.2.2) hab (Ne.symm hj.1) (Ne.symm hj.2.1)
    exact ⟨σ, by rw [h0,h1',d_comm,h2], .inr ⟨by rw [h1',h2',h1], by rw [h2',h3,hij]⟩⟩
  · obtain ⟨σ,h0,h1',h2',h3⟩ :=
      enum_four hab.symm hbc (Ne.symm hj.2.1) hac (Ne.symm hj.1) (Ne.symm hj.2.2)
    exact ⟨σ, by rw [h0,h1',d_comm,h1], .inr ⟨by rw [h1',h2',h2], by rw [h2',h3,hij]⟩⟩

theorem four_upper : M 4 ≤ 4096 * t^2 := by
  obtain ⟨z,hz⟩ := exists_optimal 4
  obtain ⟨σ,h01,h⟩ := tree_four hz
  rw [← (hz.comp_perm σ).2]
  rcases h with ⟨h02,h03⟩ | ⟨h12,h23⟩
  · exact delta_four_star (hz.1.comp_perm σ) h01 h02 h03
  · exact delta_four_path (hz.1.comp_perm σ) h01 h12 h23

end Small

/-- The sharp ordered distance product on four points of diameter at most two. -/
theorem M_four : M 4 = 4096 * (7 - 4 * Real.sqrt 3) := by
  rw [← Small.t_sq]
  exact le_antisymm Small.four_upper Small.four_lower

theorem optimal_four : Optimal Small.four :=
  ⟨Small.four_feasible, Small.four_delta.trans (le_antisymm Small.four_lower Small.four_upper)⟩

end Erdos1045
