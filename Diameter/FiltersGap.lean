module

public import Diameter.FiltersComplete
import Diameter.BuildAfterStationarySelected100

@[expose] public section

namespace Erdos1045.Filters

/-- Each retained orbit either contains the balanced word or has a
strictly larger integer charge than the gap threshold. -/
def gapCheck (m scale : ℕ) (p : List Price) : Bool :=
  let fs := fees m p
  let limit := cost fs (balancedCode m) + scale*8 + m^2
  (reps m).all fun x => decide (limit < cost fs x) || orbitCheck m [balancedCode m] x

def Separated (m : ℕ) [NeZero m] : Prop :=
  ∀ x < 2^m, loss m x < 8 → Orbit m x (balancedCode m)

theorem separated_of_check {m scale : ℕ} [NeZero m] {p : List Price}
    (hl : 8 ≤ m) (hu : m ≤ 63) (ha : Accurate m scale p)
    (hc : gapCheck m scale p = true) : Separated m := by
  intro x hx hs
  have hh : 17 ≤ m → loss m x < (cutoff (2*m) : ℝ) := by
    intro hm
    have h : 8 ≤ cutoff (2*m) := by unfold cutoff; split_ifs <;> omega
    exact hs.trans_le (by exact_mod_cast h)
  obtain ⟨r,hr,ho⟩ := filter_cover hl hu x hx hh
  have ht := ho.invariant (by omega) hx (loss_invariant m)
  have hb : loss m r < ((8:ℕ):ℝ) := by rw [ht]; norm_num; exact hs
  have hf := cost_bound ha hb
  unfold gapCheck at hc
  have h := List.all_eq_true.mp hc r hr
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact False.elim ((not_lt.mpr hf) (of_decide_eq_true h))
  · obtain ⟨y,hy,g⟩ := orbitCheck_sound h
    rw [List.mem_singleton] at hy
    subst y
    exact ho.trans g

theorem Separated.zero {m : ℕ} [NeZero m] (h : Separated m)
    {x : ℕ} (hx : x < 2^m) (hl : loss m x < 8) : loss m x = 0 := by
  rw [← (h x hx hl).invariant (NeZero.pos m) hx (loss_invariant m), loss,
    word_balancedCode, sub_self, mul_zero]

end Erdos1045.Filters
