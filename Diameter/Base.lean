module

public import Diameter.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset

variable {n : ℕ} {z w : Fin n → ℂ}

theorem prod_offDiag_const (n : ℕ) (r : ℝ) :
    (∏ i : Fin n, ∏ _j ∈ univ.erase i, r) = r ^ (n * (n - 1)) := by
  simp only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm]

theorem Δ_nonneg (z : Fin n → ℂ) : 0 ≤ Δ z :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _

theorem Δ_pos_iff : 0 < Δ z ↔ Function.Injective z := by
  constructor
  · intro h i j hij
    by_contra hne
    have hi := prod_ne_zero_iff.mp h.ne' i (mem_univ i)
    have hj := prod_ne_zero_iff.mp hi j (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩)
    exact hj (by simp [hij])
  · intro h
    exact prod_pos fun i _ => prod_pos fun j hj =>
      norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne (Ne.symm (mem_erase.mp hj).1)))

theorem Δ_congr (h : ∀ i j, ‖z i - z j‖ = ‖w i - w j‖) : Δ z = Δ w :=
  prod_congr rfl fun i _ => prod_congr rfl fun j _ => h i j

theorem Δ_sub (z : Fin n → ℂ) (c : ℂ) : Δ (fun i => z i - c) = Δ z :=
  Δ_congr fun i j => by rw [sub_sub_sub_cancel_right]

theorem Δ_add (z : Fin n → ℂ) (c : ℂ) : Δ (fun i => z i + c) = Δ z := by
  simpa only [sub_neg_eq_add] using Δ_sub z (-c)

theorem Δ_mul (z : Fin n → ℂ) (c : ℂ) :
    Δ (fun i => c * z i) = ‖c‖ ^ (n * (n - 1)) * Δ z := by
  simp only [Δ, ← mul_sub, norm_mul, prod_mul_distrib, prod_offDiag_const]

theorem Δ_comp_perm (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    Δ (z ∘ σ) = Δ z := by
  unfold Δ
  refine prod_equiv σ (fun _ => by simp) fun i _ => ?_
  exact prod_equiv σ (fun j => by simp) fun _ _ => rfl

theorem Feasible.sub (hz : Feasible z) (c : ℂ) : Feasible (fun i => z i - c) := by
  intro i j
  rw [sub_sub_sub_cancel_right]
  exact hz i j

theorem Feasible.add (hz : Feasible z) (c : ℂ) : Feasible (fun i => z i + c) := by
  simpa only [sub_neg_eq_add] using hz.sub (-c)

theorem Feasible.mul (hz : Feasible z) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Feasible (fun i => c * z i) := by
  intro i j
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hz i j)

theorem Feasible.comp_perm (hz : Feasible z) (σ : Equiv.Perm (Fin n)) :
    Feasible (z ∘ σ) :=
  fun i j => hz (σ i) (σ j)

theorem Feasible.of_norm_le_one (h : ∀ i, ‖z i‖ ≤ 1) : Feasible z := by
  intro i j
  exact (norm_sub_le _ _).trans ((add_le_add (h i) (h j)).trans (by norm_num))

theorem feasible_zero (n : ℕ) : Feasible (fun _ : Fin n => (0 : ℂ)) := by
  exact Feasible.of_norm_le_one fun _ => by simp

theorem Δ_eq_pow_of_equidistant {r : ℝ} (h : ∀ i j, i ≠ j → ‖z i - z j‖ = r) :
    Δ z = r ^ (n * (n - 1)) := by
  rw [← prod_offDiag_const]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j hj => h i j (Ne.symm (mem_erase.mp hj).1)

theorem Δ_le_pow_of_dist_le {r : ℝ} (h : ∀ i j, ‖z i - z j‖ ≤ r) :
    Δ z ≤ r ^ (n * (n - 1)) := by
  rw [← prod_offDiag_const]
  exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) fun i _ =>
    prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h i j

theorem Δ_le_M (hz : Feasible z) : Δ z ≤ M n := by
  unfold M
  refine le_csSup ?_ ⟨z, hz, rfl⟩
  refine ⟨(2 : ℝ) ^ (n * (n - 1)), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact Δ_le_pow_of_dist_le hw

theorem M_le {b : ℝ} (h : ∀ z : Fin n → ℂ, Feasible z → Δ z ≤ b) : M n ≤ b := by
  unfold M
  refine csSup_le ⟨_, _, feasible_zero n, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

theorem M_le_two_pow (n : ℕ) : M n ≤ 2 ^ (n * (n - 1)) :=
  M_le fun _ hz => Δ_le_pow_of_dist_le hz

theorem exists_feasible_injective (n : ℕ) :
    ∃ z : Fin n → ℂ, Feasible z ∧ Function.Injective z := by
  refine ⟨fun i => (i.val : ℂ) / ((n + 1 : ℕ) : ℂ), Feasible.of_norm_le_one ?_, ?_⟩
  · intro i
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast i.isLt.le.trans (Nat.le_succ n)
  · intro i j hij
    have he := (div_left_inj' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
      ((n + 1 : ℕ) : ℂ) ≠ 0)).mp hij
    exact Fin.ext (Nat.cast_injective (R := ℂ) he)

theorem M_pos (n : ℕ) : 0 < M n := by
  obtain ⟨_, hf, hi⟩ := exists_feasible_injective n
  exact (Δ_pos_iff.mpr hi).trans_le (Δ_le_M hf)

theorem Optimal.Δ_pos (hz : Optimal z) : 0 < Δ z :=
  hz.2.symm ▸ M_pos n

theorem Optimal.injective (hz : Optimal z) : Function.Injective z :=
  Δ_pos_iff.mp hz.Δ_pos

theorem Optimal.maximal (hz : Optimal z) (hw : Feasible w) : Δ w ≤ Δ z :=
  (Δ_le_M hw).trans_eq hz.2.symm

theorem Optimal.sub (hz : Optimal z) (c : ℂ) : Optimal (fun i => z i - c) :=
  ⟨hz.1.sub c, (Δ_sub z c).trans hz.2⟩

theorem Optimal.add (hz : Optimal z) (c : ℂ) : Optimal (fun i => z i + c) :=
  ⟨hz.1.add c, (Δ_add z c).trans hz.2⟩

theorem Optimal.mul (hz : Optimal z) {c : ℂ} (hc : ‖c‖ = 1) :
    Optimal (fun i => c * z i) := by
  refine ⟨hz.1.mul hc.le, ?_⟩
  rw [Δ_mul, hc, one_pow, one_mul, hz.2]

theorem Optimal.comp_perm (hz : Optimal z) (σ : Equiv.Perm (Fin n)) : Optimal (z ∘ σ) :=
  ⟨hz.1.comp_perm σ, (Δ_comp_perm z σ).trans hz.2⟩

theorem continuous_Δ (n : ℕ) : Continuous (Δ (n := n)) := by
  unfold Δ
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    ((continuous_apply i).sub (continuous_apply j)).norm

theorem isClosed_feasible (n : ℕ) : IsClosed {z : Fin n → ℂ | Feasible z} := by
  simp only [Feasible, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((continuous_apply i).sub (continuous_apply j)).norm continuous_const

theorem isCompact_normalized (n : ℕ) :
    IsCompact {z : Fin n → ℂ | Feasible z ∧ ∀ i, ‖z i‖ ≤ 2} := by
  have hc : IsCompact (Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : ℂ) 2)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have he : {z : Fin n → ℂ | Feasible z ∧ ∀ i, ‖z i‖ ≤ 2} =
      {z | Feasible z} ∩ Set.univ.pi (fun _ => Metric.closedBall (0 : ℂ) 2) := by
    ext z
    simp [Set.mem_pi, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact hc.inter_left (isClosed_feasible n)

theorem Feasible.exists_center (hz : Feasible z) : ∃ c : ℂ, ∀ i, ‖z i - c‖ ≤ 2 := by
  cases n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ k => exact ⟨z 0, fun i => hz i 0⟩

/-- Every configuration can be translated into the closed disk of radius two.
Maximization on this compact subspace therefore attains the unrestricted supremum. -/
theorem exists_optimal_normalized (n : ℕ) :
    ∃ z : Fin n → ℂ, Optimal z ∧ ∀ i, ‖z i‖ ≤ 2 := by
  obtain ⟨z, ⟨hz, hb⟩, hmax⟩ := (isCompact_normalized n).exists_isMaxOn
    ⟨_, feasible_zero n, fun _ => by norm_num⟩ (continuous_Δ n).continuousOn
  refine ⟨z, ⟨hz, le_antisymm (Δ_le_M hz) (M_le ?_)⟩, hb⟩
  intro w hw
  obtain ⟨c, hc⟩ := hw.exists_center
  rw [← Δ_sub w c]
  exact isMaxOn_iff.mp hmax _ ⟨hw.sub c, hc⟩

theorem exists_optimal (n : ℕ) : ∃ z : Fin n → ℂ, Optimal z := by
  obtain ⟨z, hz, _⟩ := exists_optimal_normalized n
  exact ⟨z, hz⟩

theorem exists_optimal_at_zero (a : Fin n) :
    ∃ z : Fin n → ℂ, Optimal z ∧ z a = 0 ∧ ∀ i, ‖z i‖ ≤ 2 := by
  obtain ⟨z, hz⟩ := exists_optimal n
  exact ⟨_, hz.sub (z a), sub_self _, fun i => hz.1 i a⟩

/-- Rescaling by the ratio of diameter bounds also works for bounds below two. -/
theorem Δ_scale_le_M {r : ℝ} (hr : 0 < r) (h : ∀ i j, ‖z i - z j‖ ≤ r) :
    (2 / r) ^ (n * (n - 1)) * Δ z ≤ M n := by
  have hq : 0 < 2 / r := div_pos zero_lt_two hr
  have hc : ‖((2 / r : ℝ) : ℂ)‖ = 2 / r := Complex.norm_of_nonneg hq.le
  rw [← hc, ← Δ_mul]
  apply Δ_le_M
  intro i j
  rw [← mul_sub, norm_mul, hc]
  exact (mul_le_mul_of_nonneg_left (h i j) hq.le).trans_eq (div_mul_cancel₀ _ hr.ne')

theorem Optimal.has_diameter (hz : Optimal z) (hn : 2 ≤ n) :
    ∃ i j, ‖z i - z j‖ = 2 := by
  let a : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a ≠ b := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨p, _, hp⟩ := univ.exists_max_image
    (fun q : Fin n × Fin n => ‖z q.1 - z q.2‖) ⟨(a, b), mem_univ _⟩
  let r := ‖z p.1 - z p.2‖
  have h : ∀ i j, ‖z i - z j‖ ≤ r := fun i j => hp (i, j) (mem_univ _)
  have hr : 0 < r :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.injective.ne hab))).trans_le (h a b)
  refine ⟨p.1, p.2, (hz.1 _ _).eq_of_not_lt ?_⟩
  intro hlt
  have hpow : 1 < (2 / r) ^ (n * (n - 1)) :=
    one_lt_pow₀ ((one_lt_div hr).mpr hlt) (Nat.mul_ne_zero (by omega) (by omega))
  have hlt' := mul_lt_mul_of_pos_right hpow hz.Δ_pos
  rw [one_mul, hz.2] at hlt'
  exact hlt'.not_ge (by simpa only [hz.2] using Δ_scale_le_M hr h)

end Erdos1045
