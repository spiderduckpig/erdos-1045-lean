module

public import Diameter.ConvexVoltage
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset

variable {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}

theorem voltageLoad_sum (hs : ∀ i j, K i j = K j i) (f : ι → ℝ) :
    ∑ i, voltageLoad K f i = 0 := by
  have h : (∑ i, voltageLoad K f i) = -(∑ i, voltageLoad K f i) := by
    unfold voltageLoad
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs i j]
    ring
  linarith

theorem voltageLoad_symm (hs : ∀ i j, K i j = K j i) (f g : ι → ℝ) :
    (∑ i, f i * voltageLoad K g i) = ∑ i, g i * voltageLoad K f i := by
  have h (f g : ι → ℝ) : (∑ i, f i * voltageLoad K g i) =
      (∑ i, ∑ j, K i j * f i * g i) - ∑ i, ∑ j, K i j * f i * g j := by
    simp only [voltageLoad, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, h]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs i j]
    ring

theorem voltageLoad_energy (hs : ∀ i j, K i j = K j i) (f : ι → ℝ) :
    (∑ i, ∑ j, K i j * (f i - f j) ^ 2) = 2 * ∑ i, f i * voltageLoad K f i := by
  let T (i j : ι) := f i * (K i j * (f i - f j))
  have h (i j : ι) : K i j * (f i - f j) ^ 2 = T i j + T j i := by
    unfold T
    rw [hs i j]
    ring
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun i j => T j i), two_mul]
  simp only [T, voltageLoad, mul_sum]

private def correctedLoad (K : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := voltageLoad K f i + ∑ j, f j
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, voltageLoad, add_sub_add_comm, mul_add, sum_add_distrib]
    ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, voltageLoad, ← mul_sub, mul_add,
      mul_sum]
    exact congrArg (· + ∑ x, c * f x) <| sum_congr rfl fun j _ => by ring

private theorem correctedLoad_solve [Nonempty ι] (hs : ∀ i j, K i j = K j i)
    {f b : ι → ℝ} (hb : ∑ i, b i = 0) (h : correctedLoad K f = b) :
    (∑ i, f i) = 0 ∧ ∀ i, voltageLoad K f i = b i := by
  have he : (∑ i, (voltageLoad K f i + ∑ j, f j)) = 0 := by
    change (∑ i, correctedLoad K f i) = 0
    rw [h, hb]
  rw [sum_add_distrib, voltageLoad_sum hs f, zero_add, sum_const, card_univ,
    nsmul_eq_mul] at he
  have hc : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hf := (mul_eq_zero.mp he).resolve_left hc
  exact ⟨hf, fun i => by simpa only [correctedLoad, LinearMap.coe_mk, AddHom.coe_mk,
    hf, add_zero] using congrFun h i⟩

theorem exists_voltage [Nonempty ι] (hs : ∀ i j, K i j = K j i)
    (hpos : ∀ i j, i ≠ j → 0 < K i j) (b : ι → ℝ) (hb : ∑ i, b i = 0) :
    ∃ f : ι → ℝ, (∑ i, f i) = 0 ∧ ∀ i, voltageLoad K f i = b i := by
  have hinj : Function.Injective (correctedLoad K) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    obtain ⟨hf0, he⟩ := correctedLoad_solve hs (b := 0) (by simp) hf
    obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
    have hnon (j : ι) (_ : j ∈ univ) : 0 ≤ K i j * (f i - f j) := by
      by_cases h : i = j
      · subst j; simp
      exact mul_nonneg (hpos i j h).le (sub_nonneg.mpr (hi j (mem_univ j)))
    have heq (j : ι) : f j = f i := by
      by_cases h : i = j
      · rw [h]
      have h0 := (sum_eq_zero_iff_of_nonneg hnon).mp (he i) j (mem_univ j)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hpos i j h).ne')).symm
    have hz : (Fintype.card ι : ℝ) * f i = 0 := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact (sum_congr rfl (fun j _ => (heq j).symm)).trans hf0
    have hc : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    exact funext fun j => (heq j).trans ((mul_eq_zero.mp hz).resolve_left hc)
  obtain ⟨f, hf⟩ := LinearMap.surjective_of_injective hinj b
  exact ⟨f, correctedLoad_solve hs hb hf⟩

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- Responses to the adjacent unit currents, indexed by their source. -/
structure BoundaryGreen (z : Fin n → ℂ) (F : Fin n → Fin n → ℝ) : Prop where
  load : ∀ i j, voltageLoad (inverseSquare z) (F i) j = unitLoad i j
  negative : ∀ i j, i ≠ j → F i j - F i (j - 1) < 0

/-- Matrix of adjacent differences of the response potentials. -/
def green (F : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := F i j - F i (j - 1)

theorem BoundaryOrder.exists_green (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    (hn : 2 ≤ n) : ∃ F, BoundaryGreen z F := by
  have hex (i : Fin n) : ∃ f : Fin n → ℝ,
      ∀ j, voltageLoad (inverseSquare z) f j = unitLoad i j := by
    obtain ⟨f, _, hf⟩ := exists_voltage (inverseSquare_symm z)
      (fun _ _ => inverseSquare_pos hi) (unitLoad i) (by simp [unitLoad, sum_sub_distrib])
    exact ⟨f, hf⟩
  choose F hF using hex
  exact ⟨F, hF, fun i j h => ho.voltage_drop hf hi hp hn (hF i) h.symm⟩

theorem unitLoad_pair (i : Fin n) (f : Fin n → ℝ) :
    ∑ j, f j * unitLoad i j = f i - f (i - 1) := by
  simp [unitLoad, mul_sub, sum_sub_distrib]

namespace BoundaryGreen

variable {F : Fin n → Fin n → ℝ}

theorem symm (h : BoundaryGreen z F) (i j : Fin n) : green F i j = green F j i := by
  have he := voltageLoad_symm (inverseSquare_symm z) (F i) (F j)
  simp only [h.load, unitLoad_pair] at he
  exact he

theorem row_zero (F : Fin n → Fin n → ℝ) (i : Fin n) : ∑ j, green F i j = 0 := by
  simp only [green, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (F i)).symm

theorem pair (h : BoundaryGreen z F) (y : Fin n → ℝ) (i : Fin n) :
    ∑ j, F i j * voltageLoad (inverseSquare z) y j = y i - y (i - 1) := by
  rw [voltageLoad_symm (inverseSquare_symm z)]
  simp only [h.load, unitLoad_pair]

theorem transfer (h : BoundaryGreen z F) {y t : Fin n → ℝ}
    (hy : ∀ j, voltageLoad (inverseSquare z) y j = t (j + 1) - t j) (i : Fin n) :
    ∑ j, green F i j * t j = y (i - 1) - y i := by
  have he := h.pair y i
  simp only [hy, mul_sub, sum_sub_distrib] at he
  have ht : (∑ j, F i j * t (j + 1)) = ∑ j, F i (j - 1) * t j := by
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j => F i (j - 1) * t j)
  rw [ht] at he
  simp only [green, sub_mul, sum_sub_distrib]
  linarith only [he]

end BoundaryGreen

end Erdos1045
