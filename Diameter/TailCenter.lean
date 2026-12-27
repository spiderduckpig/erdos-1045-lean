module

public import Diameter.Defs
public import Diameter.TailModes

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v : ZMod n → ℂ} {P W K : ℝ}

theorem field_neg (p : ZMod n → ℝ) (k : ZMod n) :
    hat (realList (fun i => -p i)) k = -hat (realList p) k := by
  have h : realList (fun i => -p i) = fun i => (-1 : ℂ) * (realList p i) := by
    funext i
    simp [realList]
  rw [h, hat_const_mul, neg_one_mul]

theorem V_field_neg (p : ZMod n → ℝ) : V (fun i => -p i) = V p := by
  change (∑ l, g n l.val * ‖hat (realList (fun i => -p i)) l‖ ^ 2) / 2 =
    (∑ l, g n l.val * ‖hat (realList p) l‖ ^ 2) / 2
  simp only [field_neg, norm_neg]

theorem V_zero : V (fun _ : ZMod n => (0 : ℝ)) = 0 := by
  simp [V, hat_apply]

theorem V_interior_zero {p : ZMod n → ℝ}
    (hp : ∀ l : ZMod n, 2 ≤ l.val → l.val + 2 ≤ n → hat (realList p) l = 0) :
    V p = 0 := by
  refine (V_congr p (fun _ => 0) ?_).trans V_zero
  intro l hl hu
  exact (hp l hl hu).trans (realList_zero (p := fun _ : ZMod n => 0) (fun _ => rfl) l).symm

theorem radial_anti [NeZero m] {C : ZMod (2*m) → ℂ}
    (h : ∀ i, C (i + m) = C i) (i : Fin (2*m)) :
    radial C (i + Word.half m) = -radial C i := by
  rw [radial, radial, map_add, ← finEquiv_cast (Word.half m), Word.val_half,
    edgeImag_shift rfl h]

theorem radial_value (hm : n = 2 * m) (h : ∀ i, C (i + m) = C i) :
    Box.V (radial C) = V (edgeImag C) := by
  subst n
  let _ : NeZero m := ⟨by
    intro e
    have := NeZero.pos (2*m)
    omega⟩
  rw [Box.V_eq_spectral (radial_anti h)]
  change V (grid (radial C)) = _
  rw [grid_radial, V_field_neg]

theorem edge_signed (hm : n = 2 * m) (h : ∀ i, C (i + m) = C i) :
    imagEnergy C - realEnergy C = V (edgeImag C) - V (edgeReal C) := by
  rw [← V_field_neg (edgeImag C)]
  refine center_energy C _ _ (hat_period_one hm h) (fun i => ?_) (fun i => ?_)
  · rw [edgeReal, mul_div_cancel_left₀ _ (NeZero.ne (n : ℝ))]
  · rw [neg_neg, edgeImag, mul_div_cancel_left₀ _ (NeZero.ne (n : ℝ))]

namespace Split

theorem V_total (hs : Split C X v m) : V (edgeReal C) = V (edgeReal v) := by
  refine V_congr _ _ fun l hl hu => ?_
  have h : realList (edgeReal C) =
      fun i => realList (edgeReal X) i + realList (edgeReal v) i := by
    funext i
    simp only [realList, hs.p, Complex.ofReal_add]
  change hat (realList (edgeReal C)) l = hat (realList (edgeReal v)) l
  rw [h, hat_add, hs.interior l hl hu, zero_add]

theorem power_one (hs : Split C X v m) (hn : 1 < n) :
    power (edgeReal X) 1 = ‖first (radial C)‖ ^ 2 := by
  rw [power, edgeReal_closure hn, norm_mul, Complex.norm_I, mul_one,
    first_eq_hat, grid_radial, hs.q, field_neg, norm_neg]

theorem model (hs : Split C X v m) (hm : n = 2 * m) :
    imagEnergy X - realEnergy X = Box.V (radial C) := by
  rw [edge_signed hm hs.forced, V_interior_zero hs.interior, sub_zero,
    radial_value hm hs.period, hs.q]

theorem free_signed (hs : Split C X v m) (hm : n = 2 * m) :
    realEnergy v = V (edgeReal v) + imagEnergy v := by
  have h := edge_signed hm hs.free
  rw [show edgeImag v = fun _ => 0 from funext hs.pure, V_zero] at h
  linarith only [h]

theorem total_signed (hs : Split C X v m) (hm : n = 2 * m) :
    imagEnergy C - realEnergy C = Box.V (radial C) - V (edgeReal v) := by
  rw [edge_signed hm hs.period, radial_value hm hs.period, hs.V_total]

theorem mass (hs : Split C X v m) (hm : n = 2 * m) (hn : 6 ≤ n)
    (hK : 0 ≤ K) (hb : ∀ j : ℕ, 3 ≤ j → j + 3 ≤ n →
      b n (j + 1) + b n (n - j + 1) ≤ 2 * K * g n j) :
    energy X ≤ K * Box.V (radial C) + ‖first (radial C)‖ ^ 2 := by
  have h := energy_upper hn hm hs.forced hK hb
    (fun l hl hu => Or.inl (hs.interior l hl hu))
  rw [V_interior_zero hs.interior, zero_add, hs.power_one (by omega)] at h
  rw [radial_value hm hs.period, hs.q]
  exact h

theorem free_mass (hs : Split C X v m) (hm : n = 2 * m) (hn : 6 ≤ n)
    (hK : 0 ≤ K) (hb : ∀ j : ℕ, 3 ≤ j → j + 3 ≤ n →
      b n (j + 1) + b n (n - j + 1) ≤ 2 * K * g n j) :
    energy v ≤ K * V (edgeReal v) := by
  have h := energy_upper hn hm hs.free hK hb (fun l _ _ => Or.inr (realList_zero hs.pure l))
  have h₁ := (free_modes (by omega : 1 < n) (hat_period_one hm hs.free) hs.pure).2
  rw [show edgeImag v = fun _ => 0 from funext hs.pure, V_zero, add_zero, power, h₁,
    norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact h

theorem mass_128 (hs : Split C X v m) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hp : P ^ 2 = 2 * ‖first (radial C)‖ ^ 2) :
    energy X ≤ 1.52 * Box.V (radial C) + P ^ 2 / 2 := by
  linarith only [hs.mass hm (by omega) (by norm_num) (fun _ => b_pair_128 hn), hp]

theorem mass_10000 (hs : Split C X v m) (hm : n = 2 * m) (hn : 10000 ≤ n)
    (hp : P ^ 2 = 2 * ‖first (radial C)‖ ^ 2) :
    energy X ≤ 1.501 * Box.V (radial C) + P ^ 2 / 2 := by
  linarith only [hs.mass hm (by omega) (by norm_num) (fun _ => b_pair_10000 hn), hp]

theorem free_imag (hs : Split C X v m) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hw : W ^ 2 = V (edgeReal v)) : imagEnergy v ≤ 0.26 * W ^ 2 := by
  have h := hs.free_mass hm (by omega) (by norm_num) (fun _ => b_pair_128 hn)
  linarith only [h, real_add_imag_energy v, hs.free_signed hm, hw]

end Split

end Erdos1045.Tail
