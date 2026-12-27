module

public import Diameter.PerimeterEnvelope
public import Diameter.PerimeterProjection

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ} {B : ℕ → ℝ} {b l k : ℕ}

theorem pair_of_split (hb : 0 < b) (hl : 0 < l) (hk : b + l ≤ n / 2) :
    Pair (angle n l) (angle n b) := by
  have h := angle_le hk
  rw [angle_add] at h
  have hl' := angle_pos (n := n) hl
  have hb' := angle_pos (n := n) hb
  exact ⟨⟨hl'.le, by linarith⟩, ⟨hb'.le, by linarith⟩, by linarith⟩

theorem chord_eq (z : Fin n → ℂ) (hR : 0 < R) (hk : 0 < k) (hk' : k ≤ n / 2)
    (i : Fin n) : ‖chord z k i‖ = 2 * R * (sin (angle n k) * X z R k i) := by
  have hs := sin_angle_pos hk hk'
  unfold chord X
  field_simp

theorem scaled_projection (hR : 0 < R) (hb : 0 < b) (hl : 0 < l) (hk : l + b ≤ n / 2)
    (h : Lift z (l + b) B) :
    sin (angle n (l + b)) * (∑ i, X z R (l + b) i) ≤
    ∑ i, (sin (angle n b) * (X z R b (i + (l : Fin n)) * cos (turn B l i)) +
      sin (angle n l) * (X z R l (i + ((l + b : ℕ) : Fin n)) * cos (turn B b (i + (l : Fin n))))) := by
  have hp := paired_projection h hb hl
  simp_rw [chord_eq z hR (Nat.add_pos_left hl b) hk,
    chord_eq z hR hb (by omega), chord_eq z hR hl (by omega)] at hp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * R by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact hp.trans (sum_le_sum fun i _ => le_of_eq (by ring))

omit [NeZero n] in
theorem sum_angle_identity (x v : Fin n → ℝ) (c : ℝ) (hv : ∑ i, v i = n * c) :
    (∑ i, x i * cos (v i)) =
    cos c * (∑ i, x i) + ∑ i, D c (x i) (v i) := by
  have he : (∑ i, (v i - c)) = 0 := by
    rw [sum_sub_distrib, hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  unfold D
  simp_rw [sum_add_distrib, ← Finset.mul_sum, he, mul_zero, add_zero, mul_sub, sum_sub_distrib,
    ← Finset.sum_mul]
  ring

theorem sum_X (z : Fin n → ℂ) (R : ℝ) (k : ℕ) :
    (∑ i, X z R k i) = Y z R k + n := by
  rw [Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sub_add_cancel]

/-- Any scalar price pair which dominates the two angular errors yields a linear
    transfer for chord lengths. -/
theorem split_transfer (hz : Function.Injective z) (hR : 0 < R) (hb : 0 < b) (hl : 0 < l)
    (hk : b + l ≤ n / 2) (h : Lift z (b + l) B) (p q : ℝ → ℝ)
    (hprices : ∀ x y v w : ℝ, 0 < x → 0 < y → 0 ≤ v → 0 ≤ w → v + w ≤ π / 2 →
      sin (angle n b) * D (angle n l) x v + sin (angle n l) * D (angle n b) y w ≤
      sin (angle n b) * p x + sin (angle n l) * q y) :
    sin (angle n (b + l)) * Y z R (b + l) ≤
      sin (angle n b) * (cos (angle n l) * Y z R b + ∑ i, p (X z R b i)) +
      sin (angle n l) * (cos (angle n b) * Y z R l + ∑ i, q (X z R l i)) := by
  rw [Nat.add_comm b l] at hk h ⊢
  let x (i : Fin n) := X z R b (i + (l : Fin n))
  let y (i : Fin n) := X z R l (i + ((l + b : ℕ) : Fin n))
  let v (i : Fin n) := turn B l i
  let w (i : Fin n) := turn B b (i + (l : Fin n))
  have hv : ∑ i, v i = n * angle n l := sum_turn h.period l
  have hw : ∑ i, w i = n * angle n b :=
    (sum_shift (turn B b) (l : Fin n)).trans (sum_turn h.period b)
  have hpair (i : Fin n) := hprices (x i) (y i) (v i) (w i)
    (X_pos hz hR hb (by omega) _) (X_pos hz hR hl (by omega) _)
    (h.turn_mem hl (by omega) i).1 (h.turn_mem hb (by omega) _).1
    ((h.turn_add b l i).trans_le (h.turn_mem (Nat.add_pos_left hl b) le_rfl i).2)
  have hsum := sum_le_sum (s := univ) (fun i _ => hpair i)
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hproj := scaled_projection hR hb hl hk h
  rw [sum_X, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_angle_identity x v _ hv, sum_angle_identity y w _ hw] at hproj
  have hx : ∑ i, x i = Y z R b + n :=
    (sum_shift (X z R b) (l : Fin n)).trans (sum_X z R b)
  have hy : ∑ i, y i = Y z R l + n :=
    (sum_shift (X z R l) ((l + b : ℕ) : Fin n)).trans (sum_X z R l)
  have hp : (∑ i, p (x i)) = ∑ i, p (X z R b i) :=
    sum_shift (fun i => p (X z R b i)) (l : Fin n)
  have hq : (∑ i, q (y i)) = ∑ i, q (X z R l i) :=
    sum_shift (fun i => q (X z R l i)) ((l + b : ℕ) : Fin n)
  rw [hx, hy, angle_add, sin_add] at hproj
  rw [hp, hq] at hsum
  rw [angle_add, sin_add]
  linarith

/-- Price transfer for the full entropy criterion. -/
theorem split_price (hz : Function.Injective z) (hR : 0 < R) (hb : 0 < b) (hl : 0 < l)
    (hk : b + l ≤ n / 2) (h : Lift z (b + l) B) :
    sin (angle n (b + l)) * Y z R (b + l) ≤
      sin (angle n b) * (cos (angle n l) * Y z R b +
        ∑ i, price (angle n l) (angle n b) (X z R b i)) +
      sin (angle n l) * (cos (angle n b) * Y z R l +
        ∑ i, price (angle n b) (angle n l) (X z R l i)) :=
  split_transfer hz hR hb hl hk h _ _ fun _ _ _ _ =>
    paired_price (pair_of_split hb hl hk) (angle_pos hl) (angle_pos hb)

/-- Conditions on a scalar coefficient sufficient to omit the sibling correction. -/
structure Simple (c K : ℝ) : Prop where
  bound : sin c ^ 2 ≤ K * cos c
  endpoint : sin c * (π / 2 - c) ≤ K * log (1 + cos c / K)

/-- The uncompensated chord-layer inequality for a two-child split. -/
theorem split_simple (hz : Function.Injective z) (hR : 0 < R) (hb : 0 < b) (hl : 0 < l)
    (hk : b + l ≤ n / 2) (h : Lift z (b + l) B) {Mb Ml : ℝ}
    (hMb : Simple (angle n b) Mb) (hMl : Simple (angle n l) Ml) :
    sin (angle n (b + l)) * Y z R (b + l) ≤
      sin (angle n b) * (cos (angle n l) * Y z R b + Ml * V z R b) +
      sin (angle n l) * (cos (angle n b) * Y z R l + Mb * V z R l) := by
  have hp := pair_of_split hb hl hk
  have h₁ : Valid (angle n b) Mb := ⟨angle_pos hb, hp.right.2, hMb.bound⟩
  have h₂ : Valid (angle n l) Ml := ⟨angle_pos hl, hp.left.2, hMl.bound⟩
  unfold V
  rw [Finset.mul_sum, Finset.mul_sum]
  refine split_transfer hz hR hb hl hk h (fun x => Ml * phi x) (fun y => Mb * phi y) ?_
  intro x y v w hx hy hv hw hvw
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (D_le_price h₂ hx ⟨hv, by linarith⟩ hMl.endpoint) h₁.sin_pos.le)
    (mul_le_mul_of_nonneg_left
      (D_le_price h₁ hy ⟨hw, by linarith⟩ hMb.endpoint) h₂.sin_pos.le)

end Erdos1045.Perimeter
