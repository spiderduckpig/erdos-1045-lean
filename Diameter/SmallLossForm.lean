module

public import Diameter.SmallSpans

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Set Form

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

namespace Span

variable (A : κ → Span ι) (x : ι → ℝ)

/-- An angular sum, expressed as a list of positive half-spans with multiplicities. -/
abbrev Mix (κ : Type*) := List (κ × ℕ)

def mix (L : Mix κ) (f : κ → ℝ) := ∑ i : Fin L.length, (L[i].2:ℝ) * f L[i].1

def charge (L : Mix κ) (a : ℝ) : Form ι κ :=
  total univ fun i : Fin L.length =>
    scale ((L[i].2:ℝ) * (A L[i].1).a / a) (rebate A L[i].1)

theorem val_charge {L : Mix κ} {a z : ℝ} (h : ∀ k, (A k).Valid x)
    (ha : 0 < a) (hz : 0 < z) (hr : mix L (fun k => (A k).a) = a)
    (hs : mix L (fun k => (A k).atX x) = z) :
    Φ (z/a) ≤ val x (remainder A x) (charge A L a) := by
  rw [charge,val_total]
  simp_rw [val_scale,val_rebate A x _ (h _)]
  exact transfer (ι := Fin L.length) (s := univ) (w := fun i : Fin L.length => (L[i].2:ℝ))
    (a := fun i : Fin L.length => (A L[i].1).a) (z := fun i : Fin L.length => (A L[i].1).atX x)
    (fun i _ => half_pi_mem (h L[i].1).1) (fun i _ => half_pi_mem (h L[i].1).2.1)
    (fun i _ => by positivity) ha hz hr hs

/-- The reference angle and projection for a loss numerator H. -/
structure Numerator (ι κ : Type*) where
  a : ℝ
  b : ℝ
  v : ι → ℝ
  main : Mix κ
  back : Option (Mix κ)

def Numerator.angle (H : Numerator ι κ) (x : ι → ℝ) := H.a + dot H.v x

def Numerator.Valid (H : Numerator ι κ) (A : κ → Span ι) (x : ι → ℝ) : Prop :=
  H.a ∈ Ioo 0 π ∧ H.angle x ∈ Ioo 0 π ∧
    mix H.main (fun k => (A k).a) = H.a ∧
    mix H.main (fun k => (A k).atX x) = H.angle x ∧
    match H.back with
    | none => H.b ∈ Ioo 0 π ∧ H.angle x ≤ H.b
    | some m => mix m (fun k => (A k).a) = π-H.a ∧
       mix m (fun k => (A k).atX x) = π-H.angle x

def numeratorCost (H : Numerator ι κ) : Form ι κ :=
  charge A H.main H.a - scale (cos H.a / sin H.a) (lin H.v) +
    match H.back with
    | none => scale (U H.a H.b) (sq H.v)
    | some m => charge A m (π-H.a) + scale (117/1000) (sq H.v)

theorem val_numerator {H : Numerator ι κ} (h : ∀ k, (A k).Valid x) (hH : H.Valid A x) :
    log (sin H.a / sin (H.angle x)) ≤ val x (remainder A x) (numeratorCost A H) := by
  obtain ⟨ha,hz,hr,hs,hb⟩ := hH
  have hh := val_charge A x h ha.1 hz.1 hr hs
  have he : H.angle x - H.a = dot H.v x := by simp [Numerator.angle]
  unfold numeratorCost
  cases hbk : H.back with
  | none =>
    rw [hbk] at hb
    have h₁ := B_upper ha hz hb.1 hb.2
    rw [B,he] at h₁
    simp only [val_add,val_sub,val_scale,val_lin,val_sq]
    linarith
  | some m =>
    rw [hbk] at hb
    have hh' := val_charge A x h (sub_pos.mpr ha.2) (sub_pos.mpr hz.2) hb.1 hb.2
    have h₁ := B_two_poles ha hz
    rw [B,he] at h₁
    simp only [val_add,val_sub,val_scale,val_lin,val_sq]
    linarith

structure Piece (ι κ : Type*) where
  left : κ
  right : κ
  gap : κ
  H : Numerator ι κ

def Piece.value (p : Piece ι κ) (k : κ) (f : κ → ℝ) (t : ℝ) :=
  loss (f p.left) (f p.right) (f p.gap) t (f k)

def refLoss (k : κ) (p : Piece ι κ) := p.value k (fun j => (A j).a) p.H.a

def actualLoss (k : κ) (p : Piece ι κ) :=
  p.value k (fun j => (A j).atX x) (p.H.angle x)

def pieceCost (k : κ) (p : Piece ι κ) : Form ι κ :=
  scale 2 (sine A k) - sine A p.left - sine A p.right - sine A p.gap +
    numeratorCost A p.H

theorem loss_ratio {a b c d e u v w y z : ℝ}
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (hc : c ∈ Ioo 0 π)
    (hd : d ∈ Ioo 0 π) (he : e ∈ Ioo 0 π)
    (hu : u ∈ Ioo 0 π) (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hy : y ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    -log (loss u v w y z / loss a b c d e) =
      2 * log (sin z/sin e) - log (sin u/sin a) - log (sin v/sin b) -
      log (sin w/sin c) + log (sin d/sin y) := by
  have := sin_pos_of_mem_Ioo ha
  have := sin_pos_of_mem_Ioo hb
  have := sin_pos_of_mem_Ioo hc
  have := sin_pos_of_mem_Ioo hd
  have := sin_pos_of_mem_Ioo he
  have := sin_pos_of_mem_Ioo hu
  have := sin_pos_of_mem_Ioo hv
  have := sin_pos_of_mem_Ioo hw
  have := sin_pos_of_mem_Ioo hy
  have := sin_pos_of_mem_Ioo hz
  unfold loss
  repeat rw [log_div (by positivity) (by positivity)]
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [log_pow,log_pow]
  push_cast
  ring

theorem val_piece (k : κ) (p : Piece ι κ) (h : ∀ i, (A i).Valid x) (hp : p.H.Valid A x) :
    -log (actualLoss A x k p / refLoss A k p) ≤ val x (remainder A x) (pieceCost A k p) := by
  have ha (i : κ) := half_pi_mem (h i).1
  have hz (i : κ) := half_pi_mem (h i).2.1
  rw [actualLoss,refLoss,Piece.value,Piece.value,
    loss_ratio (ha _) (ha _) (ha _) hp.1 (ha _) (hz _) (hz _) (hz _) hp.2.1 (hz _)]
  simp only [pieceCost,val_add,val_sub,val_scale,val_sine A x _ (h _)]
  exact add_le_add_right (val_numerator A x h hp) _

end Span

end Erdos1045.Sine
