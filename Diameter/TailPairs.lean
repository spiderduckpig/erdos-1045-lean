module

public import Diameter.Defs
public import Diameter.TailFree
public import Diameter.FrozenFrame

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n]

abbrev Pair (n : ℕ) [NeZero n] :=
  {p : ZMod n × ZMod n // p.2.val < (p.2 + p.1).val}

def ratios (z : ZMod n → ℂ) (p : Pair n) : ℂ := chord z p.val.1 p.val.2

theorem pair_ne_zero (p : Pair n) : p.val.1 ≠ 0 := by
  have h := p.property
  intro e
  simp [e] at h

def reverseEdge (n : ℕ) [NeZero n] : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (-p.1, p.2 + p.1)
  invFun p := (-p.1, p.2 + p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem sum_pairs (f : ZMod n → ZMod n → ℝ) (hz : ∀ i, f 0 i = 0)
    (hr : ∀ a i, f (-a) (i+a) = f a i) :
    ∑ p : Pair n, f p.val.1 p.val.2 = (∑ a, ∑ i, f a i) / 2 := by
  let P := fun p : ZMod n × ZMod n => p.2.val < (p.2 + p.1).val
  let g := fun p : ZMod n × ZMod n => if P p then f p.1 p.2 else 0
  have hs : ∑ p : Pair n, f p.val.1 p.val.2 = ∑ p, g p := by
    unfold g
    rw [← sum_filter]
    exact (sum_subtype (p := P) (univ.filter P) (by simp) (fun p => f p.1 p.2)).symm
  have he (p : ZMod n × ZMod n) : g p + g (reverseEdge n p) = f p.1 p.2 := by
    rcases p with ⟨a,i⟩
    simp only [g, P, reverseEdge, Equiv.coe_fn_mk, add_neg_cancel_right, hr]
    by_cases ha : a = 0
    · simp [ha, hz]
    have h : i.val ≠ (i+a).val := by
      intro e
      have h' : i = i+a := ZMod.val_injective n e
      exact ha (add_left_cancel (h'.symm.trans (add_zero i).symm))
    rcases h.lt_or_gt with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]
  rw [hs, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  have h := sum_congr (s₂ := univ) rfl fun p _ => he p
  rw [sum_add_distrib, Equiv.sum_comp (reverseEdge n) g, Fintype.sum_prod_type (fun p : ZMod n × ZMod n => f p.1 p.2)] at h
  exact h

theorem sum_ratios (z : ZMod n → ℂ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    ∑ p : Pair n, f (ratios z p) = (∑ a, ∑ i, f (chord z a i)) / 2 :=
  sum_pairs (fun a i => f (chord z a i)) (by simp [hf]) (fun a i => by rw [chord_reverse])

theorem sizeSq_ratios (z : ZMod n → ℂ) : Frozen.sizeSq (ratios z) = energy z :=
  sum_ratios z (fun x => ‖x‖ ^ 2) (by simp)

theorem realSq_ratios (z : ZMod n → ℂ) : Frozen.realSq (ratios z) = realEnergy z :=
  sum_ratios z (fun x => x.re ^ 2) (by simp)

theorem imagSq_ratios (z : ZMod n → ℂ) : Frozen.imagSq (ratios z) = imagEnergy z :=
  sum_ratios z (fun x => x.im ^ 2) (by simp)

def place (a i : ZMod n) (ha : a ≠ 0) : Pair n :=
  if h : i.val < (i+a).val then ⟨(a,i),h⟩
  else ⟨(-a, i+a), by
    change (i+a).val < (i+a+ -a).val
    rw [add_neg_cancel_right]
    refine lt_of_le_of_ne (le_of_not_gt h) fun e => ha ?_
    exact add_left_cancel ((ZMod.val_injective n e).trans (add_zero i).symm)⟩

theorem place_cases (a i : ZMod n) (ha : a ≠ 0) :
    (place a i ha).val = (a,i) ∨ (place a i ha).val = (-a,i+a) := by
  unfold place
  split <;> simp

theorem ratios_place (v : ZMod n → ℂ) (a i : ZMod n) (ha : a ≠ 0) :
    ratios v (place a i ha) = chord v a i := by
  unfold ratios
  rcases place_cases a i ha with h | h
  · rw [h]
  · rw [h]
    exact chord_reverse v a i

theorem place_reverse (a i : ZMod n) (ha : a ≠ 0) :
    place (-a) (i+a) (neg_ne_zero.mpr ha) = place a i ha := by
  apply Subtype.ext
  unfold place
  have hz : (i + a + -a).val = i.val := by rw [add_neg_cancel_right]
  split <;> split <;> simp only [neg_neg, add_neg_cancel_right, Prod.mk.injEq]
  · omega
  · have e : i.val = (i+a).val := by omega
    exact (ha (add_left_cancel ((ZMod.val_injective n e).symm.trans (add_zero i).symm))).elim

def slide (t : ZMod n) (p : Pair n) : Pair n :=
  place p.val.1 (p.val.2 + t) (pair_ne_zero p)

theorem slide_place (t a i : ZMod n) (ha : a ≠ 0) :
    slide t (place a i ha) = place a (i+t) ha := by
  have h (p : Pair n) (hp : p.val = (a,i)) : slide t p = place a (i+t) ha := by
    obtain ⟨x,hx⟩ := p
    change x = (a,i) at hp
    subst x
    rfl
  rcases place_cases a i ha with e | e
  · exact h _ e
  · have h' (p : Pair n) (hp : p.val = (-a,i+a)) : slide t p = place a (i+t) ha := by
      obtain ⟨x,hx⟩ := p
      change x = (-a,i+a) at hp
      subst x
      change place (-a) (i + a + t) _ = _
      rw [add_right_comm, place_reverse]
    exact h' _ e

theorem slide_cancel (t : ZMod n) (p : Pair n) : slide (-t) (slide t p) = p := by
  change slide (-t) (place p.val.1 (p.val.2 + t) (pair_ne_zero p)) = p
  rw [slide_place, add_neg_cancel_right]
  unfold place
  rw [dite_eq_left p.property]

def pairShift (t : ZMod n) : Equiv.Perm (Pair n) where
  toFun := slide t
  invFun := slide (-t)
  left_inv := slide_cancel t
  right_inv p := by simpa only [neg_neg] using slide_cancel (-t) p

theorem ratios_shift (v : ZMod n → ℂ) (t : ZMod n) (p : Pair n) :
    ratios v (pairShift t p) = chord v p.val.1 (p.val.2 + t) :=
  ratios_place _ _ _ (pair_ne_zero p)

theorem ratios_half (hm : n = 2 * m) {v : ZMod n → ℂ} (hv : ∀ i, v (i + m) = v i)
    (p : Pair n) : ratios v (pairShift m p) = -ratios v p := by
  rw [ratios_shift, chord_shift hm hv, ratios]

end Erdos1045.Tail
