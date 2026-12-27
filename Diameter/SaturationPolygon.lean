module

public import Diameter.SaturationHinges

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n : ℕ} {p : Fin n → ℂ} {B : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}

/-- A symmetric stress, tested on functions supported on opposite open arcs.
The last condition requires one positive coefficient across each diagonal. -/
structure PolygonStress (p : Fin n → ℂ) (B : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop where
  symm : ∀ x y, B x y = B y x
  add : ∀ x y z, B (x + y) z = B x z + B y z
  scale : ∀ (t : ℝ) x y, B (t • x) y = t * B x y
  kill : ∀ x, Plane p x → ∀ y, B x y = 0
  across : ∀ a b : Fin n, a < b → ∀ x y : Fin n → ℝ,
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    (∀ i, 0 < x i → a < i ∧ i < b) → (∀ i, 0 < y i → i < a ∨ b < i) →
    0 ≤ B x y ∧
    ((∃ i, a < i ∧ i < b) → (∃ j, j < a ∨ b < j) →
     (∀ i, a < i ∧ i < b → 0 < x i) → (∀ j, j < a ∨ b < j → 0 < y j) → 0 < B x y)

theorem positive_run {x : Fin n → ℝ} {l r c : Fin n}
    (he : ∀ i, l ≤ i ∧ i ≤ r) (hlc : l < c) (hcr : c < r)
    (hl : x l = 0) (hc : x c = 0) (hr : x r = 0)
    (hx : ∀ i, 0 ≤ x i) {i : Fin n} (hi : 0 < x i) :
    ∃ a b : Fin n, a < i ∧ i < b ∧ x a = 0 ∧ x b = 0 ∧
      (∃ j, j < a ∨ b < j) ∧ (∀ j, a < j ∧ j < b → 0 < x j) := by
  let s := univ.filter fun k => k < i ∧ x k = 0
  let t := univ.filter fun k => i < k ∧ x k = 0
  have smem (k : Fin n) : k ∈ s ↔ k < i ∧ x k = 0 := by simp [s]
  have tmem (k : Fin n) : k ∈ t ↔ i < k ∧ x k = 0 := by simp [t]
  have sli : l < i := (he i).1.lt_of_ne (by rintro rfl; exact hi.ne' hl)
  have sir : i < r := (he i).2.lt_of_ne (by rintro rfl; exact hi.ne' hr)
  have hs : s.Nonempty := ⟨l, (smem _).mpr ⟨sli,hl⟩⟩
  have ht : t.Nonempty := ⟨r, (tmem _).mpr ⟨sir,hr⟩⟩
  let a := s.max' hs
  let b := t.min' ht
  obtain ⟨hai,ha⟩ := (smem a).mp (s.max'_mem hs)
  obtain ⟨hib,hb⟩ := (tmem b).mp (t.min'_mem ht)
  have hpos (j : Fin n) (hj : a < j ∧ j < b) : 0 < x j := by
    refine (hx j).lt_of_ne ?_
    intro hj0
    rcases lt_trichotomy j i with h | rfl | h
    · exact hj.1.not_ge (le_max' _ _ ((smem j).mpr ⟨h,hj0.symm⟩))
    · exact hi.ne hj0
    · exact hj.2.not_ge (min'_le _ _ ((tmem j).mpr ⟨h,hj0.symm⟩))
  refine ⟨a,b,hai,hib,ha,hb,?_,hpos⟩
  rcases (he a).1.eq_or_lt with h | h
  · rcases (he b).2.eq_or_lt with h' | h'
    · exact ((hpos c ⟨h ▸ hlc, h'.symm ▸ hcr⟩).ne' hc).elim
    · exact ⟨r, Or.inr h'⟩
  · exact ⟨l, Or.inl h⟩

namespace PolygonStress

theorem zero_left (h : PolygonStress p B) (x : Fin n → ℝ) : B 0 x = 0 := by
  simpa using h.scale 0 0 x

theorem sub (h : PolygonStress p B) (x y z : Fin n → ℝ) :
    B (x - y) z = B x z - B y z := by
  have he := h.add (x - y) y z
  rw [sub_add_cancel] at he
  linarith

theorem replace_hinge (h : PolygonStress p B) (a b : Fin n) (x : Fin n → ℝ) :
    B (posHinge p a b) x = B (negHinge p a b) x := by
  rw [← sub_eq_zero, ← h.sub, hinge_diff]
  exact h.kill _ (chord_plane _ _ _) _

theorem hinge_self (h : PolygonStress p B) (ho : BoundaryOrder p) {a b : Fin n}
    (hab : a < b) (hin : ∃ i, a < i ∧ i < b) (hout : ∃ j, j < a ∨ b < j) :
    0 < B (posHinge p a b) (posHinge p a b) := by
  rw [h.replace_hinge, h.symm]
  exact (h.across a b hab (posHinge p a b) (negHinge p a b)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
    (fun i => (posHinge_pos ho hab i).mp) (fun i => (negHinge_pos ho hab i).mp)).2 hin hout
      (fun i => (posHinge_pos ho hab i).mpr) (fun i => (negHinge_pos ho hab i).mpr)

/-- A hinge pairs nonnegatively with every nonnegative residual vanishing at
its endpoints. Change the side of the hinge separately for the two arcs. -/
theorem hinge_nonneg (h : PolygonStress p B) (ho : BoundaryOrder p) {a b : Fin n}
    (hab : a < b) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : x a = 0) (hb : x b = 0) :
    0 ≤ B (posHinge p a b) x := by
  let y := fun i => if a < i ∧ i < b then x i else 0
  let z := fun i => if a < i ∧ i < b then 0 else x i
  have hsplit : x = y + z := by
    funext i; by_cases he : a < i ∧ i < b <;> simp [y,z,he]
  have hy (i : Fin n) : 0 ≤ y i := by unfold y; split <;> first | exact hx _ | exact le_rfl
  have hz (i : Fin n) : 0 ≤ z i := by unfold z; split <;> first | exact hx _ | exact le_rfl
  have hys (i : Fin n) (hi : 0 < y i) : a < i ∧ i < b := by
    by_contra he; simp [y,he] at hi
  have hzs (i : Fin n) (hi : 0 < z i) : i < a ∨ b < i := by
    have hia : i ≠ a := by rintro rfl; simp [z,ha] at hi
    have hib : i ≠ b := by rintro rfl; simp [z,hb] at hi
    by_contra! he
    have hh : a < i ∧ i < b := ⟨he.1.lt_of_ne hia.symm, he.2.lt_of_ne hib⟩
    simp [z,hh] at hi
  have h₁ := (h.across a b hab y (negHinge p a b) hy
    (fun _ => le_max_right _ _) hys (fun i => (negHinge_pos ho hab i).mp)).1
  have h₂ := (h.across a b hab (posHinge p a b) z
    (fun _ => le_max_right _ _) hz (fun i => (posHinge_pos ho hab i).mp) hzs).1
  rw [hsplit, h.symm, h.add, h.symm y, h.replace_hinge, h.symm _ y, h.symm z]
  exact add_nonneg h₁ h₂

/-- Subtract maximal positive hinges until no vertex remains above the plane.
Every subtraction is compatible with all zeros acquired so far. -/
theorem normalized_zero (h : PolygonStress p B) (ho : BoundaryOrder p)
    {l c r : Fin n} (he : ∀ i, l ≤ i ∧ i ≤ r) (hlc : l < c) (hcr : c < r)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hl : x l = 0) (hc : x c = 0) (hr : x r = 0)
    (hB : B x x ≤ 0) : x = 0 := by
  let supp := fun y : Fin n → ℝ => univ.filter fun i => 0 < y i
  have hm (y : Fin n → ℝ) (i : Fin n) : i ∈ supp y ↔ 0 < y i := by simp [supp]
  suffices hs : ∀ k : ℕ, (supp x).card < k → x = 0 from hs _ (Nat.lt_succ_self _)
  intro k
  induction k generalizing x with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    by_cases hpos : ∃ i, 0 < x i
    · obtain ⟨i, hi⟩ := hpos
      obtain ⟨a,b,hai,hib,ha,hb,hout,hrun⟩ := positive_run he hlc hcr hl hc hr hx hi
      have hab := hai.trans hib
      let f := posHinge p a b
      have hf (j : Fin n) : 0 ≤ f j := le_max_right _ _
      have hfp : 0 < f i := (posHinge_pos ho hab i).mpr ⟨hai,hib⟩
      obtain ⟨t,ht,j,hj,hj'⟩ := scale_to_zero x f ⟨i,hfp⟩
      have hxj := hrun j ((posHinge_pos ho hab j).mp hj)
      have ht' : 0 < t := pos_of_mul_pos_left (hj'.symm ▸ hxj : 0 < t * f j) hj.le
      let y := x - t • f
      have hle (u : Fin n) : y u ≤ x u := sub_le_self _ (mul_nonneg ht'.le (hf u))
      have hy (u : Fin n) : 0 ≤ y u := by
        change 0 ≤ x u - t * f u
        rcases (hf u).eq_or_lt with hu | hu
        · rw [← hu, mul_zero, sub_zero]; exact hx u
        · exact sub_nonneg.mpr (ht u hu)
      have hy0 (u : Fin n) (hu : x u = 0) : y u = 0 := le_antisymm ((hle u).trans_eq hu) (hy u)
      have hyj : y j = 0 := sub_eq_zero.mpr hj'.symm
      have hlt : (supp y).card < (supp x).card := by
        apply card_lt_card
        refine ⟨fun u hu => (hm _ _).mpr (((hm _ _).mp hu).trans_le (hle u)), ?_⟩
        exact fun hsub => ((hm _ _).mp (hsub ((hm _ _).mpr hxj))).ne' hyj
      have hfy : 0 ≤ B f y := h.hinge_nonneg ho hab y hy (hy0 a ha) (hy0 b hb)
      have hff : 0 < B f f := h.hinge_self ho hab ⟨i,hai,hib⟩ hout
      have heq : x = y + t • f := (sub_add_cancel x (t • f)).symm
      have hyy : B y y < 0 := by
        rw [heq, h.add, h.scale, h.symm y, h.add, h.scale, h.symm f (y + t • f),
          h.add, h.scale, h.symm y f] at hB
        linarith only [hB, mul_nonneg ht'.le hfy, mul_pos ht' (mul_pos ht' hff)]
      have hyz := ih y hy (hy0 l hl) (hy0 c hc) (hy0 r hr) hyy.le (by omega)
      rw [hyz, h.zero_left] at hyy
      exact (lt_irrefl _ hyy).elim
    · push Not at hpos
      exact funext fun i => le_antisymm (hpos i) (hx i)

/-- A strict polygon stress has no nonpositive heights modulo affine functions. -/
theorem affine (h : PolygonStress p B) (ho : BoundaryOrder p) (hn : 3 ≤ n)
    (x : Fin n → ℝ) (hx : B x x ≤ 0) : Plane p x := by
  obtain ⟨u,l,c,r,hu,he,hlc,hcr,hux,hl,hc,hr⟩ := normalize_heights ho hn x
  have hB : B (x-u) (x-u) ≤ 0 := by
    rw [h.sub, h.kill u hu, sub_zero, h.symm, h.sub, h.kill u hu, sub_zero]
    exact hx
  have hz := h.normalized_zero ho he hlc hcr (x-u)
    (fun i => sub_nonneg.mpr (hux i)) (sub_eq_zero.mpr hl.symm)
    (sub_eq_zero.mpr hc.symm) (sub_eq_zero.mpr hr.symm) hB
  exact sub_eq_zero.mp hz ▸ hu

theorem nonneg (h : PolygonStress p B) (ho : BoundaryOrder p) (hn : 3 ≤ n)
    (x : Fin n → ℝ) : 0 ≤ B x x := by
  by_contra! he
  exact he.ne (h.kill _ (h.affine ho hn x he.le) _)

end PolygonStress

end Erdos1045.Saturation
