module

public import Diameter.SaturationPolygon
public import Diameter.ConvexGreenBound
public import Diameter.GraphAcross

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n l m : ℕ} [NeZero n] [NeZero l] [NeZero m]
  {z : Fin n → ℂ} {F : Fin n → Fin n → ℝ} {G : SimpleGraph (Fin n)}

/-- Cycle energy with prescribed edge weights. -/
def edgePair (w x y : Fin l → ℝ) : ℝ :=
  ∑ r, (w r)⁻¹ * (x (r+1) - x r) * (y (r+1) - y r)

/-- Green energy on a subset of the vertices of the force polygon. -/
def greenPair (F : Fin n → Fin n → ℝ) (T : Fin n → Fin l) (x y : Fin l → ℝ) : ℝ :=
  ∑ i, ∑ j, green F i j * x (T i) * y (T j)

def targetStart (o : ContactOrder G m) (i : Fin n) := o.siteStart i + Word.half m

/-- Twice the form on all heights of the force polygon. -/
def forcePair (o : ContactOrder G m) (F : Fin n → Fin n → ℝ) (w x y : Fin (2*m) → ℝ) : ℝ :=
  edgePair w x y - greenPair F o.siteStart x y - greenPair F (targetStart o) x y

omit [NeZero l] in
theorem greenPair_symm (h : BoundaryGreen z F) (T : Fin n → Fin l) (x y : Fin l → ℝ) :
    greenPair F T x y = greenPair F T y x := by
  unfold greenPair
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.symm j i]
  ring

theorem forcePair_symm (o : ContactOrder G m) (h : BoundaryGreen z F)
    (w x y : Fin (2*m) → ℝ) : forcePair o F w x y = forcePair o F w y x := by
  unfold forcePair
  rw [greenPair_symm h _ x y, greenPair_symm h _ x y]
  congr 2
  exact sum_congr rfl fun i _ => by ring

theorem forcePair_add (o : ContactOrder G m) (F : Fin n → Fin n → ℝ)
    (w x y u : Fin (2*m) → ℝ) :
    forcePair o F w (x+y) u = forcePair o F w x u + forcePair o F w y u := by
  simp only [forcePair, greenPair, edgePair, Pi.add_apply, add_sub_add_comm, mul_add, add_mul,
    sum_add_distrib]

theorem forcePair_smul (o : ContactOrder G m) (F : Fin n → Fin n → ℝ)
    (w : Fin (2*m) → ℝ) (t : ℝ) (x y : Fin (2*m) → ℝ) :
    forcePair o F w (t • x) y = t * forcePair o F w x y := by
  simp only [forcePair, greenPair, edgePair, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
  apply congrArg₂ ((· - ·) : ℝ → ℝ → ℝ)
  · apply congrArg₂ ((· - ·) : ℝ → ℝ → ℝ)
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem separated_arcs {a b i j : Fin l}
    (hi : a < i ∧ i < b) (hj : j < a ∨ b < j) :
    i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i := by
  have hl : 1 < l := by omega
  have hi' : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' (by omega)
  have hone : (1 : Fin l).val = 1 := (Fin.val_one' l).trans (Nat.mod_eq_of_lt hl)
  have hj' := Fin.val_add_eq_ite j 1
  rw [hone] at hj'
  split at hj' <;> omega

theorem edgePair_zero (w x y : Fin l → ℝ) {a b : Fin l}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hi : ∀ i, 0 < x i → a < i ∧ i < b) (hj : ∀ j, 0 < y j → j < a ∨ b < j) :
    edgePair w x y = 0 := by
  have hsep (i j : Fin l) (h : 0 < x i) (h' : i = j ∨ i+1 = j ∨ j+1 = i) : y j = 0 := by
    refine le_antisymm (le_of_not_gt fun h'' => ?_) (hy _)
    obtain ⟨hn,hn',hn''⟩ := separated_arcs (hi i h) (hj j h'')
    exact h'.elim hn (fun he => he.elim hn' hn'')
  refine sum_eq_zero fun r _ => ?_
  rcases (hx r).eq_or_lt with hr | hr
  · rcases (hx (r+1)).eq_or_lt with hr' | hr'
    · simp [← hr, ← hr']
    · rw [hsep _ (r+1) hr' (.inl rfl), hsep _ r hr' (.inr (.inr rfl)), sub_zero, mul_zero]
  · rw [hsep _ (r+1) hr (.inr (.inl rfl)), hsep _ r hr (.inl rfl), sub_zero, mul_zero]

omit [NeZero l] in
theorem greenPair_negative (h : BoundaryGreen z F) (T : Fin n → Fin l)
    (x y : Fin l → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, 0 < x i → 0 < y i → False) :
    greenPair F T x y ≤ 0 ∧
      (∀ i j, 0 < x (T i) → 0 < y (T j) → greenPair F T x y < 0) := by
  let f := fun i j => -(green F i j * x (T i) * y (T j))
  have hpos (i j : Fin n) (hi : 0 < x (T i)) (hj : 0 < y (T j)) : 0 < f i j := by
    have hn : i ≠ j := by rintro rfl; exact hs _ hi hj
    exact neg_pos.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (h.negative i j hn) hi) hj)
  have hn (i j : Fin n) : 0 ≤ f i j := by
    rcases (hx (T i)).eq_or_lt with hi | hi
    · simp [f, ← hi]
    rcases (hy (T j)).eq_or_lt with hj | hj
    · simp [f, ← hj]
    exact (hpos i j hi hj).le
  have he : -greenPair F T x y = ∑ i, ∑ j, f i j := by
    simp only [greenPair, f, sum_neg_distrib]
  constructor
  · rw [← neg_nonneg, he]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j
  · intro i j hi hj
    rw [← neg_pos, he]
    exact sum_pos' (fun u _ => sum_nonneg fun v _ => hn u v)
      ⟨i, mem_univ _, sum_pos' (fun v _ => hn i v) ⟨j, mem_univ _, hpos i j hi hj⟩⟩

theorem forcePair_across (o : ContactOrder G m) (h : BoundaryGreen z F)
    (hns : ∀ i, ∃ a b, G.Adj a b ∧ a ≠ i ∧ b ≠ i) (w : Fin (2*m) → ℝ)
    (a b : Fin (2*m)) (hab : a < b) (x y : Fin (2*m) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hi : ∀ i, 0 < x i → a < i ∧ i < b) (hj : ∀ j, 0 < y j → j < a ∨ b < j) :
    0 ≤ forcePair o F w x y ∧
    ((∃ i, a < i ∧ i < b) → (∃ j, j < a ∨ b < j) →
     (∀ i, a < i ∧ i < b → 0 < x i) → (∀ j, j < a ∨ b < j → 0 < y j) →
        0 < forcePair o F w x y) := by
  have hs (i : Fin (2*m)) (h₁ : 0 < x i) (h₂ : 0 < y i) : False :=
    (separated_arcs (hi i h₁) (hj i h₂)).1 rfl
  obtain ⟨h₁,h₁'⟩ := greenPair_negative h o.siteStart x y hx hy hs
  obtain ⟨h₂,h₂'⟩ := greenPair_negative h (targetStart o) x y hx hy hs
  rw [forcePair, edgePair_zero w x y hx hy hi hj]
  constructor
  · linarith only [h₁,h₂]
  intro hin hout hx' hy'
  obtain ⟨i,j,he⟩ := o.crossing_starts hns a b hab hin hout
  rcases he with ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩
  · have hneg := h₁' i j (hx' _ ⟨hi,hj⟩) (hy' _ hk)
    linarith only [hneg,h₂]
  · have hneg := h₂' i j (hx' _ ⟨hi,hj⟩) (hy' _ hk)
    linarith only [hneg,h₁]

end Erdos1045.Saturation
