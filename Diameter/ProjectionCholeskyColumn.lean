module

public import Diameter.ProjectionCholeskyRows

/-!
# Reconstruction of the centered column from unsigned residuals
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky.Quick

variable {n k i j : ℕ} {C : Table}

structure GoodStep (n : ℕ) (C : Table) (k : ℕ) : Prop where
  pos : 0 < d C k (rows n C k)
  upper : d C k (rows n C k) ≤ U
  room : rows n C k k % B + d C k (rows n C k) * d C k (rows n C k) +
    60000000000000000000 ≤ A C k k
  off : ∀ i, k < i → i < n →
    0 < coeff C k (rows n C k) i ∧ coeff C k (rows n C k) i ≤ 200000000000000000

theorem of_good (h : good n C k = true) : GoodStep n C k := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Packed.allRows_iff] at h
  obtain ⟨⟨⟨hp,hu⟩,hr⟩,ho⟩ := h
  refine ⟨hp,hu,hr,fun i hil hi => ?_⟩
  have h' := ho (i-(k+1)) (by omega)
  rwa [Nat.add_sub_of_le hil] at h'

theorem A_pos {x : ℤ} (hx : 0 < x.toNat) : (x.toNat:ℤ) = x := by omega

theorem GoodStep.diagonal (g : GoodStep n C k) (hs : Synced n C k)
    (hp : Prefix n C k) (hn : n ≤ 256) (hk : k < n) :
    (d C k (rows n C k):ℤ) = factor n C k k ∧
    reserve ≤ residualAt C k (Cholesky.rows n C k) k - factor n C k k * factor n C k k := by
  have h := g.room
  have ht : (A C k k:ℤ) = C k k * unit + bias := A_pos (by
    change 0 < A C k k
    omega)
  have he := (hs.entry hp hn le_rfl hk).2
  have he' : A C k k - rows n C k k % B - 60000000000000000000 =
      (residualAt C k (Cholesky.rows n C k) k - reserve).toNat := by
    unfold reserve
    omega
  have hd : (d C k (rows n C k):ℤ) = factor n C k k := by
    rw [d,he']
    simp only [factor,column, lt_self_iff_false, ↓reduceIte, pivot]
  refine ⟨hd,?_⟩
  rw [← hd, ← Nat.cast_mul]
  unfold reserve
  omega

theorem GoodStep.offdiag (g : GoodStep n C k) (hs : Synced n C k)
    (hp : Prefix n C k) (hn : n ≤ 256) (hil : k < i) (hi : i < n) :
    (coeff C k (rows n C k) i:ℤ) = factor n C i k + unit := by
  have hd := (g.diagonal hs hp hn (hil.trans hi)).1
  obtain ⟨hlo,he⟩ := hs.entry hp hn hil.le hi
  have hp' := g.pos
  have hu := g.upper
  have off := (g.off i hil hi).1
  have hx : rows n C k i % B < A C i k + U * d C k (rows n C k) := by
    by_contra! h
    simp only [coeff, Nat.sub_eq_zero_of_le h, Nat.zero_div, lt_self_iff_false] at off
  have hb : U * d C k (rows n C k) ≤ rows n C k i % B := by
    have hm := Nat.mul_le_mul_left U hu
    unfold U at hm ⊢
    unfold unit at hlo
    omega
  have ht : (A C i k:ℤ) = C i k * unit + bias := A_pos (by
    change 0 < A C i k
    omega)
  have hp'' : (factor n C k k) ≠ 0 := by omega
  rw [coeff, Int.natCast_ediv, Nat.cast_sub hx.le, Nat.cast_add, Nat.cast_mul,
    ht, hd, U_eq, factor_div n C hil, he]
  rw [show C i k * unit + bias + unit * factor n C k k - ↑(rows n C k i % B) =
      C i k * unit + bias - ↑(rows n C k i % B) + factor n C k k * unit by ring,
    Int.add_mul_ediv_left _ _ hp'']

theorem GoodStep.extend (g : GoodStep n C k) (hs : Synced n C k)
    (hp : Prefix n C k) (hn : n ≤ 256) (hk : k < n) :
    Prefix n C (k+1) := by
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
  · exact hp t h
  subst t
  obtain ⟨hd,hr⟩ := g.diagonal hs hp hn hk
  have hv : 0 < factor n C k k := by rw [← hd]; exact_mod_cast g.pos
  have ha (i : ℕ) (hi : i < n) : (factor n C i k).natAbs ≤ 100000000000000000 := by
    rcases lt_trichotomy i k with h | h | h
    · rw [factor_zero n C h]; decide
    · subst i
      have ht := g.upper
      unfold U at ht
      omega
    · have ht := g.off i h hi
      have hg := g.offdiag hs hp hn h hi
      unfold unit at hg
      omega
  have hdk : factor n C k k = pivot (residualAt C k (Cholesky.rows n C k) k) := by
    simp [factor, column]
  rw [hdk] at hv hr
  simp only [Cholesky.good,Bool.and_eq_true,decide_eq_true_eq,Packed.allRows_iff]
  exact ⟨⟨hv,hr⟩,ha⟩

end Erdos1045.SecantMatrix.Cholesky.Quick
