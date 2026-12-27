module

public import Diameter.SaturationSineEdges

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Fin.NatCast Real

variable {n m : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z}

/-- A usable arc consists of consecutive edges in boundary order whose
gap labels admit increasing lifts inside a single half turn. -/
structure Path (d : Chart z) (m : ℕ) where
  l : ℕ → ℕ
  strict : ∀ {i j}, i < j → j < m → l i < l j
  span : ∀ i, i < m → l i < l 0 + n
  next : ∀ i, i+1 < m → d.index (l i) + 1 = d.index (l (i+1))

namespace Path

variable (p : d.Path m) {a b : ℕ}

def U (a b : ℕ) : Finset ℕ := (Ico a b).image p.l

def B (i : ℕ) : Fin n := d.index (p.l 0) + i

def side : ℂ := if d.edge (p.l 0) = d.inc (p.l 0) then 1 else -1

def gap (i : ℕ) : Finset ℕ := Ico (p.l (i-1) + 1) (p.l i)

theorem norm_side : ‖p.side‖ = 1 := by unfold side; split <;> simp

theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j < m) : p.l i ≤ p.l j :=
  hij.eq_or_lt.elim (fun h => by rw [h]) (fun h => (p.strict h hj).le)

theorem subset (a : ℕ) (hb : b ≤ m) : p.U a b ⊆ Ico (p.l 0) (p.l 0+n) := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  have h := (mem_Ico.mp hi).2.trans_le hb
  exact mem_Ico.mpr ⟨p.mono (Nat.zero_le _) h,p.span _ h⟩

theorem sum_U {A : Type*} [AddCommMonoid A] (f : ℕ → A) (a : ℕ) (hb : b ≤ m) :
    (∑ k ∈ p.U a b, f k) = ∑ i ∈ Ico a b, f (p.l i) := by
  apply sum_image
  intro i hi j hj he
  have h₁ := (mem_Ico.mp hi).2.trans_le hb
  have h₂ := (mem_Ico.mp hj).2.trans_le hb
  rcases lt_trichotomy i j with h|h|h
  · exact ((p.strict h h₂).ne he).elim
  · exact h
  · exact ((p.strict h h₁).ne he.symm).elim

theorem label (i : ℕ) (hi : i < m) : d.index (p.l i) = p.B i := by
  induction i with
  | zero => simp [B]
  | succ i ih =>
    rw [← p.next i hi,ih (by omega),B,B,Nat.cast_succ,add_assoc]

theorem agrees (i : ℕ) (hi : i < m) :
    d.edge (p.l 0) = d.inc (p.l 0) ↔ d.edge (p.l i) = d.inc (p.l i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt := p.strict (Nat.lt_succ_self i) hi
    have h₀ := p.mono (Nat.zero_le i) (by omega)
    have hlt' := (p.span _ hi).trans_le (Nat.add_le_add_right h₀ n)
    exact (ih (by omega)).trans (d.sign_agrees hlt hlt' (p.next i hi))

theorem edge_eq (i : ℕ) (hi : i < m) :
    d.point (p.B (i+1)) - d.point (p.B i) = p.side * d.inc (p.l i) := by
  have hb : p.B (i+1) = p.B i + 1 := by rw [B,B,Nat.cast_add,Nat.cast_one,add_assoc]
  rw [hb,← p.label i hi]
  change d.edge (p.l i) = _
  unfold side
  split
  next h => rw [one_mul]; exact (p.agrees i hi).mp h
  next h => rw [neg_one_mul]; exact (d.edge_sign _).resolve_left ((p.agrees i hi).not.mp h)

/-- The same sign works for every slot of every subarc. -/
theorem chord (hab : a ≤ b) (hb : b ≤ m) :
    d.point (p.B b) - d.point (p.B a) = p.side * d.arc (p.U a b) := by
  change _ = _ * ∑ k ∈ p.U a b, d.inc k
  rw [p.sum_U _ a hb,mul_sum,← sum_Ico_sub (fun i => d.point (p.B i)) hab]
  exact sum_congr rfl fun i hi => p.edge_eq _ ((mem_Ico.mp hi).2.trans_le hb)

theorem arc_norm (hab : a ≤ b) (hb : b ≤ m) :
    ‖d.arc (p.U a b)‖ = ‖d.point (p.B b) - d.point (p.B a)‖ := by
  rw [p.chord hab hb,norm_mul,p.norm_side,one_mul]

theorem S_le (hab : a ≤ b) (hb : b ≤ m) : d.S (p.U a b) ≤ π/3 :=
  d.S_le (p.subset a hb) ((p.arc_norm hab hb).trans_le (d.point_le _ _))

theorem S_pos (hab : a < b) : 0 < d.S (p.U a b) :=
  d.S_pos ⟨p.l a,mem_image.mpr ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩,rfl⟩⟩

theorem gap_eq {i : ℕ} (hi : 0 < i) (him : i < m) :
    d.S (p.gap i) = (d.t (p.l i) - d.t (p.l (i-1)+1))/2 := by
  rw [S,gap,d.sum_interval (show p.l (i-1)+1 ≤ p.l i from p.strict (by omega) him)]

end Path

end Erdos1045.Sine.Chart
