module

public import Diameter.FiltersTrial

@[expose] public section

namespace Erdos1045.Filters

open GridAngle

def zipCheck (m : ℕ) (b R : ℚ) : List Sample → List (Bool × Band ℚ) → Bool
  | [], [] => true
  | a :: as, p :: ps => wordCheck m b R a p && zipCheck m b R as ps
  | _, _ => false

def batch (m : ℕ) (b R : ℚ) (rows : List (Bool × Band ℚ)) : Bool :=
  zipCheck m b R (samples m) rows &&
    (List.range m).all fun i =>
      decide (angleCap (2*m) (i+1) ≤ b ∧ radiusCap (2*m) (i+1) ≤ R)

theorem zipCheck_sound {m : ℕ} {b R : ℚ} {as : List Sample} {rows : List (Bool × Band ℚ)}
    (h : zipCheck m b R as rows = true) {a : Sample} (ha : a ∈ as) :
    ∃ row, wordCheck m b R a row = true := by
  induction as generalizing rows with
  | nil => simp at ha
  | cons a' as ih =>
    cases rows with
    | nil => simp [zipCheck] at h
    | cons r rs =>
      rw [zipCheck, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | h'
      · exact ⟨r, h.1⟩
      · exact ih h.2 h'

def Discount (m : ℕ) [NeZero m] : Prop :=
  ∀ a ∈ samples m, Facts m a.x → ∀ P : ℝ, 0 ≤ P →
    P^2 = 2*‖Tail.first (Box.field (word m a.x))‖^2 →
    ∃ b R : ℚ, ∃ q : Band ℝ, Beats m a P b R q ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m →
        (angleCap (2*m) k : ℝ) ≤ (b:ℝ) ∧ (radiusCap (2*m) k : ℝ) ≤ (R:ℝ)

theorem batch_sound {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 63)
    {b R : ℚ} {rows : List (Bool × Band ℚ)}
    (h : batch m b R rows = true) : Discount m := by
  rw [batch, Bool.and_eq_true] at h
  intro a ha hf P hp hp'
  obtain ⟨row,hrow⟩ := zipCheck_sound h.1 ha
  refine ⟨b,R,row.2.cast,word_sound hl hu hf ha hrow hp hp',?_⟩
  intro k hk hk'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hi := List.all_eq_true.mp h.2 i (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hi
  exact ⟨Rat.cast_le.mpr hi.1, Rat.cast_le.mpr hi.2⟩

end Erdos1045.Filters
