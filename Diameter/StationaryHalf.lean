module

public import Diameter.StationarySymmetric
public import Diameter.StationaryWide

/-! # Sampling a single triangle of the Jacobian -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {e : Edges n} {r : Rows n} {Y : Input n} {W : Directions n}
  {w : Fin n → ℂ} {b : Table} {F : Input n → Input n}

theorem sample_error (hn : n ≤ 126) (hs : Separated (decode Y) (21/1000))
    (ha : Accurate e w F Y) (hd : ∀ j, Accurate e w F (step Y j)) (i j : Idx n) :
    |(F (step Y j) i : ℝ) - (F Y i : ℝ) - 4 * 10^70 * jac e w (decode Y) i j| ≤
      3 * 10^54 := by
  obtain ⟨l₂,u₂⟩ := abs_le.mp (ha i)
  obtain ⟨l₃,u₃⟩ := abs_le.mp (hd j i)
  obtain ⟨l₄,u₄⟩ := abs_le.mp (step_estimate e w hn hs i j)
  unfold stepSize at l₄ u₄
  exact abs_le.mpr ⟨by linarith only [l₂,u₃,l₄], by linarith only [u₂,l₃,u₄]⟩

theorem samples_transpose (hn : n ≤ 126) (hs : Separated (decode Y) (21/1000))
    (ha : Accurate e w F Y) (hd : ∀ j, Accurate e w F (step Y j)) (i j : Idx n) :
    |F (step Y j) i - F Y i - (F (step Y i) j - F Y j)| ≤ 6 * 10^54 := by
  have h₁ := sample_error hn hs ha hd i j
  have h₂ := sample_error hn hs ha hd j i
  rw [jac_symmetric] at h₂
  have h : |(F (step Y j) i : ℝ) - (F Y i : ℝ) -
      ((F (step Y i) j : ℝ) - (F Y j : ℝ))| ≤ 6 * 10^54 := by
    obtain ⟨hl,hu⟩ := abs_le.mp h₁
    obtain ⟨hl',hu'⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith only [hl,hu'], by linarith only [hu,hl']⟩
  exact_mod_cast h

def upperColumn (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n) (b : Table)
    (t : ℕ) : Bool :=
  let j := fromNumber n t
  onIdx fun i => decide (number j < number i) ||
    decide (|evalChange e r W Y j i - 4 * 10^51 * b (number i) (number j)| ≤ 10^54)

theorem check_upper (hn : n ≤ 126) (hs : checkSeparation Y = true)
    (hy : checkWide Y = true) (hw : Nearby W w) (hr : checkRows e r = true)
    (hb : ∀ i j, b i j = b j i)
    (h : Segment (upperColumn e r W Y b) 0 (3*n+3)) :
    checkSamples (eval e W) Y b = true := by
  have ht (i j : Idx n) (hij : number i ≤ number j) :
      |eval e W (step Y j) i - eval e W Y i - 4 * 10^51 * b (number i) (number j)| ≤ 10^54 := by
    have hh := h (number j) (Nat.zero_le _) (index j).isLt
    simp only [upperColumn,fromNumber_number] at hh
    have hi := onIdx_sound hh i
    simp only [Bool.or_eq_true,decide_eq_true_eq,evalChange_eq hr] at hi
    exact hi.resolve_left (not_lt.mpr hij)
  apply onIdx_complete
  intro j
  apply onIdx_complete
  intro i
  apply decide_eq_true
  rcases le_total (number i) (number j) with hij | hji
  · exact (ht i j hij).trans (by norm_num)
  obtain ⟨h₀,h₁⟩ := small_bare hy
  have hh := samples_transpose hn (separated_of_check hs) (wide_eval e hn hw h₀)
    (fun k => wide_eval e hn hw (h₁ k)) i j
  have hm := ht j i hji
  rw [hb (number j)] at hm
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  obtain ⟨hl',hu'⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith only [hl,hl'],by linarith only [hu,hu']⟩

theorem Packed.triangle_symm (w : ℕ) (rows : ℕ → ℕ) (i j : ℕ) :
    Packed.triangle w rows i j = Packed.triangle w rows j i := by
  rw [Packed.triangle,Packed.triangle,max_comm,min_comm]

end Erdos1045.Stationary.Grid
