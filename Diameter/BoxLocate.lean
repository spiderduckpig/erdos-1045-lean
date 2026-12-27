module

public import Diameter.Defs
public import Diameter.BoxArcs

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool}

/-- Integer formulation of the six free arcs, after a cyclic change of origin.
The transition intervals have width m in units of one twelfth of a slot. -/
def Located (s : Fin (2 * m) → Bool) : Prop :=
  ∃ (t : Fin (2 * m)) (p : ℤ), -11 ≤ p ∧ p ≤ 0 ∧
    ∀ k : ℕ, k < m →
      (p + m ≤ 12 * (k : ℤ) → 12 * (k : ℤ) < p + 4 * m →
        s ((k : Fin (2 * m)) + t) = false) ∧
      (p + 5 * m ≤ 12 * (k : ℤ) → 12 * (k : ℤ) < p + 8 * m →
        s ((k : Fin (2 * m)) + t) = true) ∧
      (p + 9 * m ≤ 12 * (k : ℤ) → s ((k : Fin (2 * m)) + t) = false)

def slotStart (p : ℤ) : ℕ := ((p + 11) / 12).toNat

theorem slotStart_bounds {p : ℤ} (hp : 0 ≤ p) :
    p ≤ 12 * (slotStart p : ℤ) ∧ 12 * (slotStart p : ℤ) ≤ p + 11 := by
  unfold slotStart
  omega

omit [NeZero m] in
theorem span_of_grid {a w y : ℕ} {p : ℤ} (hm : 15 ≤ m) (hp : -11 ≤ p) (hp' : p ≤ 0)
    (h₁ : p + m ≤ 12 * (w : ℤ) ∧ 12 * (w : ℤ) ≤ p + m + 11)
    (h₂ : p + 4 * m ≤ 12 * (a : ℤ) ∧ 12 * (a : ℤ) ≤ p + 4 * m + 11)
    (h₃ : p + 5 * m ≤ 12 * ((a : ℤ) + y) ∧ 12 * ((a : ℤ) + y) ≤ p + 5 * m + 11) :
    Span m a w y := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk hk'
  unfold Far
  omega

theorem Located.window (hs : Anti s) (hm : 15 ≤ m) (h : Located s) :
    ∃ (t : Fin (2 * m)) (a b c w y z : ℕ), Window (fun i => s (i + t)) a b c w y z := by
  obtain ⟨t, p, hp, hp', he⟩ := h
  let w := slotStart (p + m)
  let a := slotStart (p + 4 * m)
  let e := slotStart (p + 5 * m)
  let f := slotStart (p + 8 * m)
  let g := slotStart (p + 9 * m)
  have hw : p + m ≤ 12 * (w : ℤ) ∧ 12 * (w : ℤ) ≤ p + m + 11 :=
    slotStart_bounds (by omega)
  have ha : p + 4 * m ≤ 12 * (a : ℤ) ∧ 12 * (a : ℤ) ≤ p + 4 * m + 11 :=
    slotStart_bounds (by omega)
  have h₁ : p + 5 * m ≤ 12 * (e : ℤ) ∧ 12 * (e : ℤ) ≤ p + 5 * m + 11 :=
    slotStart_bounds (by omega)
  have h₂ : p + 8 * m ≤ 12 * (f : ℤ) ∧ 12 * (f : ℤ) ≤ p + 8 * m + 11 :=
    slotStart_bounds (by omega)
  have h₃ : p + 9 * m ≤ 12 * (g : ℤ) ∧ 12 * (g : ℤ) ≤ p + 9 * m + 11 :=
    slotStart_bounds (by omega)
  refine ⟨t, a, f - a, m - f, w, e - a, g - f,
    hs.shift t, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact span_of_grid hm hp hp' hw ha (by omega)
  · apply span_of_grid (p := p + 4 * m - 12 * a) hm <;> omega
  · apply span_of_grid (p := p + 8 * m - 12 * f) hm <;> omega
  · intro k hk hk'
    exact (he k (by omega)).1 (by omega) (by omega)
  · intro k hk hk'
    exact (he k (by omega)).2.1 (by omega) (by omega)
  · intro k hk hk'
    exact (he k hk').2.2 (by omega)

theorem Located.conclusion (hs : Anti s) (hm : 15 ≤ m) (h : Located s) (hk : KernelTest m) :
    ArcConclusion s := by
  obtain ⟨t, _, _, _, _, _, _, hw⟩ := h.window hs hm
  exact ArcConclusion.unshift t (hw.conclusion hk)

theorem arcTest_of_located (hm : 15 ≤ m) (hk : KernelTest m) {L : ℝ}
    (h : ∀ s : Fin (2 * m) → Bool, Anti s → loss s ≤ L → Located s) : ArcTest m L :=
  fun s hs hl => (h s hs hl).conclusion hs hm hk

end Erdos1045.Box
