module

public import Diameter.SmallSymmetry
public import Diameter.SmallCatalog8
public import Diameter.StationaryBoundary8
public import Diameter.StationaryOrientation

@[expose] public section

namespace Erdos1045.Small

open Sine Stationary Stationary.Order8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem Catalog8.winning_word (h : Catalog8) {z : Fin 8 → ℂ} (p : Chart z)
    (hw : List.ofFn p.c ∈ words 8) (hz : Optimal z) :
    List.ofFn p.c = [1,1,2,2,2] := by
  rw [words_8] at hw
  simp only [words8,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · have hlow : ((2235/10000:ℚ):ℝ) < Real.log (Δ z / (8:ℝ)^8) := by
      apply lt_trans _ (log_lower_8 hz)
      norm_num
    exact False.elim ((h.r0 p hcase hz.injective).asymm (p.represents.min_score hz.injective hlow))
  · exact False.elim ((h.r1 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r2 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r3 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r5 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r4 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r6 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r7 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact hcase
  · exact False.elim ((h.r9 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))
  · exact False.elim ((h.r10 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_eight hz)))

theorem Catalog8.description (h : Catalog8) : Word.Description (m := 4) (points root) := by
  have hg : Word.Gauge (points root) := gauge_of_correlation stationary (by
    rw [Word.correlation, Complex.re_sum]
    exact positive_alignment)
  have hr : Word.Realization (Word.canonical 4) (points root) :=
    ⟨Word.anti_canonical 4, canonical.1, canonical.2.1, canonical.2.2, boundary, hg⟩
  have hd := reflect_chart (by decide) h.optimal seed 3 (by decide) h.winning_word h.r8
  exact description_of_reflect (by decide) (by decide) hr h.optimal h.matched
    (reflect_fixed (by decide) (by decide) hr hd)

theorem Catalog8.symmetry_count (h : Catalog8) :
    Nat.card {p : Equiv.Perm (Fin 8) // Word.SameDistances (points root) (points root ∘ p)} = 2 := by
  simpa [show ¬(3 : ℕ) ∣ 4 by decide] using h.description.symmetry_count (by decide)

end Erdos1045.Small
