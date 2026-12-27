module

public import Diameter.SmallSymmetry
public import Diameter.SmallCatalog10
public import Diameter.StationaryBoundary10
public import Diameter.StationaryOrientation

@[expose] public section

namespace Erdos1045.Small

open Sine Stationary Stationary.Order10

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem Catalog10.winning_word (h : Catalog10) {z : Fin 10 → ℂ} (p : Chart z)
    (hw : List.ofFn p.c ∈ words 10) (hz : Optimal z) :
    List.ofFn p.c = [1,1,2,1,1,2,2] := by
  rw [words_10] at hw
  simp only [words10,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · exact False.elim ((h.r0 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r1 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r2 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r4 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r8 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r3 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r5 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r9 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r11 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r6 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r7 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r10 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r12 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r17 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r15 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r19 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r24 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r13 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r18 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r16 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r20 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r25 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r22 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r26 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r28 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r14 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r21 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r23 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r27 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r29 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact hcase
  · exact False.elim ((h.r31 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))
  · exact False.elim ((h.r32 p hcase hz.injective).asymm (p.represents.min_score hz.injective (below_ten hz)))

theorem Catalog10.description (h : Catalog10) : Word.Description (m := 5) (points root) := by
  have hg : Word.Gauge (points root) := gauge_of_correlation stationary (by
    rw [Word.correlation, Complex.re_sum]
    exact positive_alignment)
  have hr : Word.Realization (Word.canonical 5) (points root) :=
    ⟨Word.anti_canonical 5, canonical.1, canonical.2.1, canonical.2.2, boundary, hg⟩
  have hd := reflect_chart (by decide) h.optimal seed 2 (by decide) h.winning_word h.r30
  exact description_of_reflect (by decide) (by decide) hr h.optimal h.matched
    (reflect_fixed (by decide) (by decide) hr hd)

theorem Catalog10.symmetry_count (h : Catalog10) :
    Nat.card {p : Equiv.Perm (Fin 10) // Word.SameDistances (points root) (points root ∘ p)} = 2 := by
  simpa [show ¬(3 : ℕ) ∣ 5 by decide] using h.description.symmetry_count (by decide)

end Erdos1045.Small
