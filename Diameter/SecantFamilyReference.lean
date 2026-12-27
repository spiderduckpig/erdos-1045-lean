module

public import Diameter.Defs
public import Diameter.SecantBoxes
public import Diameter.SecantFamily
public import Diameter.FiltersWord

/-!
# Word-indexed certificates for the auxiliary polygons

A single regular-frame enclosure is shared by all representatives of the
order. The integer price tables have the same format as those for the
isolated root.
-/

@[expose] public section

namespace Erdos1045.Secant.Price.Family

open ReferenceBoxes

variable {m : ℕ} [NeZero m] (f : Family (2*m))

def checkVertices (terms code : ℕ) : Bool :=
  (List.finRange (2*m)).all fun i ↦
    withinVertex scale (f.Z code i) (vertex (Filters.word m code) terms i)

def box (code : ℕ) (i : Fin (2*m)) : CQI := (f.Z code i).box scale

def transverseBox (terms code : ℕ) (i : Fin m) : QI :=
  (transversePart (Filters.word m code) terms i).round (10^22)

variable {f} {terms code : ℕ}

theorem near (ha : (SecantMatrix.Enclosure.Regular.eps m terms).Away)
    (hc : f.checkVertices terms code = true) (i : Fin (2*m)) :
    (f.Z code i).Near (scale * reference (Filters.word m code) i) 1 :=
  withinVertex_sound (List.all_eq_true.mp hc i (List.mem_finRange _)) (vertex_holds ha i)

theorem box_holds (ha : (SecantMatrix.Enclosure.Regular.eps m terms).Away)
    (hc : f.checkVertices terms code = true) (i : Fin (2*m)) :
    (f.box code i).Holds (reference (Filters.word m code) i) :=
  Tick.box_holds (by decide : 0 < scale) (near ha hc i)

theorem transverseBox_holds (ha : (SecantMatrix.Enclosure.Regular.eps m terms).Away)
    (hm : 1 < m) (code : ℕ) (i : Fin m) :
    (transverseBox terms code i).Holds
      (transverse mid (epsilon m) (reference (Filters.word m code)) i) := by
  rw [reference, transverse_lift hm]
  exact (transversePart_holds ha i).round _ (by decide)

theorem exclusion {lam : Fin (2*m) → ℝ} {t τ δ : ℝ}
    (ha : (SecantMatrix.Enclosure.Regular.eps m terms).Away)
    (hc : f.checkVertices terms code = true)
    (hb : f.checkBasis = true) (hp : f.checkPrices code = true)
    (hm : 1 < m)
    (hn : SecantMatrix.NegDef (losingMatrix (Filters.word m code)
      (reference (Filters.word m code)) (f.L code) (f.K code) lam t τ δ)) :
    Exclusion (Filters.word m code) (reference (Filters.word m code))
      (f.L code) (f.K code) B U lam t τ δ :=
  exclusion_of_reference hm (injective hb hp (near ha hc)) (prices hb hp (near ha hc)) hn

end Erdos1045.Secant.Price.Family
