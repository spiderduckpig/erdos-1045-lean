module

public import Diameter.WordGraphs16
public import Diameter.SecantFinal16
public import Diameter.SecantFinal18
public import Diameter.RegularClose20
public import Diameter.RegularClose22
public import Diameter.SecantFinal24
public import Diameter.SecantFinal26
public import Diameter.SecantFinal28
public import Diameter.SecantFinal30
public import Diameter.SecantFinal32

/-!
# The balanced diameter graph at every even order at least sixteen
-/

@[expose] public section

namespace Erdos1045

theorem Word.descriptions16_32 : Word.Descriptions16_32 where
  n16 := ⟨_, Secant.Order16.result⟩
  n18 := ⟨_, Secant.Order18.result⟩
  n20 := ⟨_, Secant.Order20.description⟩
  n22 := ⟨_, Secant.Order22.description⟩
  n24 := ⟨_, Secant.Order24.result⟩
  n26 := ⟨_, Secant.Order26.result⟩
  n28 := ⟨_, Secant.Order28.result⟩
  n30 := ⟨_, Secant.Order30.result⟩
  n32 := ⟨_, Secant.Order32.result⟩

theorem Optimal.diameter_contacts {n : ℕ} {x : Fin n → ℂ} (hx : Optimal x)
    (hn : 16 ≤ n) (he : Even n) : LargeContacts x :=
  hx.even_contacts16 Word.descriptions16_32 hn he

theorem Optimal.diameter_leaves {n : ℕ} {x : Fin n → ℂ} (hx : Optimal x)
    (hn : 16 ≤ n) (he : Even n) (ho : BoundaryOrder x) :
    ∃ t : Fin n, ∀ i : Fin n, (∃! j, ‖x (i + t) - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = (n + 1) / 3 ∨ i.val = (2 * n + 1) / 3 :=
  hx.spaced_leaves16 Word.descriptions16_32 hn he ho

theorem even_orbit16_32 {n : ℕ} (hl : 16 ≤ n) (hu : n ≤ 32) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z :=
  Word.descriptions16_32.orbit hl hu he

end Erdos1045
