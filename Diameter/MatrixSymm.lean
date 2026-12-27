module

public import Diameter.MatrixSector
import Diameter.BuildAfterMatrixFixedSector

@[expose] public section

namespace Erdos1045.SecantMatrix

def Sym {ι : Type*} (A : Mat ι) : Prop := ∀ i j, A i j = A j i

namespace Sym

variable {ι κ : Type*} {A B : Mat ι} {n m : ℕ}

theorem symmetrize_eq (h : Sym A) : symmetrize A = A := by
  funext i j
  rw [symmetrize, h j i]
  ring

theorem add (ha : Sym A) (hb : Sym B) : Sym (A+B) :=
  fun i j => congrArg₂ (· + ·) (ha i j) (hb i j)

theorem sub (ha : Sym A) (hb : Sym B) : Sym (A-B) :=
  fun i j => congrArg₂ (· - ·) (ha i j) (hb i j)

theorem smul (c : ℝ) (ha : Sym A) : Sym (c • A) :=
  fun i j => congrArg (c * ·) (ha i j)

theorem sum {s : Finset κ} {F : κ → Mat ι} (h : ∀ k ∈ s, Sym (F k)) :
    Sym (∑ k ∈ s, F k) := by
  intro i j
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk => h k hk i j

theorem sq (v : ι → ℝ) : Sym (square v) := fun i j => mul_comm (v i) (v j)

theorem block_sym (u v : ι → ℝ) (r q t : ℝ) : Sym (block u v r q t) := by
  have h : Sym (outer u v + outer v u) := by
    intro i j
    simp only [Pi.add_apply, outer]
    ring
  exact ((smul r (sq u)).add (smul q h)).add (smul t (sq v))

theorem border_sym (h : Sym A) (c : ℝ) (v : ι → ℝ) : Sym (border c v A) := by
  rintro (_ | i) (_ | j) <;> first | rfl | exact h i j

theorem energy (W : Fin m → Fin m → ℝ) (X : Fin m → ι → ℝ) : Sym (energyMatrix W X) :=
  sum fun _ _ => sum fun _ _ => smul _ (sq _)

theorem gauge (u v : ι → ℝ) (T : Fin m → ι → ℝ) : Sym (gaugeMatrix u v T) :=
  ((sq u).add (sq v)).add (smul _ (sq _))

theorem correction [NeZero m] (N : ℝ) (D : SectorData m) (U : Rows m ι) :
    Sym (correctionMatrix N D U) := by
  unfold correctionMatrix
  apply add
  · exact (smul _ (sum fun _ _ => (smul _ (sq _)).sub (sq _))).add
      ((smul _ (energy _ _)).sub (energy _ _))
  · exact smul _ (sum fun _ _ =>
      (((smul _ (sq _)).add (smul _ (sq _))).add (smul _ (sq _))).sub (sq _))

variable [Fintype ι] (z : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ)

theorem hom : Sym (homMatrix z L K e lam) := by
  unfold homMatrix
  apply sub
  · exact sum fun _ _ => sum fun _ _ => block_sym _ _ _ _ _
  · exact sum fun _ _ => block_sym _ _ _ _ _

theorem polynomial (t : ℝ) : Sym (polyMatrix z L K e lam t) :=
  (hom z L K e lam).border_sym _ _

variable [NeZero m] (D : SectorData m) (U : Rows m (Coord n))

theorem stationary_eq :
    stationaryMatrix z L K e lam D U = homMatrix z L K e lam + correctionMatrix n D U -
      gaugeMatrix (translation n false) (translation n true) U.T :=
  (((hom z L K e lam).add (correction _ _ _)).sub (gauge _ _ _)).symmetrize_eq

theorem exclusion_eq (t : ℝ) (p : Fin m → ℝ) :
    exclusionMatrix z L K e lam t D U p =
      polyMatrix z L K e lam t + correctionMatrix n D (U.shift p) -
      gaugeMatrix (affine 0 (translation n false)) (affine 0 (translation n true)) (U.shift p).T :=
  (((polynomial z L K e lam t).add (correction _ _ _)).sub (gauge _ _ _)).symmetrize_eq

end Sym

end Erdos1045.SecantMatrix
