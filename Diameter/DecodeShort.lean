module

public import Diameter.DecodeAlphabet

/-!
# Recovering tuples using short lists of algebraic candidates

For each suffix, extend surviving tuples by one coordinate and test the
linear observable on this longer tuple. At most as many tuples can survive
as there are roots for that observable. No assumptions are needed on the
spurious roots of any of the polynomials.
-/

@[expose] public section
noncomputable section
namespace Erdos1045.Decode

open Finset
variable {ι : Type} [Fintype ι]

/-- Rational univariate polynomials for simultaneous observations. -/
structure Reader (ι : Type) where
  pol : MvPolynomial ι ℚ → Polynomial ℚ
  nz : ∀ p, pol p ≠ 0

namespace Reader
open MvPolynomial
variable (R : Reader ι)

def alphabet : Alphabet ι := ⟨fun i => R.pol (X i), fun _ => R.nz _⟩

def form : List ι → MvPolynomial ι ℚ
  | [] => 0
  | i::is => C R.alphabet.B * form is + X i

theorem form_apply (is : List ι) (x : ι → ℝ) :
    aeval x (R.form is) = R.alphabet.pack (is.map x) := by
  induction is with
  | nil => simp [form, Alphabet.pack]
  | cons i is ih => simp [form, Alphabet.pack, ih]

def Readable (x : ι → ℝ) : Prop :=
  ∀ p, Polynomial.aeval (aeval x p) (R.pol p) = 0

def partials : List ι → Finset (List ℝ)
  | [] => {[]}
  | i::is =>
    (((rootsOf (R.pol (X i))) ×ˢ partials is).image (fun e => e.1::e.2)).filter
      (fun xs => R.alphabet.pack xs ∈ rootsOf (R.pol (R.form (i::is))))

theorem mem_partials {x : ι → ℝ} (h : R.Readable x) (is : List ι) :
    is.map x ∈ R.partials is := by
  induction is with
  | nil => simp [partials]
  | cons i is ih =>
    rw [partials, mem_filter]
    refine ⟨mem_image.mpr ⟨(x i, is.map x), mem_product.mpr ⟨?_,ih⟩,rfl⟩,?_⟩
    · exact mem_rootsOf.mpr ⟨R.nz _,by simpa using h (X i)⟩
    rw [← R.form_apply]
    exact mem_rootsOf.mpr ⟨R.nz _,h _⟩

theorem valid_of_mem {is : List ι} {xs : List ℝ} (hx : xs ∈ R.partials is) :
    R.alphabet.Valid is xs := by
  induction is generalizing xs with
  | nil =>
    rw [partials, mem_singleton] at hx
    subst xs
    exact True.intro
  | cons i is ih =>
    rw [partials, mem_filter] at hx
    obtain ⟨⟨x,xs⟩, ha, rfl⟩ := mem_image.mp hx.1
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    exact ⟨h₁,ih h₂⟩

theorem card_cons (i : ι) (is : List ι) :
    (R.partials (i::is)).card ≤ (R.pol (R.form (i::is))).natDegree := by
  refine le_trans ?_ (card_rootsOf _)
  apply card_le_card_of_injOn R.alphabet.pack
  · intro xs hx
    rw [mem_coe, partials, mem_filter] at hx
    exact hx.2
  intro xs hx ys hy he
  by_contra hn
  have hh := R.alphabet.pack_gap (R.valid_of_mem hx) (R.valid_of_mem hy) hn
  rw [he, sub_self, abs_zero] at hh
  exact (R.alphabet.δ_pos.asymm hh)

def Bounded (d : ℕ) : Prop := 0 < d ∧ ∀ p, (R.pol p).natDegree ≤ d

theorem card_partials {d : ℕ} (h : R.Bounded d) (is : List ι) :
    (R.partials is).card ≤ d := by
  cases is with
  | nil => simpa [partials] using Nat.succ_le_of_lt h.1
  | cons i is => exact (R.card_cons i is).trans (h.2 _)

theorem card_extensions {d : ℕ} (h : R.Bounded d) (i : ι) (is : List ι) :
    ((rootsOf (R.pol (X i))) ×ˢ R.partials is).card ≤ d^2 := by
  rw [card_product, sq]
  exact Nat.mul_le_mul ((card_rootsOf _).trans (h.2 _)) (R.card_partials h is)

end Reader
end Erdos1045.Decode
