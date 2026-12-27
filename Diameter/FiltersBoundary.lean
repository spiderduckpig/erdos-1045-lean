module

public import Diameter.FiltersPacked
public import Diameter.FiltersEnergy
import Diameter.BuildGroup0041

@[expose] public section

namespace Erdos1045.Filters

/-- Search for an actual image in the supplied list. No canonicalization
algorithm or assumption about orbit sizes is involved. -/
def rotateCheck (m : ℕ) (rs : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => rs.contains x || rotateCheck m rs k (turn m x)

theorem rotateCheck_sound {m : ℕ} {rs : List ℕ} {k x : ℕ}
    (h : rotateCheck m rs k x = true) : Covered m rs x := by
  induction k generalizing x with
  | zero => simp [rotateCheck] at h
  | succ k ih =>
    rw [rotateCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.contains_iff_mem.mp h, .refl⟩
    · exact (ih h).of_orbit (.turn .refl)

def orbitCheck (m : ℕ) (rs : List ℕ) (x : ℕ) : Bool :=
  rotateCheck m rs (2*m) x || rotateCheck m rs (2*m) (mirror m x)

theorem orbitCheck_sound {m : ℕ} {rs : List ℕ} {x : ℕ}
    (h : orbitCheck m rs x = true) : Covered m rs x := by
  rw [orbitCheck, Bool.or_eq_true] at h
  rcases h with h | h
  · exact rotateCheck_sound h
  · exact (rotateCheck_sound h).of_orbit (.mirror .refl)

namespace Packed

/-- Inspect one base-2^32 digit per neighbor. A cheap neighbor must be
accounted for by an explicit orbit witness. -/
def scan (m : ℕ) (rs : List ℕ) (limit : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    (decide (limit < z % base) || orbitCheck m rs x) &&
    scan m rs limit xs (z / base)

theorem scan_sound {m limit : ℕ} {rs xs : List ℕ} {items : List Fee}
    (hb : sumFees items < base)
    (h : scan m rs limit xs (encode (cost items) xs) = true)
    (x : ℕ) (hx : x ∈ xs) (hl : cost items x ≤ limit) : Covered m rs x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hmod, hdiv⟩ := extract hb y ys
    rw [scan, Bool.and_eq_true, Bool.or_eq_true, hmod, hdiv] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases h.1 with hg | hg
      · exact False.elim ((not_lt.mpr hl) (of_decide_eq_true hg))
      · exact orbitCheck_sound hg
    · exact ih h.2 hx

def neighbors (m r : ℕ) := (masks m).map (fun t => r ^^^ t)

def closeCheck (m : ℕ) (rs : List ℕ) (limit : ℕ) (fs : List Fee) (r : ℕ) : Bool :=
  let xs := neighbors m r
  scan m rs limit xs (charges xs fs)

theorem closeCheck_sound {m r x limit : ℕ} {rs : List ℕ} {fs : List Fee}
    (hb : sumFees fs < base) (h : closeCheck m rs limit fs r = true)
    (hf : Flip m r x) (hl : cost fs x ≤ limit) : Covered m rs x := by
  obtain ⟨t, ht, rfl⟩ := hf.mask
  unfold closeCheck at h
  dsimp only at h
  rw [charges_eq] at h
  exact scan_sound hb h _ (List.mem_map.mpr ⟨t, ht, rfl⟩) hl

end Packed

/-- An integer certificate for closure under both kinds of reverse moves. -/
def reverseCheck (m : ℕ) (rs : List ℕ) (p : List Price) (limit : ℕ) : Bool :=
  orbitCheck m rs (balancedCode m) &&
  decide (Packed.sumFees (fees m p) < Packed.base) &&
  rs.all (Packed.closeCheck m rs limit (fees m p))

def Improves (m : ℕ) [NeZero m] : Prop :=
  ∀ s : Fin (2 * m) → Bool, Word.Anti s →
    ((2 * m : ℕ) : ℝ)^2 * (Box.score (Word.canonical m) - Box.score s) <
      (cutoff (2 * m) : ℝ) → Improving s

theorem reverseCheck_sound {m scale limit : ℕ} [NeZero m] {rs : List ℕ} {p : List Price}
    (ha : Accurate m scale p)
    (hl : cost (fees m p) (balancedCode m) + scale * cutoff (2*m) + m^2 ≤ limit)
    (hc : reverseCheck m rs p limit = true)
    (himp : Improves m) (x : ℕ) (hx : x < 2 ^ m)
    (hL : loss m x < (cutoff (2*m) : ℝ)) : Covered m rs x := by
  rw [reverseCheck, Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hbal, hb⟩, hscan⟩ := hc
  refine cover_of_improvement ?_ ?_ ?_ x hx hL
  · intro a b r ha' hab hbr
    obtain ⟨s, hrs, has⟩ := hbr.transport hab
    exact ⟨s, hrs, has, has.invariant (NeZero.pos m) ha' (loss_invariant m)⟩
  · intro y hy h
    exact improve_or_covered (orbitCheck_sound hbal) hy (himp _ (anti_word m y) h)
  · intro r hr s hrs hs
    exact Packed.closeCheck_sound (of_decide_eq_true hb) (List.all_eq_true.mp hscan r hr)
      hrs ((cost_bound ha hs).trans hl)

end Erdos1045.Filters
