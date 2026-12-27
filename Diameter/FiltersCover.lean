module

public import Diameter.FiltersSmall
public import Diameter.FiltersProofMedium
public import Diameter.FiltersReverseA
public import Diameter.FiltersReverseB
public import Diameter.FiltersReverseC
public import Diameter.FiltersReverseD
public import Diameter.FiltersReverseE
public import Diameter.FiltersReverseF
public import Diameter.FiltersReverseG
public import Diameter.FiltersReverseH
public import Diameter.FiltersReverseI
import Diameter.BuildAfterMatrixRoot94

@[expose] public section

namespace Erdos1045.Filters

/-- Full list of candidate orbit representatives for each half-length. -/
def reps : ℕ → List ℕ
  | 8 => reps8
  | 9 => reps9
  | 10 => reps10
  | 11 => reps11
  | 12 => reps12
  | 13 => reps13
  | 14 => reps14
  | 15 => reps15
  | 16 => reps16
  | 17 => reps17
  | 18 => reps18
  | 19 => reps19
  | 20 => reps20
  | 21 => reps21
  | 22 => reps22
  | 23 => reps23
  | 24 => reps24
  | 25 => reps25
  | 26 => reps26
  | 27 => reps27
  | 28 => reps28
  | 29 => reps29
  | 30 => reps30
  | 31 => reps31
  | 32 => reps32
  | 33 => reps33
  | 34 => reps34
  | 35 => reps35
  | 36 => reps36
  | 37 => reps37
  | 38 => reps38
  | 39 => reps39
  | 40 => reps40
  | 41 => reps41
  | 42 => reps42
  | 43 => reps43
  | 44 => reps44
  | 45 => reps45
  | 46 => reps46
  | 47 => reps47
  | 48 => reps48
  | 49 => reps49
  | 50 => reps50
  | 51 => reps51
  | 52 => reps52
  | 53 => reps53
  | 54 => reps54
  | 55 => reps55
  | 56 => reps56
  | 57 => reps57
  | 58 => reps58
  | 59 => reps59
  | 60 => reps60
  | 61 => reps61
  | 62 => reps62
  | 63 => reps63
  | _ => []

/-- The two analytic hypotheses concern the scaled model loss and the
available improvement moves. Neither involves the list of representatives. -/
theorem cover {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 63)
    (hi : 21 ≤ m → Improves m) (x : ℕ) (hx : x < 2 ^ m)
    (hL : 17 ≤ m → loss m x < (cutoff (2*m) : ℝ)) : Covered m (reps m) x := by
  by_cases h8 : m = 8
  · subst m
    exact cover8 x hx
  by_cases h9 : m = 9
  · subst m
    exact cover9 x hx
  by_cases h10 : m = 10
  · subst m
    exact cover10 x hx
  by_cases h11 : m = 11
  · subst m
    exact cover11 x hx
  by_cases h12 : m = 12
  · subst m
    exact cover12 x hx
  by_cases h13 : m = 13
  · subst m
    exact cover13 x hx
  by_cases h14 : m = 14
  · subst m
    exact cover14 x hx
  by_cases h15 : m = 15
  · subst m
    exact cover15 x hx
  by_cases h16 : m = 16
  · subst m
    exact cover16 x hx
  by_cases h17 : m = 17
  · subst m
    exact filtered17 x hx (hL (by decide))
  by_cases h18 : m = 18
  · subst m
    exact filtered18 x hx (hL (by decide))
  by_cases h19 : m = 19
  · subst m
    exact filtered19 x hx (hL (by decide))
  by_cases h20 : m = 20
  · subst m
    exact filtered20 x hx (hL (by decide))
  by_cases h21 : m = 21
  · subst m
    exact filtered21 (hi (by decide)) x hx (hL (by decide))
  by_cases h22 : m = 22
  · subst m
    exact filtered22 (hi (by decide)) x hx (hL (by decide))
  by_cases h23 : m = 23
  · subst m
    exact filtered23 (hi (by decide)) x hx (hL (by decide))
  by_cases h24 : m = 24
  · subst m
    exact filtered24 (hi (by decide)) x hx (hL (by decide))
  by_cases h25 : m = 25
  · subst m
    exact filtered25 (hi (by decide)) x hx (hL (by decide))
  by_cases h26 : m = 26
  · subst m
    exact filtered26 (hi (by decide)) x hx (hL (by decide))
  by_cases h27 : m = 27
  · subst m
    exact filtered27 (hi (by decide)) x hx (hL (by decide))
  by_cases h28 : m = 28
  · subst m
    exact filtered28 (hi (by decide)) x hx (hL (by decide))
  by_cases h29 : m = 29
  · subst m
    exact filtered29 (hi (by decide)) x hx (hL (by decide))
  by_cases h30 : m = 30
  · subst m
    exact filtered30 (hi (by decide)) x hx (hL (by decide))
  by_cases h31 : m = 31
  · subst m
    exact filtered31 (hi (by decide)) x hx (hL (by decide))
  by_cases h32 : m = 32
  · subst m
    exact filtered32 (hi (by decide)) x hx (hL (by decide))
  by_cases h33 : m = 33
  · subst m
    exact filtered33 (hi (by decide)) x hx (hL (by decide))
  by_cases h34 : m = 34
  · subst m
    exact filtered34 (hi (by decide)) x hx (hL (by decide))
  by_cases h35 : m = 35
  · subst m
    exact filtered35 (hi (by decide)) x hx (hL (by decide))
  by_cases h36 : m = 36
  · subst m
    exact filtered36 (hi (by decide)) x hx (hL (by decide))
  by_cases h37 : m = 37
  · subst m
    exact filtered37 (hi (by decide)) x hx (hL (by decide))
  by_cases h38 : m = 38
  · subst m
    exact filtered38 (hi (by decide)) x hx (hL (by decide))
  by_cases h39 : m = 39
  · subst m
    exact filtered39 (hi (by decide)) x hx (hL (by decide))
  by_cases h40 : m = 40
  · subst m
    exact filtered40 (hi (by decide)) x hx (hL (by decide))
  by_cases h41 : m = 41
  · subst m
    exact filtered41 (hi (by decide)) x hx (hL (by decide))
  by_cases h42 : m = 42
  · subst m
    exact filtered42 (hi (by decide)) x hx (hL (by decide))
  by_cases h43 : m = 43
  · subst m
    exact filtered43 (hi (by decide)) x hx (hL (by decide))
  by_cases h44 : m = 44
  · subst m
    exact filtered44 (hi (by decide)) x hx (hL (by decide))
  by_cases h45 : m = 45
  · subst m
    exact filtered45 (hi (by decide)) x hx (hL (by decide))
  by_cases h46 : m = 46
  · subst m
    exact filtered46 (hi (by decide)) x hx (hL (by decide))
  by_cases h47 : m = 47
  · subst m
    exact filtered47 (hi (by decide)) x hx (hL (by decide))
  by_cases h48 : m = 48
  · subst m
    exact filtered48 (hi (by decide)) x hx (hL (by decide))
  by_cases h49 : m = 49
  · subst m
    exact filtered49 (hi (by decide)) x hx (hL (by decide))
  by_cases h50 : m = 50
  · subst m
    exact filtered50 (hi (by decide)) x hx (hL (by decide))
  by_cases h51 : m = 51
  · subst m
    exact filtered51 (hi (by decide)) x hx (hL (by decide))
  by_cases h52 : m = 52
  · subst m
    exact filtered52 (hi (by decide)) x hx (hL (by decide))
  by_cases h53 : m = 53
  · subst m
    exact filtered53 (hi (by decide)) x hx (hL (by decide))
  by_cases h54 : m = 54
  · subst m
    exact filtered54 (hi (by decide)) x hx (hL (by decide))
  by_cases h55 : m = 55
  · subst m
    exact filtered55 (hi (by decide)) x hx (hL (by decide))
  by_cases h56 : m = 56
  · subst m
    exact filtered56 (hi (by decide)) x hx (hL (by decide))
  by_cases h57 : m = 57
  · subst m
    exact filtered57 (hi (by decide)) x hx (hL (by decide))
  by_cases h58 : m = 58
  · subst m
    exact filtered58 (hi (by decide)) x hx (hL (by decide))
  by_cases h59 : m = 59
  · subst m
    exact filtered59 (hi (by decide)) x hx (hL (by decide))
  by_cases h60 : m = 60
  · subst m
    exact filtered60 (hi (by decide)) x hx (hL (by decide))
  by_cases h61 : m = 61
  · subst m
    exact filtered61 (hi (by decide)) x hx (hL (by decide))
  by_cases h62 : m = 62
  · subst m
    exact filtered62 (hi (by decide)) x hx (hL (by decide))
  by_cases h63 : m = 63
  · subst m
    exact filtered63 (hi (by decide)) x hx (hL (by decide))
  omega

/-- Every optimizer word satisfying the two analytic inputs reaches
one of the stored representatives by rotations and reflections. -/
theorem cover_word {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 63)
    (hi : 21 ≤ m → Improves m)
    {s : Fin (2 * m) → Bool} (hs : Word.Anti s)
    (hL : 17 ≤ m → ((2 * m : ℕ) : ℝ)^2 *
      (Box.score (Word.canonical m) - Box.score s) < (cutoff (2*m) : ℝ)) :
    ∃ x < 2 ^ m, word m x = s ∧ Covered m (reps m) x := by
  obtain ⟨x, hx, rfl⟩ := word_surjective hs
  exact ⟨x, hx, rfl, cover hl hu hi x hx hL⟩

end Erdos1045.Filters
