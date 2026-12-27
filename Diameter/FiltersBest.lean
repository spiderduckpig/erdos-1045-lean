module

public import Diameter.FiltersGap
public import Diameter.IntervalScoresSmall
import Diameter.BuildAfterMatrixRoot98Part1

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def prices8 : List Price := [
  ⟨false, 3543⟩, ⟨false, 6547⟩, ⟨false, 4277⟩, ⟨false, 0⟩, ⟨true, 4277⟩,
  ⟨true, 6547⟩, ⟨true, 3543⟩]

theorem accurate8 : Accurate 8 1000 prices8 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck8 (by decide +kernel)

def prices9 : List Price := [
  ⟨false, 2538⟩, ⟨false, 6614⟩, ⟨false, 5455⟩, ⟨false, 2043⟩, ⟨true, 2043⟩,
  ⟨true, 5455⟩, ⟨true, 6614⟩, ⟨true, 2538⟩]

theorem accurate9 : Accurate 9 1000 prices9 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck9 (by decide +kernel)

def prices10 : List Price := [
  ⟨false, 1525⟩, ⟨false, 6455⟩, ⟨false, 6209⟩, ⟨false, 3613⟩, ⟨false, 0⟩,
  ⟨true, 3613⟩, ⟨true, 6209⟩, ⟨true, 6455⟩, ⟨true, 1525⟩]

theorem accurate10 : Accurate 10 1000 prices10 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck10 (by decide +kernel)

def prices11 : List Price := [
  ⟨false, 526⟩, ⟨false, 6149⟩, ⟨false, 6656⟩, ⟨false, 4784⟩, ⟨false, 1719⟩,
  ⟨true, 1719⟩, ⟨true, 4784⟩, ⟨true, 6656⟩, ⟨true, 6149⟩, ⟨true, 526⟩]

theorem accurate11 : Accurate 11 1000 prices11 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck11 (by decide +kernel)

def prices12 : List Price := [
  ⟨true, 450⟩, ⟨false, 5749⟩, ⟨false, 6883⟩, ⟨false, 5640⟩, ⟨false, 3113⟩,
  ⟨false, 0⟩, ⟨true, 3113⟩, ⟨true, 5640⟩, ⟨true, 6883⟩, ⟨true, 5749⟩,
  ⟨false, 450⟩]

theorem accurate12 : Accurate 12 1000 prices12 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck12 (by decide +kernel)

def prices13 : List Price := [
  ⟨true, 1398⟩, ⟨false, 5286⟩, ⟨false, 6948⟩, ⟨false, 6248⟩, ⟨false, 4221⟩,
  ⟨false, 1483⟩, ⟨true, 1483⟩, ⟨true, 4221⟩, ⟨true, 6248⟩, ⟨true, 6948⟩,
  ⟨true, 5286⟩, ⟨false, 1398⟩]

theorem accurate13 : Accurate 13 1000 prices13 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck13 (by decide +kernel)

def prices14 : List Price := [
  ⟨true, 2315⟩, ⟨false, 4783⟩, ⟨false, 6894⟩, ⟨false, 6665⟩, ⟨false, 5090⟩,
  ⟨false, 2730⟩, ⟨false, 0⟩, ⟨true, 2730⟩, ⟨true, 5090⟩, ⟨true, 6665⟩,
  ⟨true, 6894⟩, ⟨true, 4783⟩, ⟨false, 2315⟩]

theorem accurate14 : Accurate 14 1000 prices14 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck14 (by decide +kernel)

def prices15 : List Price := [
  ⟨true, 3201⟩, ⟨false, 4255⟩, ⟨false, 6753⟩, ⟨false, 6932⟩, ⟨false, 5761⟩,
  ⟨false, 3762⟩, ⟨false, 1304⟩, ⟨true, 1304⟩, ⟨true, 3762⟩, ⟨true, 5761⟩,
  ⟨true, 6932⟩, ⟨true, 6753⟩, ⟨true, 4255⟩, ⟨false, 3201⟩]

theorem accurate15 : Accurate 15 1000 prices15 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck15 (by decide +kernel)

def prices16 : List Price := [
  ⟨true, 4057⟩, ⟨false, 3713⟩, ⟨false, 6547⟩, ⟨false, 7082⟩, ⟨false, 6271⟩,
  ⟨false, 4608⟩, ⟨false, 2428⟩, ⟨false, 0⟩, ⟨true, 2428⟩, ⟨true, 4608⟩,
  ⟨true, 6271⟩, ⟨true, 7082⟩, ⟨true, 6547⟩, ⟨true, 3713⟩, ⟨false, 4057⟩]

theorem accurate16 : Accurate 16 1000 prices16 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck16 (by decide +kernel)

theorem separated8 : Separated 8 :=
  separated_of_check (by decide) (by decide) accurate8 (by decide +kernel)

theorem separated9 : Separated 9 :=
  separated_of_check (by decide) (by decide) accurate9 (by decide +kernel)

theorem separated10 : Separated 10 :=
  separated_of_check (by decide) (by decide) accurate10 (by decide +kernel)

theorem separated11 : Separated 11 :=
  separated_of_check (by decide) (by decide) accurate11 (by decide +kernel)

theorem separated12 : Separated 12 :=
  separated_of_check (by decide) (by decide) accurate12 (by decide +kernel)

theorem separated13 : Separated 13 :=
  separated_of_check (by decide) (by decide) accurate13 (by decide +kernel)

theorem separated14 : Separated 14 :=
  separated_of_check (by decide) (by decide) accurate14 (by decide +kernel)

theorem separated15 : Separated 15 :=
  separated_of_check (by decide) (by decide) accurate15 (by decide +kernel)

theorem separated16 : Separated 16 :=
  separated_of_check (by decide) (by decide) accurate16 (by decide +kernel)

theorem separated17 : Separated 17 :=
  separated_of_check (by decide) (by decide) accurate17 (by decide +kernel)

theorem separated18 : Separated 18 :=
  separated_of_check (by decide) (by decide) accurate18 (by decide +kernel)

theorem separated19 : Separated 19 :=
  separated_of_check (by decide) (by decide) accurate19 (by decide +kernel)

theorem separated20 : Separated 20 :=
  separated_of_check (by decide) (by decide) accurate20 (by decide +kernel)

theorem separated21 : Separated 21 :=
  separated_of_check (by decide) (by decide) accurate21 (by decide +kernel)

theorem separated22 : Separated 22 :=
  separated_of_check (by decide) (by decide) accurate22 (by decide +kernel)

theorem separated23 : Separated 23 :=
  separated_of_check (by decide) (by decide) accurate23 (by decide +kernel)

theorem separated24 : Separated 24 :=
  separated_of_check (by decide) (by decide) accurate24 (by decide +kernel)

theorem separated25 : Separated 25 :=
  separated_of_check (by decide) (by decide) accurate25 (by decide +kernel)

theorem separated26 : Separated 26 :=
  separated_of_check (by decide) (by decide) accurate26 (by decide +kernel)

theorem separated27 : Separated 27 :=
  separated_of_check (by decide) (by decide) accurate27 (by decide +kernel)

theorem separated28 : Separated 28 :=
  separated_of_check (by decide) (by decide) accurate28 (by decide +kernel)

theorem separated29 : Separated 29 :=
  separated_of_check (by decide) (by decide) accurate29 (by decide +kernel)

theorem separated30 : Separated 30 :=
  separated_of_check (by decide) (by decide) accurate30 (by decide +kernel)

theorem separated31 : Separated 31 :=
  separated_of_check (by decide) (by decide) accurate31 (by decide +kernel)

theorem separated32 : Separated 32 :=
  separated_of_check (by decide) (by decide) accurate32 (by decide +kernel)

theorem separated33 : Separated 33 :=
  separated_of_check (by decide) (by decide) accurate33 (by decide +kernel)

theorem separated34 : Separated 34 :=
  separated_of_check (by decide) (by decide) accurate34 (by decide +kernel)

theorem separated35 : Separated 35 :=
  separated_of_check (by decide) (by decide) accurate35 (by decide +kernel)

theorem separated36 : Separated 36 :=
  separated_of_check (by decide) (by decide) accurate36 (by decide +kernel)

theorem separated37 : Separated 37 :=
  separated_of_check (by decide) (by decide) accurate37 (by decide +kernel)

theorem separated38 : Separated 38 :=
  separated_of_check (by decide) (by decide) accurate38 (by decide +kernel)

theorem separated39 : Separated 39 :=
  separated_of_check (by decide) (by decide) accurate39 (by decide +kernel)

theorem separated40 : Separated 40 :=
  separated_of_check (by decide) (by decide) accurate40 (by decide +kernel)

theorem separated41 : Separated 41 :=
  separated_of_check (by decide) (by decide) accurate41 (by decide +kernel)

theorem separated42 : Separated 42 :=
  separated_of_check (by decide) (by decide) accurate42 (by decide +kernel)

theorem separated43 : Separated 43 :=
  separated_of_check (by decide) (by decide) accurate43 (by decide +kernel)

theorem separated44 : Separated 44 :=
  separated_of_check (by decide) (by decide) accurate44 (by decide +kernel)

theorem separated45 : Separated 45 :=
  separated_of_check (by decide) (by decide) accurate45 (by decide +kernel)

theorem separated46 : Separated 46 :=
  separated_of_check (by decide) (by decide) accurate46 (by decide +kernel)

theorem separated47 : Separated 47 :=
  separated_of_check (by decide) (by decide) accurate47 (by decide +kernel)

theorem separated48 : Separated 48 :=
  separated_of_check (by decide) (by decide) accurate48 (by decide +kernel)

theorem separated49 : Separated 49 :=
  separated_of_check (by decide) (by decide) accurate49 (by decide +kernel)

theorem separated50 : Separated 50 :=
  separated_of_check (by decide) (by decide) accurate50 (by decide +kernel)

theorem separated51 : Separated 51 :=
  separated_of_check (by decide) (by decide) accurate51 (by decide +kernel)

theorem separated52 : Separated 52 :=
  separated_of_check (by decide) (by decide) accurate52 (by decide +kernel)

theorem separated53 : Separated 53 :=
  separated_of_check (by decide) (by decide) accurate53 (by decide +kernel)

theorem separated54 : Separated 54 :=
  separated_of_check (by decide) (by decide) accurate54 (by decide +kernel)

theorem separated55 : Separated 55 :=
  separated_of_check (by decide) (by decide) accurate55 (by decide +kernel)

theorem separated56 : Separated 56 :=
  separated_of_check (by decide) (by decide) accurate56 (by decide +kernel)

theorem separated57 : Separated 57 :=
  separated_of_check (by decide) (by decide) accurate57 (by decide +kernel)

theorem separated58 : Separated 58 :=
  separated_of_check (by decide) (by decide) accurate58 (by decide +kernel)

theorem separated59 : Separated 59 :=
  separated_of_check (by decide) (by decide) accurate59 (by decide +kernel)

theorem separated60 : Separated 60 :=
  separated_of_check (by decide) (by decide) accurate60 (by decide +kernel)

theorem separated61 : Separated 61 :=
  separated_of_check (by decide) (by decide) accurate61 (by decide +kernel)

theorem separated62 : Separated 62 :=
  separated_of_check (by decide) (by decide) accurate62 (by decide +kernel)

theorem separated63 : Separated 63 :=
  separated_of_check (by decide) (by decide) accurate63 (by decide +kernel)

theorem separated {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 63) : Separated m := by
  by_cases h8 : m = 8
  · subst m
    exact separated8
  by_cases h9 : m = 9
  · subst m
    exact separated9
  by_cases h10 : m = 10
  · subst m
    exact separated10
  by_cases h11 : m = 11
  · subst m
    exact separated11
  by_cases h12 : m = 12
  · subst m
    exact separated12
  by_cases h13 : m = 13
  · subst m
    exact separated13
  by_cases h14 : m = 14
  · subst m
    exact separated14
  by_cases h15 : m = 15
  · subst m
    exact separated15
  by_cases h16 : m = 16
  · subst m
    exact separated16
  by_cases h17 : m = 17
  · subst m
    exact separated17
  by_cases h18 : m = 18
  · subst m
    exact separated18
  by_cases h19 : m = 19
  · subst m
    exact separated19
  by_cases h20 : m = 20
  · subst m
    exact separated20
  by_cases h21 : m = 21
  · subst m
    exact separated21
  by_cases h22 : m = 22
  · subst m
    exact separated22
  by_cases h23 : m = 23
  · subst m
    exact separated23
  by_cases h24 : m = 24
  · subst m
    exact separated24
  by_cases h25 : m = 25
  · subst m
    exact separated25
  by_cases h26 : m = 26
  · subst m
    exact separated26
  by_cases h27 : m = 27
  · subst m
    exact separated27
  by_cases h28 : m = 28
  · subst m
    exact separated28
  by_cases h29 : m = 29
  · subst m
    exact separated29
  by_cases h30 : m = 30
  · subst m
    exact separated30
  by_cases h31 : m = 31
  · subst m
    exact separated31
  by_cases h32 : m = 32
  · subst m
    exact separated32
  by_cases h33 : m = 33
  · subst m
    exact separated33
  by_cases h34 : m = 34
  · subst m
    exact separated34
  by_cases h35 : m = 35
  · subst m
    exact separated35
  by_cases h36 : m = 36
  · subst m
    exact separated36
  by_cases h37 : m = 37
  · subst m
    exact separated37
  by_cases h38 : m = 38
  · subst m
    exact separated38
  by_cases h39 : m = 39
  · subst m
    exact separated39
  by_cases h40 : m = 40
  · subst m
    exact separated40
  by_cases h41 : m = 41
  · subst m
    exact separated41
  by_cases h42 : m = 42
  · subst m
    exact separated42
  by_cases h43 : m = 43
  · subst m
    exact separated43
  by_cases h44 : m = 44
  · subst m
    exact separated44
  by_cases h45 : m = 45
  · subst m
    exact separated45
  by_cases h46 : m = 46
  · subst m
    exact separated46
  by_cases h47 : m = 47
  · subst m
    exact separated47
  by_cases h48 : m = 48
  · subst m
    exact separated48
  by_cases h49 : m = 49
  · subst m
    exact separated49
  by_cases h50 : m = 50
  · subst m
    exact separated50
  by_cases h51 : m = 51
  · subst m
    exact separated51
  by_cases h52 : m = 52
  · subst m
    exact separated52
  by_cases h53 : m = 53
  · subst m
    exact separated53
  by_cases h54 : m = 54
  · subst m
    exact separated54
  by_cases h55 : m = 55
  · subst m
    exact separated55
  by_cases h56 : m = 56
  · subst m
    exact separated56
  by_cases h57 : m = 57
  · subst m
    exact separated57
  by_cases h58 : m = 58
  · subst m
    exact separated58
  by_cases h59 : m = 59
  · subst m
    exact separated59
  by_cases h60 : m = 60
  · subst m
    exact separated60
  by_cases h61 : m = 61
  · subst m
    exact separated61
  by_cases h62 : m = 62
  · subst m
    exact separated62
  by_cases h63 : m = 63
  · subst m
    exact separated63
  omega

/-- At these orders every nonoptimal orbit loses at least 8/n².
The optimizer orbit is recovered as a certificate of rotations and reflections. -/
theorem gap {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 63)
    {s : Fin (2*m) → Bool} (hs : Word.Anti s) :
    (Box.score s = Box.score (Word.canonical m) ∧
       ∃ x < 2^m, word m x = s ∧ Orbit m x (balancedCode m)) ∨
    8 ≤ ((2*m : ℕ) : ℝ)^2 * (Box.score (Word.canonical m) - Box.score s) := by
  obtain ⟨x,hx,rfl⟩ := word_surjective hs
  rcases lt_or_ge (loss m x) 8 with h | h
  · have hz := (separated hl hu).zero hx h
    rw [loss, mul_eq_zero] at hz
    have hn : ((2*m : ℕ) : ℝ)^2 ≠ 0 := by positivity
    exact Or.inl ⟨(sub_eq_zero.mp (hz.resolve_left hn)).symm,
      x, hx, rfl, separated hl hu x hx h⟩
  · exact Or.inr h

theorem best {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 63)
    {s : Fin (2*m) → Bool} (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) := by
  rcases gap hl hu hs with h | h
  · exact h.1.le
  · have hn : 0 < ((2*m : ℕ) : ℝ)^2 := by positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [h]) hn)

end Erdos1045.Filters
