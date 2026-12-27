module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R13

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R14

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (34421229408458/100000000000000)
  | 2 => Box.exactRat (68842458816939/100000000000000)
  | 3 => Box.exactRat (114338227316865/100000000000000)
  | 4 => Box.exactRat (145791545378325/100000000000000)
  | 5 => Box.exactRat (163060940121292/100000000000000)
  | 6 => Box.exactRat (191500862087953/100000000000000)
  | 7 => Box.exactRat (219940784054640/100000000000000)
  | 8 => Box.exactRat (237210178797609/100000000000000)
  | 9 => Box.exactRat (268663496859076/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 9)
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | 6 => some 5
  | 7 => some 6
  | 8 => some 7
  | 9 => some 8
  | _ => none

def keys (i : Fin 40) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[0,2],false,false⟩
  | 2 => ⟨[2],true,false⟩
  | 3 => ⟨[1],true,false⟩
  | 4 => ⟨[2,3],true,false⟩
  | 5 => ⟨[2,3,8],false,false⟩
  | 6 => ⟨[8],true,false⟩
  | 7 => ⟨[4,5,6,7],true,false⟩
  | 8 => ⟨[3],true,false⟩
  | 9 => ⟨[3,8],false,false⟩
  | 10 => ⟨[3,8,9],false,false⟩
  | 11 => ⟨[8,9],true,false⟩
  | 12 => ⟨[9],true,false⟩
  | 13 => ⟨[1,9],false,false⟩
  | 14 => ⟨[1,4,9],false,false⟩
  | 15 => ⟨[4],true,false⟩
  | 16 => ⟨[1,4],false,false⟩
  | 17 => ⟨[1,4,5],false,false⟩
  | 18 => ⟨[4,5],true,false⟩
  | 19 => ⟨[4,5,6],true,false⟩
  | 20 => ⟨[5],true,false⟩
  | 21 => ⟨[5,6],true,false⟩
  | 22 => ⟨[5,6,7],true,false⟩
  | 23 => ⟨[6],true,false⟩
  | 24 => ⟨[6,7],true,false⟩
  | 25 => ⟨[0,6,7],false,false⟩
  | 26 => ⟨[7],true,false⟩
  | 27 => ⟨[0,7],false,false⟩
  | 28 => ⟨[0,2,7],false,false⟩
  | 29 => ⟨[0,2,3],false,false⟩
  | 30 => ⟨[1,8,9],false,false⟩
  | 31 => ⟨[1,4,5,9],false,false⟩
  | 32 => ⟨[1,4,5,6,9],false,false⟩
  | 33 => ⟨[1,4,5,6],false,false⟩
  | 34 => ⟨[0,5,6,7],false,false⟩
  | 35 => ⟨[0,2,5,6,7],false,false⟩
  | 36 => ⟨[0,2,6,7],false,false⟩
  | 37 => ⟨[2,3,8,9],false,false⟩
  | 38 => ⟨[1,4,5,6,7],false,false⟩
  | 39 => ⟨[0,4,5,6,7],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨3,0,100000000000000,100,.arc [0,2] [1] 1 [⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 2 []⟩,
  ⟨8,2,100000000000000,100,.arc [2,3] [] 4 []⟩,
  ⟨9,2,100000000000000,100,.arc [2,3,8] [2] 5 [⟨4,6,7,[(4,1),(6,1),(7,1)],3,[]⟩]⟩,
  ⟨8,3,100000000000000,100,.arc [3] [] 8 []⟩,
  ⟨9,3,100000000000000,100,.arc [3,8] [1] 9 [⟨8,6,7,[(8,1),(6,1),(7,1)],3,[]⟩]⟩,
  ⟨3,1,82452984837004,100,.arc [3,8,9] [1] 10 [⟨8,11,7,[(8,1),(11,1),(7,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 6 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 11 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 12 []⟩,
  ⟨9,4,100000000000000,100,.arc [9,11] [1] 13 [⟨12,3,0,[(12,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨9,5,100000000000000,100,.arc [9,11,14] [2,1] 14 [⟨13,15,4,[(13,1),(15,1),(4,1)],3,[]⟩,⟨12,3,0,[(12,1),(3,1),(0,1)],3,[]⟩,⟨12,15,0,[(12,1),(15,1),(0,1),(3,2),(4,2)],5,[]⟩]⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 3 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,4] [1] 16 [⟨3,15,4,[(3,1),(15,1),(4,1)],3,[]⟩]⟩,
  ⟨6,1,100000000000000,100,.arc [1,4,5] [1] 17 [⟨3,18,4,[(3,1),(18,1),(4,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 15 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 18 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 19 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5,6,7] [] 7 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 20 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 21 []⟩,
  ⟨5,0,100000000000000,100,.arc [5,6,7] [] 22 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 23 []⟩,
  ⟨6,0,100000000000000,100,.arc [6,7] [] 24 []⟩,
  ⟨6,2,84650443505608,100,.arc [6,7,10] [2] 25 [⟨24,0,11,[(24,1),(0,1),(11,1)],3,[]⟩]⟩,
  ⟨7,0,100000000000000,100,.arc [7] [] 26 []⟩,
  ⟨7,2,100000000000000,100,.arc [7,10] [1] 27 [⟨26,0,11,[(26,1),(0,1),(11,1)],3,[]⟩]⟩,
  ⟨7,3,76479946797548,100,.arc [7,10,12] [1,2] 28 [⟨26,1,11,[(26,1),(1,1),(11,1)],3,[]⟩,⟨26,2,3,[(26,1),(2,1),(3,1),(0,2),(11,2)],5,[]⟩,⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨8,0,182456002782167,100,.arc [0,2,3] [1] 29 [⟨0,4,3,[(0,1),(4,1),(3,1)],3,[]⟩]⟩,
  ⟨8,4,212035712476866,100,.arc [8,9,11] [2] 30 [⟨11,3,0,[(11,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨3,1,17547015162996,100,.cross 1 2 3 3 2⟩,
  ⟨9,6,100000000000000,100,.cross 6 8 9 24 6⟩,
  ⟨9,7,100000000000000,100,.cross 7 8 9 26 6⟩,
  ⟨7,1,100000000000000,100,.cross 7 8 10 26 11⟩,
  ⟨5,2,100000000000000,100,.cross 2 4 5 4 15⟩,
  ⟨5,3,100000000000000,100,.cross 3 4 5 8 15⟩,
  ⟨6,2,15349556494392,100,.cross 2 4 6 4 18⟩,
  ⟨6,3,100000000000000,100,.cross 3 4 6 8 18⟩,
  ⟨7,3,23520053202452,100,.cross 3 4 7 8 19⟩]

def extras : List (Bonus 40) := [
  ⟨43245885134744,.transfer 4 8 2⟩,
  ⟨21304489538932,.transfer 11 12 6⟩,
  ⟨10000000000,.transfer 31 20 14⟩,
  ⟨10000000000,.transfer 32 21 14⟩,
  ⟨10000000000,.transfer 33 23 17⟩,
  ⟨130338523423724,.transfer 19 21 15⟩,
  ⟨78760425499929,.transfer 19 23 18⟩,
  ⟨1589964582727,.transfer 7 22 15⟩,
  ⟨10000000000,.transfer 34 25 20⟩,
  ⟨10000000000,.transfer 35 28 21⟩,
  ⟨78132965233444,.transfer 24 26 23⟩,
  ⟨10000000000,.transfer 36 28 23⟩,
  ⟨10000000000,.transfer 37 10 2⟩,
  ⟨10000000000,.transfer 38 24 17⟩,
  ⟨10000000000,.transfer 39 25 18⟩]

def pivots : List (Pivot) := [
  ⟨85865268746019,5,0⟩]

def book : Plan 40 := ⟨[1,1,2,4,2],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 10708671753
  | 1,0 => 1570717834
  | 1,1 => 23829331339
  | 2,0 => -6817316088
  | 2,1 => -18574039612
  | 2,2 => 13663902098
  | 3,1 => 3391157985
  | 3,2 => -6894014102
  | 3,3 => 14350393865
  | 4,0 => 14889638465
  | 4,1 => 10468379974
  | 4,2 => -1084229654
  | 4,3 => -11554310971
  | 4,4 => 15462913341
  | 5,1 => -5781419464
  | 5,2 => 2597700654
  | 5,3 => 2687280398
  | 5,4 => -7356428735
  | 5,5 => 20386970854
  | 6,1 => -4553907536
  | 6,2 => -1642031915
  | 6,3 => 534555232
  | 6,4 => -643850084
  | 6,5 => -13214133057
  | 6,6 => 19540451869
  | 7,1 => -5293239107
  | 7,2 => -4396276620
  | 7,3 => -3377193376
  | 7,4 => -13501777530
  | 7,5 => -5572597508
  | 7,6 => -8505246675
  | 7,7 => 11890823213
  | 8,0 => -13503192346
  | 8,1 => 12058861030
  | 8,2 => 5133295580
  | 8,3 => 10831890343
  | 8,4 => 2950354792
  | 8,5 => -1284723328
  | 8,6 => -10065272362
  | 8,7 => -12586454420
  | 8,8 => 5408629595
  | 9,1 => 3772476349
  | 9,2 => -4825800641
  | 9,3 => -8921170162
  | 9,4 => 2160503787
  | 9,5 => 1214399965
  | 9,6 => 1791707832
  | 9,7 => 1753512677
  | 9,8 => -8196082159
  | 9,9 => 11457027945
  | _,_ => 0

def Z (i : Option (Fin 9)) (j : Fin 10) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

set_option Elab.async false

theorem passed : f.verified book = true := by decide +kernel


theorem paid : (f.budget book).chargeOK = true := by decide +kernel

theorem row0 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number none = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 0) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 1) = true := by
  decide +kernel

theorem row3 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 2) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 3) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 4) = true := by
  decide +kernel

theorem row6 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 5) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 6) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 7) = true := by
  decide +kernel

theorem row9 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 8) = true := by
  decide +kernel

theorem negative : (f.budget book).losing_lower (boxLevel 10 (22469/100000)) Z 10000000000 100000000000000 = true := by
  refine BForm.losing_lower_of_rows paid ?_
  intro i
  cases i with
  | none => exact row0.1
  | some i =>
    fin_cases i
    · exact row0.2.1
    · exact row0.2.2
    · exact row3.1
    · exact row3.2.1
    · exact row3.2.2
    · exact row6.1
    · exact row6.2.1
    · exact row6.2.2
    · exact row9


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,2,4,2])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R14
