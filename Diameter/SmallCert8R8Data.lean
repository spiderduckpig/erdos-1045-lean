module

public import Diameter.SmallFastFrame

public import Diameter.SmallBound
public import Diameter.SmallNear8

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert8R8

open Sine

open Stationary.Order8

def ref (i : ℕ) : Box :=
  if hi : i < 8 then
    ⟨seed.t i,QI.around (nearQ i) (1/10^16),true,
      fun _ => QI.holds_around.mpr (by
        push_cast
        exact refined i hi)⟩
  else Box.pi

theorem ref_eq (i : ℕ) (hi : i ≤ 8) : (ref i).x = seed.t i := by
  rcases hi.eq_or_lt with he|he
  · subst i
    simp [ref,seed.t_end]
  · simp [ref,he]

def coord : ℕ → Option (Fin 7)
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | 6 => some 5
  | 7 => some 6
  | _ => none

def keys (i : Fin 25) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[0,2],false,false⟩
  | 2 => ⟨[2],true,false⟩
  | 3 => ⟨[1],true,false⟩
  | 4 => ⟨[2,3],true,false⟩
  | 5 => ⟨[3],true,false⟩
  | 6 => ⟨[3,6],false,false⟩
  | 7 => ⟨[6],true,false⟩
  | 8 => ⟨[4,5],true,false⟩
  | 9 => ⟨[3,6,7],false,false⟩
  | 10 => ⟨[6,7],true,false⟩
  | 11 => ⟨[7],true,false⟩
  | 12 => ⟨[1,7],false,false⟩
  | 13 => ⟨[1,4],false,false⟩
  | 14 => ⟨[4],true,false⟩
  | 15 => ⟨[5],true,false⟩
  | 16 => ⟨[0,5],false,false⟩
  | 17 => ⟨[1,6,7],false,false⟩
  | 18 => ⟨[1,4,5],false,false⟩
  | 19 => ⟨[0,4,5],false,false⟩
  | 20 => ⟨[2,3,6],false,false⟩
  | 21 => ⟨[1,4,7],false,false⟩
  | 22 => ⟨[0,2,5],false,false⟩
  | 23 => ⟨[0,2,3],false,false⟩
  | 24 => ⟨[2,3,6,7],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 7 25 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 25) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨3,0,92979777683170,100,.arc [0,2] [1] 1 [⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 2 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,3] [] 4 []⟩,
  ⟨6,3,100000000000000,100,.arc [3] [] 5 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,6] [1] 6 [⟨5,7,8,[(5,1),(7,1),(8,1)],3,[]⟩]⟩,
  ⟨3,1,1183421085306,100,.arc [3,6,7] [1] 9 [⟨5,10,8,[(5,1),(10,1),(8,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 7 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7] [] 10 []⟩,
  ⟨7,1,100000000000000,100,.arc [7] [] 11 []⟩,
  ⟨7,4,100000000000000,100,.arc [7,9] [1] 12 [⟨11,3,0,[(11,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 3 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,4] [1] 13 [⟨3,14,4,[(3,1),(14,1),(4,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 14 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5] [] 8 []⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 15 []⟩,
  ⟨5,2,100000000000000,100,.arc [5,8] [1] 16 [⟨15,0,10,[(15,1),(0,1),(10,1)],3,[]⟩]⟩,
  ⟨6,4,864294577,100,.arc [6,7,9] [2] 17 [⟨10,3,0,[(10,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨1,0,711407455,100,.arc [1,4,5] [1] 18 [⟨3,8,4,[(3,1),(8,1),(4,1)],3,[]⟩]⟩,
  ⟨4,2,57414282549136,100,.arc [4,5,8] [2] 19 [⟨8,0,10,[(8,1),(0,1),(10,1)],3,[]⟩]⟩,
  ⟨3,0,7020222316830,100,.cross 3 4 6 5 8⟩,
  ⟨7,2,100000000000000,100,.cross 7 8 9 11 0⟩,
  ⟨3,1,98816578914694,100,.cross 1 2 3 3 2⟩,
  ⟨7,5,100000000000000,100,.cross 5 6 7 15 7⟩,
  ⟨5,3,100000000000000,100,.cross 3 4 5 5 14⟩]

def extras : List (Bonus 25) := [
  ⟨96571587789090,.transfer 4 5 2⟩,
  ⟨1000000000,.transfer 20 6 2⟩,
  ⟨1000000000,.transfer 21 13 11⟩,
  ⟨1000000000,.transfer 22 16 2⟩,
  ⟨1000000000,.transfer 23 5 1⟩,
  ⟨1000000000,.transfer 24 9 2⟩]

def pivots : List (Pivot) := [
  ⟨30983505771629,3,6⟩]

def book : Plan 25 := ⟨[1,1,2,2,2],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 18400401455
  | 1,0 => -12206166865
  | 1,1 => 14955111471
  | 2,0 => 2792390263
  | 2,1 => -3998959086
  | 2,2 => 11049989114
  | 3,0 => 1385241347
  | 3,1 => -10223960847
  | 3,2 => -10653587463
  | 3,3 => 12102353947
  | 4,0 => -6068259911
  | 4,1 => -1155047451
  | 4,2 => 1485520711
  | 4,3 => -10480774329
  | 4,4 => 10363379565
  | 5,0 => 4255804227
  | 5,1 => 3473543925
  | 5,2 => 6663497010
  | 5,3 => -2298436869
  | 5,4 => -13838703467
  | 5,5 => 11040530997
  | 6,0 => 2990609856
  | 6,1 => -969498749
  | 6,2 => -7349197179
  | 6,3 => -1829920404
  | 6,4 => 1240464839
  | 6,5 => -10013661163
  | 6,6 => 12389268558
  | _,_ => 0

def Z (i j : Fin 7) := factor i.val j.val

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

def hints (i : Fin 25) : ℕ :=
  match i.val with
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 3
  | 9 => 3
  | 10 => 4
  | 11 => 4
  | 12 => 7
  | 13 => 1
  | 14 => 3
  | 15 => 3
  | 16 => 5
  | 17 => 6
  | 18 => 1
  | 19 => 4
  | 20 => 2
  | 21 => 7
  | 22 => 5
  | 24 => 2
  | _ => 0

theorem passed : f.verified book = true := by
  apply f.checkedAt_sound (hints := hints)
  decide +kernel

theorem tight : book.tight = true := by decide +kernel

theorem fit : ∀ t : ℕ → ℝ, t 0 = 0 → t 8 = Real.pi → f.Fits t 8 := by
  intro t ht hn
  apply f.fits_of
  intro i hi
  have h₀ : (ref 0).x = 0 := (ref_eq 0 (by decide)).trans seed.t_zero
  have h₁ : (ref 8).x = Real.pi := (ref_eq 8 le_rfl).trans seed.t_end
  interval_cases i <;> simp [f,coord,ht,hn,h₀,h₁]

end Erdos1045.Small.Cert8R8
