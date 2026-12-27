module

public import Diameter.SmallBound
import Diameter.SmallCert8R1

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert8R2

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / Box.exactRat 3
  | 2 => Box.exactRat (151720403395058/100000000000000)
  | 3 => Box.exactRat (190292409314082/100000000000000)
  | 4 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 5 => Box.exactRat (224727129931704/100000000000000)
  | 6 => Box.exactRat (255448221016688/100000000000000)
  | 7 => Box.exactRat (291336152354527/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 5)
  | 2 => some 0
  | 3 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | _ => none

def keys (i : Fin 21) : Key :=
  match i.val with
  | 0 => ⟨[4],true,false⟩
  | 1 => ⟨[4,5],true,false⟩
  | 2 => ⟨[4,5,6],true,false⟩
  | 3 => ⟨[5],true,false⟩
  | 4 => ⟨[5,6],true,false⟩
  | 5 => ⟨[5,6,7],true,false⟩
  | 6 => ⟨[1,2,5,6,7],false,false⟩
  | 7 => ⟨[1,2],true,false⟩
  | 8 => ⟨[0],true,true⟩
  | 9 => ⟨[6],true,false⟩
  | 10 => ⟨[6,7],true,false⟩
  | 11 => ⟨[1,6,7],false,false⟩
  | 12 => ⟨[1],true,false⟩
  | 13 => ⟨[1,2,6,7],false,false⟩
  | 14 => ⟨[7],true,false⟩
  | 15 => ⟨[1,7],false,false⟩
  | 16 => ⟨[2],true,false⟩
  | 17 => ⟨[2,3],true,false⟩
  | 18 => ⟨[3],true,false⟩
  | 19 => ⟨[1,5,6,7],false,false⟩
  | 20 => ⟨[1,2,7],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | _ => 0

def f : Frame 5 21 := ⟨ref,free,coord,keys⟩

def rows : List (Row 21) := [
  ⟨5,4,100000000000000,100,.arc [4] [] 0 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 1 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 2 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 3 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 4 []⟩,
  ⟨5,1,100000000000000,100,.arc [5,6,7] [] 5 []⟩,
  ⟨5,3,399928894,100,.arc [5,6,7,9,10] [3] 6 [⟨5,7,8,[(5,1),(7,1),(8,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 9 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7] [] 10 []⟩,
  ⟨6,2,79384948467442,100,.arc [6,7,9] [2] 11 [⟨10,12,8,[(10,1),(12,1),(8,1)],3,[]⟩]⟩,
  ⟨6,3,478456776,100,.arc [6,7,9,10] [2] 13 [⟨10,7,8,[(10,1),(7,1),(8,1)],3,[]⟩]⟩,
  ⟨7,1,100000000000000,100,.arc [7] [] 14 []⟩,
  ⟨7,2,27981347840760,100,.arc [7,9] [1] 15 [⟨14,12,8,[(14,1),(12,1),(8,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 12 []⟩,
  ⟨3,1,100000000000000,100,.arc [1,2] [] 7 []⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 16 []⟩,
  ⟨2,0,100000000000000,100,.arc [2,3] [] 17 []⟩,
  ⟨3,0,100000000000000,100,.arc [3] [] 18 []⟩,
  ⟨5,2,100000000000000,100,.cross 2 4 5 17 0⟩,
  ⟨5,3,99999600071106,100,.cross 3 4 5 18 0⟩,
  ⟨6,2,20615051532558,100,.cross 2 4 6 17 1⟩,
  ⟨6,3,99999521543224,100,.cross 3 4 6 18 1⟩,
  ⟨7,2,72018652159240,100,.cross 2 4 7 17 2⟩,
  ⟨7,3,100000000000000,100,.cross 3 4 7 18 2⟩]

def extras : List (Bonus 21) := [
  ⟨1000000000,.transfer 19 12 5⟩,
  ⟨1000000000,.transfer 20 7 14⟩]

def pivots : List (Pivot) := []

def book : Plan 21 := ⟨[1,3,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 10232912168
  | 1,1 => 12957906495
  | 2,1 => -12959105372
  | 2,2 => 14659355217
  | 3,1 => 146416897
  | 3,2 => 165188449
  | 3,3 => 26283587060
  | 4,1 => -3364911572
  | 4,2 => -2846450719
  | 4,3 => -8339987590
  | 4,4 => 20457962965
  | 5,1 => 86541624
  | 5,2 => 350522249
  | 5,3 => -3302167683
  | 5,4 => -10230137399
  | 5,5 => 18130285371
  | _,_ => 0

def Z (i : Option (Fin 5)) (j : Fin 6) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

theorem passed : f.verified book = true := by decide +kernel

theorem negative : (f.budget book).losing (boxLevel 8 (22350/100000)) Z 10000000000 = true := by
  decide +kernel

theorem exclude {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,3,4])
    (hi : Function.Injective z) : F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ) := by
  refine f.exclude book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at ha
  change p.t 4 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert8R2
