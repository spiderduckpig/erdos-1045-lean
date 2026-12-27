module

public import Diameter.ConvexSmallLambda
public import Diameter.FourierGrid

@[expose] public section

namespace Erdos1045.Cone.SmallCaps

open Spectral.Grid

/-- Endpoints in multiples of one ten-billionth. -/
structure Band where
  lo : ℕ
  hi : ℕ

namespace Band

def nat (j : ℕ) : Band := ⟨sc*j, sc*j⟩
def tick (j : ℕ) : Band := ⟨j, j⟩
def frac (j n : ℕ) : Band := ⟨sc*j/n, sc*j/n+1⟩
def trig (n j : ℕ) : Band := ⟨bot n j, top n j⟩

instance : Add Band := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Mul Band := ⟨fun a b => ⟨a.lo*b.lo/sc,a.hi*b.hi/sc+1⟩⟩
instance : Sub Band := ⟨fun a b => ⟨a.lo-b.hi,a.hi-b.lo⟩⟩
instance : Div Band := ⟨fun a b => ⟨a.lo*sc/b.hi,a.hi*sc/b.lo+1⟩⟩

def root (a : Band) : Band := ⟨0, Nat.sqrt (sc*a.hi)+1⟩
def join (a b : Band) : Band := ⟨max a.lo b.lo,max a.hi b.hi⟩

def piLo : ℕ := 3141592653589
def piHi : ℕ := 3141592653590

def sb (B : ℕ) : Band := ⟨bot piHi (sc*B), top piLo (sc*B)⟩
def cb (B : ℕ) : Band :=
  ⟨bot (2*piLo) (piLo-2*sc*B), top (2*piHi) (piHi-2*sc*B)⟩

def ext (P Q F s d sg cp cn : Band) : Band :=
  if (P*cp).hi ≤ (Q*sg + P*cn).lo then
    s*(P*sg+Q*cp) + Q*d - s*(Q*cn+F)
  else s*(P*P+Q*Q).root + Q*d - s*F

def upper (n k : ℕ) (P Q F s t d : Band) : Band :=
  let sg := trig n (k+1)
  let cp := trig (2*n) (n-2*k) * trig (2*n) (n-2)
  let cn := trig n k * trig n 1
  let sz := trig n (k-1)
  let cz := trig (2*n) (n-2*(k-1))
  join (t*(P*sz+F) + Q*d - t*Q*cz) (ext P Q F s d sg cp cn)

def variance (P Q F A J l h d : Band) : Band :=
  let two := nat 2
  let half := frac 1 2
  ((P*P+Q*Q)*A+Q*Q*J)*half+F*F*A -
    (P*P*J*half+two*Q*F*l*h+Q*Q*h*d)

def cost (n k D U B L : ℕ) : Band :=
  let one := nat 1
  let two := nat 2
  let h := trig n k / trig n 1
  let d := h / nat n
  let s := frac k n
  let l := frac (n-2*k) n
  let t := frac (n-k) n
  let A := nat k * t
  let J := l*(trig n (2*k)/trig n 2)
  let P := cb B
  let Q := sb B + two*tick L*d
  let F := tick L*l
  let V := variance P Q F A J l h d
  let M := upper n k P Q F s t d
  let ell := one / trig (2*n) (n-1)
  let E := (nat (n*n)*(ell-one) + frac D 10000) / nat n
  let u := frac U 10000
  E/(two*tick L) + ell*(A-h*d)*tick L + (two*u*V).root +
    M*u + frac D (10000*n*n)*h*sb B

def test (n k D U B L : ℕ) : Bool :=
  decide (B ≤ 150) && decide (0 < (trig n 1).lo) && decide (0 < (trig n 2).lo) &&
  decide (0 < (trig (2*n) (n-1)).lo) && decide (0 < (nat 2*tick L).lo) &&
  decide ((cost n k D U B L).hi < (trig n k / trig n 1 * sb B).lo)

end Band

def check (n s k : ℕ) : Bool :=
  b n s k == 0 || Band.test n k (D n (s-1)) (U n (s-1)) (b n s k) (lam n s k)

def sweep (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => sweep f i && f (i+1)

def orderTest (n : ℕ) : Bool :=
  sweep (fun s => sweep (check n s) (n/2)) (steps n - 1)

end Erdos1045.Cone.SmallCaps

