module

public import Diameter.SmallFastFrame
public import Diameter.GraphQ

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame

variable {d k : ℕ} (f : Frame d k)

def fastQRow (c : List ℕ) (u : QRow k) : Bool :=
  match u.shift with
  | none => f.fastRow c u.row
  | some r => f.smoothOK c u.i u.j r

theorem fastQRow_sound {c : List ℕ} {u : QRow k} (h : f.fastQRow c u = true) :
    f.qRowOK c u = true := by
  unfold fastQRow at h
  unfold qRowOK
  cases hs : u.shift with
  | none =>
    rw [hs] at h
    exact f.fastRow_sound h
  | some r =>
    rw [hs] at h
    exact h

def qRowsAt (c : List ℕ) (R : List (QRow k)) (den : ℕ) :=
  Fast.covers c R QRow.i QRow.j QRow.w den && R.all (f.fastQRow c)

theorem qRowsAt_sound {c : List ℕ} {R : List (QRow k)} {den : ℕ}
    (h : f.qRowsAt c R den = true) : f.qRowsOK c R den = true := by
  simp only [qRowsAt,qRowsOK,Bool.and_eq_true,List.all_eq_true] at h ⊢
  exact ⟨Fast.covers_sound h.1,fun u hu => f.fastQRow_sound (h.2 u hu)⟩

def qCheckedAt (l : QPlan k) (hints : Fin k → ℕ) :=
  f.keysAt l.c hints && f.qRowsAt l.c l.R l.den && l.A.all f.bonusOK &&
  l.C.all (fun p => decide (p.j ≤ l.c.length))

theorem qCheckedAt_sound {l : QPlan k} {hints : Fin k → ℕ} (h : f.qCheckedAt l hints = true) :
    f.qVerified l = true := by
  simp only [qCheckedAt,qVerified,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨f.keysAt_sound h.1.1.1,f.qRowsAt_sound h.1.1.2⟩,h.1.2⟩,h.2⟩

end Erdos1045.Sine.Frame
