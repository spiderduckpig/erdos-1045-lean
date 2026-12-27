module

public import Diameter.MatrixFrameBounds

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

variable {m : ℕ} [NeZero m]

/-- Sine on a chord layer. -/
def sine (n j t : ℕ) : QI := QI.sinPi ((j : ℚ) / n) t

theorem sine_holds (n j t : ℕ) : (sine n j t).Holds (Spectral.sine n j) := by
  have h := QI.holds_sinPi ((j : ℚ) / n) t
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    show (j : ℝ) / n * Real.pi = Real.pi * j / n by ring] at h
  exact h

def weights (i j : Fin m) (t : ℕ) : QI :=
  let k := i.val - j.val
  QI.point 1 / (sine (2*m) k t).sq + QI.point 1 / (sine (2*m) (m-k) t).sq

theorem weights_hold {t : ℕ}
    (hs : ∀ k, 0 < k → k < m → (sine (2*m) k t).sq.Away)
    (i j : Fin m) (hij : j < i) : (weights i j t).Holds (Secant.gridWeight i j) := by
  rw [Secant.gridWeight_eq hij]
  have hk : 0 < i.val - j.val := Nat.sub_pos_of_lt hij
  have ht : i.val - j.val < m := (Nat.sub_le _ _).trans_lt i.isLt
  exact (point_one.div (sine_holds _ _ _).sq (hs _ hk ht)).add
    (point_one.div (sine_holds _ _ _).sq (hs _ (Nat.sub_pos_of_lt ht) (by omega)))

def harmonicBox (m : ℕ) [NeZero m] : QI := QI.point (∑ k : ZMod m, 1 / (k.val : ℚ))

theorem harmonicBox_holds (m : ℕ) [NeZero m] : (harmonicBox m).Holds (Secant.harmonic m) := by
  unfold harmonicBox Secant.harmonic
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    QI.holds_point (∑ k : ZMod m, 1 / (k.val : ℚ))

def signBox (s : Fin (2*m) → Bool) (i : Fin m) : QI :=
  if s (Secant.slot i) then QI.point 1 else -(QI.point 1)

omit [NeZero m] in
theorem signBox_holds (s : Fin (2*m) → Bool) (i : Fin m) :
    (signBox s i).Holds (Secant.sign s i) := by
  unfold signBox Secant.sign
  split
  · exact point_one
  · exact point_one.neg

/-- Six scalar inputs to the sector estimate. -/
structure Parameters where
  τ : QI
  δ : QI
  a₀ : QI
  ε : QI
  C : QI
  v : QI

namespace Parameters

structure Holds (P : Parameters) (τ δ a₀ ε C v : ℝ) : Prop where
  tau : P.τ.Holds τ
  delta : P.δ.Holds δ
  ref : P.a₀.Holds a₀
  eps : P.ε.Holds ε
  cos : P.C.Holds C
  energy : P.v.Holds v

def half (P : Parameters) : QI := (P.τ + P.a₀).scale (1/2)
def cap (P : Parameters) : QI := (P.τ + P.δ + QI.point 2 * P.a₀).scale (1/2)

def size (m : ℕ) : QI := QI.point 2 * QI.point m

theorem size_holds (m : ℕ) : (size m).Holds (2 * (m : ℝ)) :=
  point_two.mul (by simpa using QI.holds_point (m : ℚ))

/-- All nonvanishing conditions needed to evaluate the sector coefficients. -/
def Safe (P : Parameters) (m t : ℕ) : Prop :=
  (P.half.cos t).Away ∧ (P.τ.cos t).Away ∧ (P.cap.cos t).Away ∧
  (size m * (P.τ.cos t).pow 3).Away ∧ (size m * P.ε).Away ∧
  ∀ k : Fin m, 0 < k.val → (sine (2*m) k.val t).sq.Away

instance (P : Parameters) (m t : ℕ) : Decidable (P.Safe m t) := by
  unfold Safe
  infer_instance

/-- `t` is the number of Taylor terms and `d` the square root grid denominator. -/
def boxes (P : Parameters) (s : Fin (2*m) → Bool) (t d : ℕ) : SectorBoxes m where
  ρ := P.half.tan t
  k := P.τ.tan t + P.v * (QI.point 2 * harmonicBox m).sqrt d / (size m * (P.τ.cos t).pow 3)
  χ := P.cap.tan t
  α := P.C * (P.δ + P.a₀) * (QI.point 1 + (P.cap.tan t).sq) / (size m * P.ε)
  W i j := weights i j t
  σ := signBox s

theorem Holds.boxes {P : Parameters} {τ δ a₀ ε C v : ℝ}
    (h : P.Holds τ δ a₀ ε C v) (s : Fin (2*m) → Bool) {t d : ℕ}
    (hs : P.Safe m t) (hd : 0 < d) :
    (P.boxes s t d).Holds (Secant.data s τ δ a₀ ε C v) := by
  obtain ⟨hr, ht, hc, he, hn, hw⟩ := hs
  have hcap : P.cap.Holds (Secant.slopeCap τ δ a₀) :=
    holds_half ((h.tau.add h.delta).add (point_two.mul h.ref))
  have hchi := hcap.tan t hc
  constructor
  · exact (holds_half (h.tau.add h.ref)).tan t hr
  · exact (h.tau.tan t ht).add
      ((h.energy.mul ((point_two.mul (harmonicBox_holds m)).sqrt d hd)).div
        ((size_holds m).mul ((h.tau.cos t).pow 3)) he)
  · exact hchi
  · exact ((h.cos.mul (h.delta.add h.ref)).mul (point_one.add hchi.sq)).div
      ((size_holds m).mul h.eps) hn
  · exact weights_hold (fun k hk hkm => hw ⟨k, hkm⟩ hk)
  · exact signBox_holds s

end Parameters

end Erdos1045.SecantMatrix.Enclosure
