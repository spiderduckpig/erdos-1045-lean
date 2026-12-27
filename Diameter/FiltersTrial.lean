module

public import Diameter.FiltersSelected
public import Diameter.FiltersDirect
public import Diameter.FiltersUsable
public import Diameter.FiltersRange
public import Diameter.RegularEffective
public import Diameter.RegularSample
import Diameter.BuildGroup0314

@[expose] public section

namespace Erdos1045.Filters

open GridAngle

deriving instance DecidableEq for Sample

def extra : ℕ → List Sample
  | 17 => [⟨992,4365269,1020232,false,2909153,2369640⟩]
  | 20 => [⟨4032,4406278,1029700,false,2486777,2411189⟩]
  | _ => []

def Sample.Moment (m : ℕ) [NeZero m] (a : Sample) : Prop :=
  ((2*m:ℕ):ℝ)^2*Frozen.fourth (Tail.ratios (Tail.complete (2*m) (Box.field (word m a.x)))) ≤ 0.9^2

structure Facts (m x : ℕ) [NeZero m] : Prop where
  pv : ∀ a ∈ samples m, a.PV m
  td : ∀ a ∈ selected m, a.TD m
  exceptional : ∀ a ∈ extra m, a.x = x → a.TD m ∧ a.Moment m

def localCheck (m : ℕ) (a : Sample) (q : Band ℚ) : Bool :=
  let N := (2:ℚ)*m
  decide ((a.g:ℚ) / 10000000 ≤ q.g ∧
    (if a.diff then N/2*1.031 else N*q.o) * ((a.d:ℚ) / 10000000) ≤ q.s) &&
  (decide (a ∈ selected m ∧
    (N*q.x)^2*(q.K*((a.v:ℚ)/10000000)+q.hi^2/2) ≤ q.F^2) ||
   decide (a ∈ extra m ∧ (0.9:ℚ)^2 ≤ q.F^2))

def wordCheck (m : ℕ) (b R : ℚ) (a : Sample) (row : Bool × Band ℚ) : Bool :=
  let n := 2*m
  let q := row.2
  decide ((a.p:ℚ)/10000000 ≤ q.hi ∧
    q.target ≤ (n:ℚ)^2 * (GridTrial.target n - (a.v:ℚ)/10000000)) &&
  (if row.1 then
    q.direct n (multiplier n).1 (table n).tau (table n).delta b R && localCheck m a q
   else
    q.check n (multiplier n).1 (multiplier n).2 (table n).tau (table n).delta b R
      (q.target+0.3) && decide (q.lo = 0))

variable {m : ℕ} [NeZero m] {a : Sample} {q : Band ℚ} {P : ℝ} {b R : ℚ}

theorem local_sound {G τ δ b R : ℝ}
    (h : localCheck m a q = true) (hf : Facts m a.x)
    (hq : q.cast.Priced (2*m) G τ δ b R)
    (hp : 0 ≤ P) (hp' : P^2 = 2*‖Tail.first (Box.field (word m a.x))‖^2)
    (hv : a.PV m) (hi : (a.p:ℝ)/10000000 ≤ q.cast.hi) :
    q.cast.Usable (word m a.x) P := by
  simp only [localCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hg := (Rat.cast_le (K := ℝ)).mpr h.1.1
  have hs := (Rat.cast_le (K := ℝ)).mpr h.1.2
  push_cast at hg
  have hs' : (if a.diff then (2*(m:ℝ))/2*1.031 else 2*(m:ℝ)*q.cast.o) *
      ((a.d:ℝ)/10000000) ≤ q.cast.s := by
    by_cases hdiff : a.diff = true
    · rw [ite_eq_left hdiff] at hs ⊢
      push_cast at hs
      exact hs
    · rw [ite_eq_right hdiff] at hs ⊢
      push_cast at hs
      exact hs

  rcases h.2 with ⟨ha,h4⟩ | ⟨ha,h4⟩
  · have h' := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at h'
    exact (Sample.effective hq hp hp' hv (hf.td _ ha) hi hg hs' h').usable
  · obtain ⟨⟨ho,hd⟩,hc⟩ := hf.exceptional a ha rfl
    have h' := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at h'
    refine ⟨(le_of_sq_le_sq (hp'.trans_le hv.1) (by positivity)).trans hi,
      .inr (hc.trans h'), fun i => (ho i).trans hg, ?_⟩
    intro t S hS ht hω
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hd₀ : 0 ≤ (a.d:ℝ)/10000000 := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right hs' hS)
    by_cases hdiff : a.diff = true
    · rw [ite_eq_left hdiff] at hd ⊢
      have hc := potential_diff hd₀ hd ht
      refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq ?_
      push_cast
      field_simp
    · rw [ite_eq_right hdiff] at hd ⊢
      have hc := potential_sd hd₀ hd hω
      refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq ?_
      push_cast
      ring

def Beats (m : ℕ) [NeZero m] (a : Sample) (P : ℝ) (b R : ℚ) (q : Band ℝ) : Prop :=
  q.Priced (2*m) (multiplier (2*m)).1 (table (2*m)).tau (table (2*m)).delta b R ∧
  q.Usable (word m a.x) P ∧
  q.target ≤ ((2*m:ℕ):ℝ)^2*((GridTrial.target (2*m):ℝ) - Box.score (word m a.x))

theorem word_sound {row : Bool × Band ℚ}
    (hl : 17 ≤ m) (hu : m ≤ 63) (hf : Facts m a.x) (ha : a ∈ samples m)
    (h : wordCheck m b R a row = true)
    (hp : 0 ≤ P) (hp' : P^2 = 2*‖Tail.first (Box.field (word m a.x))‖^2) :
    Beats m a P b R row.2.cast := by
  simp only [wordCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv := hf.pv a ha
  have hi := (Rat.cast_le (K := ℝ)).mpr h.1.1
  have ht := (Rat.cast_le (K := ℝ)).mpr h.1.2
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat] at ht
  push_cast at hi
  have he : row.2.cast.target ≤ ((2*m:ℕ):ℝ)^2 *
      ((GridTrial.target (2*m):ℝ) - Box.score (word m a.x)) :=
    ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv.2 _) (sq_nonneg _))
  have hh := h.2
  split at hh
  · rw [Bool.and_eq_true] at hh
    have hd := Band.direct_sound hh.1
    exact ⟨hd, local_sound hh.2 hf hd hp hp' hv hi, he⟩
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hh
    have hd := Band.sound hh.1
    have hl' : row.2.cast.lo ≤ P := by
      change (row.2.lo:ℝ) ≤ P
      rw [hh.2, Rat.cast_zero]
      exact hp
    have hu' : P ≤ row.2.cast.hi :=
      (le_of_sq_le_sq (hp'.trans_le hv.1) (by positivity)).trans hi
    exact ⟨hd.priced, (hd.effective (by omega) (even_two_mul m)
      (rates hl hu) hp' hl' hu').usable, he⟩

end Erdos1045.Filters
