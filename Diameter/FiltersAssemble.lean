module

public import Diameter.FiltersCalc
public import Diameter.FiltersEvent
public import Diameter.TailCompletionFilter
public import Diameter.FourierBand

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Tail Real

variable {n m : ℕ} [NeZero n] {θ : Fin n → ℝ} {τ δ b R G H P : ℝ}
  {s : Fin n → Bool} {Y : ZMod n → ℂ} {q : Band ℝ}

theorem angular_exists (hn : 34 ≤ n) (hm : n = 2*m)
    (ht : ∀ i, grid θ (i+m) = grid θ i) (hc : ∑ i, sin (grid θ i) = 0)
    (hx : CrossingData s θ Y τ δ) (hq : q.Priced n G τ δ b R) :
    ∃ S, Angular (grid θ) τ q.t S := by
  let E := Spectral.energy (realList (Spectral.turn (grid θ)))
  have h₀ : 0 ≤ E := by unfold E Spectral.energy; positivity
  refine ⟨√E, hn, (fun i => hx.turn ((ZMod.finEquiv n).symm i)), hq.small, hq.ratio,
    hq.t₁, hq.t₀, hc, sqrt_nonneg _, (sq_sqrt h₀).symm, ?_⟩
  rw [sq_sqrt h₀]
  exact period_variance (by omega) hm (Spectral.turn (grid θ))
    (fun i => by unfold Spectral.turn; rw [ht]) hc

theorem radial_residual {f : Fin n → ℝ} (hn : 3 ≤ n) (hm : n = 2*m) (ha : AntiField f m)
    {U : ZMod n → ℂ} (hy : complete n f + U = Y) (i : Fin n) :
    radial Y i - f i = radial U i := by
  have he := congrFun (complete_radial hm hn ha) i
  unfold radial edgeImag at he ⊢
  rw [← hy]
  change -(n * (Spectral.chord (fun j => complete n f j + U j) 1 (ZMod.finEquiv n i)).im) - f i = _
  rw [chord_add, Complex.add_im]
  linarith only [he]

set_option maxHeartbeats 1000000 in
theorem estimate (hn : 34 ≤ n) (hm : n = 2*m) (r : Rates n G H)
    (ha : AntiField (Box.field s) m) (hc : ∀ i, Y (i+m) = Y i)
    (ht : ∀ i, grid θ (i+m) = grid θ i) (hs : ∑ i, sin (grid θ i) = 0)
    {z : ZMod n → ℂ} (hz : ∀ i, z i = Spectral.w i + Spectral.angleField (grid θ) i + Y i)
    (hx : CrossingData s θ Y τ δ)
    (hb : ∀ p : Pair n, ratios z p ≠ 0 ∧ ‖ratios z p‖ ≤ R ∧ |(ratios z p).arg| ≤ b)
    (hp : 0 ≤ P) (hp' : P^2 = 2 * ‖first (Box.field s)‖^2)
    (hq : q.Priced n G τ δ b R) (he : q.Usable s P) :
    (n:ℝ)^2*((∑ p : Pair n, 2 * Real.log ‖ratios z p‖) - Box.score s) < q.target := by
  let X := complete n (Box.field s)
  let U := Y - X
  let ξ := √(mean (fun i => (radial U i)^2))
  let W := √(Spectral.V (edgeReal U))
  have hr : 0 ≤ ξ := sqrt_nonneg _
  have hr' : ξ^2 = mean (fun i => (radial U i)^2) := sq_sqrt (by unfold mean; positivity)
  have hw : 0 ≤ W := sqrt_nonneg _
  have hw' : W^2 = Spectral.V (edgeReal U) := sq_sqrt (Spectral.V_nonneg _)
  have hxy : X+U = Y := by unfold U; abel
  have hu (i : ZMod n) : U (i+m) = U i := by
    unfold U X
    rw [Pi.sub_apply, Pi.sub_apply, hc, (completion hm (by omega) ha).1]
  have hd := radial_residual (by omega) hm ha hxy
  obtain ⟨S,hS⟩ := angular_exists hn hm ht hs hx hq
  obtain ⟨hf,hfour,hcenter,htrans⟩ := forced_box_exact hn hm r hp hp' ha hq he.high hu hr hr' hw hw'
  have hz' (i : ZMod n) : z i = Spectral.w i + Spectral.angleField (grid θ) i +
      (complete n (Box.field s) i + U i) := by
    rw [hz]
    exact congrArg (fun x => Spectral.w i + Spectral.angleField (grid θ) i + x) (congrFun hxy i).symm
  have hfourth : (n:ℝ)^2 * Frozen.fourth (ratios (complete n (Box.field s))) ≤ q.F^2 := by
    rcases he.fourth with h | h
    · have hh := (mul_le_mul_of_nonneg_left hfour (sq_nonneg _)).trans h
      have hF : q.x^2 * Spectral.energy (complete n (Box.field s)) ≤ (q.F / n)^2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact le_trans (le_of_eq (by ring)) hh
      have hY := Frozen.fourth_bound hf (sizeSq_ratios _).le hF
      rw [div_pow, le_div_iff₀ (by positivity), mul_comm] at hY
      exact hY
    · exact h
  have hlog := priced_log_fourth hn hm hq r ha hu ht hz' hf hb hfourth hS hr hr' hw hw' hcenter
  rw [hxy] at htrans
  obtain ⟨hj,hrb,hpot⟩ := scaled_slots r hx hq he hS htrans hr
    (by simp only [hd, hr'])
  simp only [hd] at hpot
  have h₀ := hS.norm
  refine hq.eliminate (by positivity) (by positivity) (by positivity) hj hrb ?_ hpot hlog
  linarith only [mul_le_mul_of_nonneg_left he.high (Nat.cast_nonneg (α := ℝ) n)]

variable [NeZero m] {s' : Fin (2*m) → Bool} {z' : Fin (2*m) → ℂ}
  {θ' : Fin (2*m) → ℝ} {Y' : ZMod (2*m) → ℂ}

open GridAngle

theorem Ready.upper (h : Ready s' z' θ' Y') (hl : 17 ≤ m) (r : Rates (2*m) G H)
    (hp : 0 ≤ P) (hp' : P^2 = 2 * ‖first (Box.field s')‖^2)
    (hq : q.Priced (2*m) G (table (2*m)).tau (table (2*m)).delta b R)
    (he : q.Usable s' P)
    (layers : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (angleCap (2*m) k : ℝ) ≤ b ∧ (radiusCap (2*m) k : ℝ) ≤ R) :
    ((2*m:ℕ):ℝ)^2*(Real.log (M (2*m) / ((2*m:ℕ):ℝ)^(2*m)) - Box.score s') < q.target := by
  obtain ⟨ha,hc,ht,hs,hz,hx,hb,hlog⟩ := h
  rw [← hlog]
  apply estimate (by omega) rfl r ha hc ht hs hz hx _ hp hp' hq he
  intro p
  obtain ⟨k,hl,hu,hn,hr,ha⟩ := hb p
  exact ⟨hn,hr.trans (layers k hl hu).2,ha.trans (layers k hl hu).1⟩

end Erdos1045.Filters
