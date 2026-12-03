module

public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Radial Upcrossing Inequalities for Nonnegative Subharmonic Functions on the Unit Disc

We resolve MathOverflow question 464399 (posed by user `an_ordinary_mathematician`, February 18,
2024), which asks whether Doob's submartingale `[0, lam]`-upcrossing inequality admits the radial
counterpart
`∫ θ in [0, 2π), U_lam(f, θ) dθ ≤ lam⁻¹ * ∫ θ in 0..2π, f(exp(i θ)) dθ`
for every nonnegative subharmonic function `f` defined on an open neighborhood of the closed unit
disc in `ℂ` and every threshold `lam > 0`, and, if not, what valid replacements hold.

## Main Results

1. `smooth_counterexample_all_lambda` and `mathoverflow_464399`: The proposed radial upcrossing
   inequality fails for every threshold `lam > 0`, even for `C^∞`-smooth nonnegative subharmonic
   functions on an open disc `ball 0 R` (`R > 1`) that vanish on a neighborhood of the origin and
   satisfy `IsGreatest {N : ℕ | HasRadialUpcrossings f lam θ N} 1` for every direction `θ ∈ ℝ`,
   achieving ratio arbitrarily close to `2π / (2π - 1 / 50) > 1` (via a punctured boundary arc of
   half-width `d = 4 / 5` combined with a central Poisson dipole of weight `79 / 50 < 2 d`,
   composed with a smooth convex truncation after adding an infinitesimal logarithmic potential).
2. `harmonic_posPart_counterexample_all_lambda`: For every `lam > 0`, the proposed inequality also
   fails for `f(z) = max 0 (u(z))`, where `u` is the real part of a holomorphic function on an
   open disc `ball 0 R` (`R > 1`) with `u(0) = 0` (so `f` carries no logarithmic mass at `0`).
3. `first_upcrossing_measure_le`: Universal weak-type `(1, 1)` replacement for the first radial
   upcrossing set, `volume {θ ∈ [0, 2π) | 1 ≤ U_lam(f, θ)} ≤ (2 / lam) * ∫_0^{2π} f(e^{iθ}) dθ`,
   valid for all nonnegative upper-semicontinuous subharmonic functions on any open neighborhood
   of the closed unit disc (via the upper-semicontinuous subharmonic maximum principle, Baire
   Lipschitz approximation, Poisson majorization, layer-cake domination by the centered circular
   Hardy-Littlewood maximal operator, and cyclic minimal-cover multiplicity at most `2`).
4. `first_upcrossing_const_duality`: Exact structural duality identifying the sharp radial
   first-upcrossing constant (over all nonnegative subharmonic functions and equally over all
   `C^∞`-smooth nonnegative subharmonic functions) with the weak-type `(1, 1)` norm of the
   circular Poisson radial maximal operator, together with the strict two-sided bounds
   `2π / (2π - 1 / 50) ≤ smoothFirstUpcrossingConst = firstUpcrossingConst = poissonWeakConst ≤ 2`.
5. `radial_subharmonic_upcrossing_le`, `convex_subharmonic_upcrossing_le`, and
   `constant_one_sharp`: Sharp constant-`1` radial upcrossing inequalities for all nonnegative
   radial subharmonic functions (proved radially nondecreasing on `[0, 1]`) and all nonnegative
   continuous convex functions on open convex neighborhoods of the closed unit disc, with
   optimality of the constant `1` for every `lam > 0`.
6. `kakutani_walk_upcrossing_le`: Sharp constant-`1` isotropic Kakutani-Doob circle-step walk
   upcrossing inequality `2π * E[U_lam(f ∘ Z)] ≤ lam⁻¹ * ∫_0^{2π} f(e^{iθ}) dθ` for arbitrary
   nonnegative upper-semicontinuous subharmonic functions on any open neighborhood of the closed
   unit disc and arbitrary continuous adapted step radii `0 ≤ stepRad k z ≤ 1 - ‖z‖`.
-/

@[expose] public section

namespace Mathoverflow464399

/-! ## Section 1: Public Definitions -/

/-- A real-valued function `f : ℂ → ℝ` is subharmonic on `U ⊆ ℂ` if `U` is open, `f` is upper
semicontinuous on `U`, and on every closed disc `closedBall z r ⊆ U` of positive radius `r`,
`f z` is bounded above by its circle average `Real.circleAverage f z r`. -/
def SubharmonicOn (f : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ UpperSemicontinuousOn f U ∧
    ∀ z ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ U → f z ≤ Real.circleAverage f z r

/-- Along direction `θ`, `f` admits at least `N` radial `[0, lam]`-upcrossings on `[0, 1)` if there
exist `0 ≤ x₀ < y₀ < x₁ < y₁ < ⋯ < x_{N-1} < y_{N-1} < 1` such that `f(xᵢ exp(i θ)) = 0` and
`lam ≤ f(yᵢ exp(i θ))` for all `i : Fin N`. -/
def HasRadialUpcrossings (f : ℂ → ℝ) (lam θ : ℝ) (N : ℕ) : Prop :=
  ∃ x y : Fin N → ℝ,
    (∀ i, 0 ≤ x i ∧ x i < y i ∧ y i < 1) ∧
    (∀ i j, i < j → y i < x j) ∧
    (∀ i, f ((x i : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 ∧
      lam ≤ f ((y i : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

/-- The radial `[0, lam]`-upcrossing count of `f` along direction `θ`, valued in `ENNReal` as the
supremum of all `N : ℕ` for which `HasRadialUpcrossings f lam θ N` holds. -/
noncomputable def radialUpcrossings (f : ℂ → ℝ) (lam θ : ℝ) : ENNReal :=
  ⨆ (N : ℕ) (_ : HasRadialUpcrossings f lam θ N), (N : ENNReal)

/-- The normalized Poisson kernel `(1 - r²) / (1 + r² - 2 r cos ψ)` on the unit disc. -/
noncomputable def poissonDiskKernel (r ψ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos ψ)

/-- The circular Poisson radial maximal operator applied to `g : ℝ → ℝ` at angle `θ`. -/
noncomputable def poissonRadialMax (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r ∈ Set.Ico (0 : ℝ) 1,
    v = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ}

/-- The sharp weak-type `(1, 1)` constant of `poissonRadialMax` over nonzero nonnegative continuous
`2π`-periodic boundary functions `g : ℝ → ℝ` and positive thresholds `lam > 0`. -/
noncomputable def poissonWeakConst : ℝ :=
  sSup {c : ℝ | ∃ (g : ℝ → ℝ) (lam : ℝ),
    Continuous g ∧ Function.Periodic g (2 * Real.pi) ∧ (∀ θ, 0 ≤ g θ) ∧
    0 < (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) ∧ 0 < lam ∧
    c = lam * (MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ}).toReal /
      (∫ θ in (0 : ℝ)..2 * Real.pi, g θ)}

/-- The sharp weak-type `(1, 1)` constant for the first radial `[0, lam]`-upcrossing set over all
nonnegative subharmonic functions on open neighborhoods of `closedBall 0 1` with positive boundary
integral and all `lam > 0`. -/
noncomputable def firstUpcrossingConst : ℝ :=
  sSup {c : ℝ | ∃ (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ),
    Metric.closedBall (0 : ℂ) 1 ⊆ U ∧ SubharmonicOn f U ∧ (∀ z ∈ U, 0 ≤ f z) ∧
    0 < (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∧ 0 < lam ∧
    c = lam * (MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ}).toReal /
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))}

/-- The sharp weak-type `(1, 1)` constant for the first radial `[0, lam]`-upcrossing set restricted
to `C^∞`-smooth nonnegative subharmonic functions on open neighborhoods of `closedBall 0 1`. -/
noncomputable def smoothFirstUpcrossingConst : ℝ :=
  sSup {c : ℝ | ∃ (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ),
    Metric.closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
    SubharmonicOn f U ∧ (∀ z ∈ U, 0 ≤ f z) ∧
    0 < (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∧ 0 < lam ∧
    c = lam * (MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ}).toReal /
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))}

/-- A finite sequence `v : Fin (n + 1) → ℝ` has at least `N` discrete `[0, lam]`-upcrossings if
there exist indices `s₀ < t₀ < s₁ < t₁ < ⋯ < s_{N-1} < t_{N-1}` in `Fin (n + 1)` with `v(sᵢ) = 0`
and `lam ≤ v(tᵢ)`. -/
def HasSeqUpcrossings (lam : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) (N : ℕ) : Prop :=
  ∃ s t : Fin N → Fin (n + 1),
    (∀ i, s i < t i) ∧ (∀ i j, i < j → t i < s j) ∧ (∀ i, v (s i) = 0 ∧ lam ≤ v (t i))

/-- The discrete `[0, lam]`-upcrossing count of a finite sequence `v : Fin (n + 1) → ℝ`. -/
noncomputable def seqUpcrossings (lam : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) : ℕ :=
  sSup {N : ℕ | HasSeqUpcrossings lam v N}

/-- Recursive trajectory `Z₀, …, Zₙ` of an isotropic Kakutani circle-step walk in `ℂ`. -/
noncomputable def kakutaniWalk :
    ∀ {n : ℕ}, (Fin n → ℂ → ℝ) → ℂ → (Fin n → ℝ) → Fin (n + 1) → ℂ
  | 0, _, z₀, _, _ => z₀
  | _ + 1, stepRad, z₀, ω, j =>
      Fin.lastCases
        (let z := kakutaniWalk (fun i => stepRad i.castSucc) z₀ (fun i => ω i.castSucc)
          (Fin.last _)
        z + (stepRad (Fin.last _) z : ℂ) * Complex.exp ((ω (Fin.last _) : ℂ) * Complex.I))
        (fun i => kakutaniWalk (fun m => stepRad m.castSucc) z₀ (fun m => ω m.castSucc) i)
        j

/-- The canonical normalized product measure `((2π)⁻¹ · volume|_{[0, 2π)})^⊗n` governing `n`
independent uniform angle increments on `[0, 2π)`. -/
noncomputable def angleProductMeasure (n : ℕ) : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n =>
    (ENNReal.ofReal (2 * Real.pi)⁻¹) •
      MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))

/-! ## Section 2: Elementary Trigonometric, Arctangent, and `π` Estimates -/

private lemma ray_eq (r θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = circleMap 0 r θ := by
  simp [circleMap]

private lemma exp_iθ_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = circleMap 0 1 θ := by
  simp [circleMap]

private lemma norm_exp_iθ (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_ray_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr, norm_exp_iθ, mul_one]

private lemma deriv_nonneg_mono {g g' : ℝ → ℝ} (hg : ∀ x ≥ (0 : ℝ), HasDerivAt g (g' x) x)
    (hg' : ∀ x ≥ (0 : ℝ), 0 ≤ g' x) (h0 : 0 ≤ g 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact h0
  · have hcont : ContinuousOn g (Set.Icc 0 x) := fun y hy =>
      (hg y hy.1).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo 0 x, HasDerivAt g (g' y) y := fun y hy => hg y hy.1.le
    have hmono : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hcont
        (fun y hy => (hdiff y (by simpa [interior_Icc] using hy)).hasDerivWithinAt)
        (fun y hy => hg' y (interior_subset hy).1)
    exact h0.trans (hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx)

private lemma sin_le_self {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h : 0 ≤ x - Real.sin x := by
    refine deriv_nonneg_mono (g := fun t => t - Real.sin t)
      (g' := fun t => 1 - Real.cos t) (fun t _ => ?_) (fun t _ => ?_) (by simp) hx
    · exact (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    · linarith [Real.cos_le_one t]
  linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ t ≥ (0 : ℝ), 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      linarith [show (-x) ^ 2 = x ^ 2 by ring]
  intro t ht
  have h : 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    refine deriv_nonneg_mono (g := fun s => Real.cos s - (1 - s ^ 2 / 2))
      (g' := fun s => s - Real.sin s) (fun s _ => ?_) (fun s hs => ?_) (by norm_num) ht
    · have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-s) s := by
        refine ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
          (by norm_num)
      refine ((Real.hasDerivAt_cos s).sub h1).congr_deriv (by ring)
    · linarith [sin_le_self hs]
  linarith

private lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h : 0 ≤ Real.sin x - (x - x ^ 3 / 6) := by
    refine deriv_nonneg_mono (g := fun s => Real.sin s - (s - s ^ 3 / 6))
      (g' := fun s => Real.cos s - (1 - s ^ 2 / 2))
      (fun s _ => ?_) (fun s _ => ?_) (by norm_num) hx
    · have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        refine ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv
          (by norm_num; ring)
      exact (Real.hasDerivAt_sin s).sub h1
    · linarith [one_sub_sq_div_two_le_cos s]
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x := by
    refine deriv_nonneg_mono (g := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
      (g' := fun s => Real.sin s - (s - s ^ 3 / 6))
      (fun s _ => ?_) (fun s hs => ?_) (by norm_num) hx
    · have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-s + s ^ 3 / 6) s := by
        refine (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).congr_deriv (by norm_num; ring)
      refine (h1.sub (Real.hasDerivAt_cos s)).congr_deriv (by norm_num; ring)
    · linarith [sin_ge_taylor3 hs]
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x := by
    refine deriv_nonneg_mono (g := fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
      (g' := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
      (fun s _ => ?_) (fun s hs => ?_) (by norm_num) hx
    · have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - s ^ 2 / 2 + s ^ 4 / 24) s := by
        refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin s)
    · linarith [cos_le_taylor4 hs]
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
    refine deriv_nonneg_mono
      (g := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (g' := fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
      (fun s _ => ?_) (fun s hs => ?_) (by norm_num) hx
    · have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
          (-s + s ^ 3 / 6 - s ^ 5 / 120) s := by
        refine ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720)).congr_deriv (by norm_num; ring)
      refine ((Real.hasDerivAt_cos s).sub h1).congr_deriv (by ring)
    · linarith [sin_le_taylor5 hs]
  linarith

private lemma self_le_tan {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.pi / 2) : x ≤ Real.tan x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have hcont : ContinuousOn (fun s => Real.tan s - s) (Set.Icc 0 x) := fun s hs => by
      have hcs : Real.cos s ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], lt_of_le_of_lt hs.2 hx1⟩).ne'
      exact ((Real.continuousAt_tan.2 hcs).sub continuousAt_id).continuousWithinAt
    have hmono : MonotoneOn (fun s => Real.tan s - s) (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 1 / Real.cos s ^ 2 - 1)
        (convex_Icc 0 x) hcont (fun s hs => ?_)
        (fun s hs => ?_)
      · rw [interior_Icc] at hs
        have hcs : Real.cos s ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2.trans hx1⟩).ne'
        exact ((Real.hasDerivAt_tan hcs).sub (hasDerivAt_id s)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hcp : 0 < Real.cos s :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2.trans hx1⟩
        have hcle : Real.cos s ^ 2 ≤ 1 := by
          nlinarith [Real.cos_le_one s, hcp]
        have hge : 1 ≤ 1 / Real.cos s ^ 2 := (one_le_div (sq_pos_of_pos hcp)).2 hcle
        linarith
    have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simp only [Real.tan_zero, sub_zero] at this
    linarith

private lemma tan_le_div_of_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ^ 2 < 2) :
    Real.tan x ≤ x / (1 - x ^ 2 / 2) := by
  have hden : 0 < 1 - x ^ 2 / 2 := by linarith
  have hcos : 0 < Real.cos x := lt_of_lt_of_le hden (one_sub_sq_div_two_le_cos x)
  rw [Real.tan_eq_sin_div_cos]
  exact div_le_div₀ hx0 (sin_le_self hx0) hden (one_sub_sq_div_two_le_cos x)

private lemma one_sub_cos_ge_of_mem {ψ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h1 : δ ≤ ψ) (h2 : ψ ≤ 2 * Real.pi - δ) : δ ^ 2 / 4 ≤ 1 - Real.cos ψ := by
  have hsin_d : (23 / 48 : ℝ) * δ ≤ Real.sin (δ / 2) := by
    have ht := sin_ge_taylor3 (x := δ / 2) (by linarith)
    have hd2 : δ ^ 2 ≤ 1 := by nlinarith
    have hd3 : δ ^ 3 ≤ δ := by nlinarith
    linarith
  have hhalf1 : δ / 2 ≤ ψ / 2 := by linarith
  have hhalf2 : ψ / 2 ≤ Real.pi - δ / 2 := by linarith
  have hsin_psi : Real.sin (δ / 2) ≤ Real.sin (ψ / 2) := by
    rcases le_total (ψ / 2) (Real.pi / 2) with hle | hge
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hhalf1
    · rw [← Real.sin_pi_sub (ψ / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
  have hhs : (23 / 48 : ℝ) * δ ≤ Real.sin (ψ / 2) := hsin_d.trans hsin_psi
  have hcos_id : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
    have hc : Real.cos ψ = Real.cos (2 * (ψ / 2)) := by congr 1; ring
    rw [hc, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
  rw [hcos_id]
  have hsq : ((23 / 48 : ℝ) * δ) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhs 2
  have hquarter : δ ^ 2 / 4 ≤ 2 * ((23 / 48 : ℝ) * δ) ^ 2 := by
    have : 2 * ((23 / 48 : ℝ) * δ) ^ 2 - δ ^ 2 / 4 = (241 / 1152 : ℝ) * δ ^ 2 := by ring
    linarith [sq_nonneg δ]
  linarith

private lemma arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h : 0 ≤ x - Real.arctan x := by
    refine deriv_nonneg_mono (g := fun s => s - Real.arctan s)
      (g' := fun s => 1 - 1 / (1 + s ^ 2)) (fun s _ => ?_) (fun s _ => ?_) (by simp) hx
    · exact (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
    · have hle : 1 / (1 + s ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
      linarith
  linarith

private lemma arctan_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  have h : 0 ≤ Real.arctan x - (x - x ^ 3 / 3) := by
    refine deriv_nonneg_mono (g := fun s => Real.arctan s - (s - s ^ 3 / 3))
      (g' := fun s => 1 / (1 + s ^ 2) - (1 - s ^ 2))
      (fun s _ => ?_) (fun s _ => ?_) (by simp) hx
    · have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 3) (1 - s ^ 2) s := by
        refine ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv
          (by norm_num)
      exact (Real.hasDerivAt_arctan s).sub h1
    · have heq : 1 / (1 + s ^ 2) - (1 - s ^ 2) = s ^ 4 / (1 + s ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
  linarith

private lemma arctan_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have h : 0 ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x := by
    refine deriv_nonneg_mono (g := fun s => s - s ^ 3 / 3 + s ^ 5 / 5 - Real.arctan s)
      (g' := fun s => 1 - s ^ 2 + s ^ 4 - 1 / (1 + s ^ 2))
      (fun s _ => ?_) (fun s _ => ?_) (by simp) hx
    · have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 3 + u ^ 5 / 5) (1 - s ^ 2 + s ^ 4) s := by
        refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).add
          ((hasDerivAt_pow 5 s).div_const 5)).congr_deriv (by norm_num)
      exact h1.sub (Real.hasDerivAt_arctan s)
    · have heq : 1 - s ^ 2 + s ^ 4 - 1 / (1 + s ^ 2) = s ^ 6 / (1 + s ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
  linarith

private lemma arctan_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  have h : 0 ≤ Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7) := by
    refine deriv_nonneg_mono
      (g := fun s => Real.arctan s - (s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7))
      (g' := fun s => 1 / (1 + s ^ 2) - (1 - s ^ 2 + s ^ 4 - s ^ 6))
      (fun s _ => ?_) (fun s _ => ?_) (by simp) hx
    · have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7)
          (1 - s ^ 2 + s ^ 4 - s ^ 6) s := by
        refine ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).add
          ((hasDerivAt_pow 5 s).div_const 5)).sub
          ((hasDerivAt_pow 7 s).div_const 7)).congr_deriv (by norm_num)
      exact (Real.hasDerivAt_arctan s).sub h1
    · have heq : 1 / (1 + s ^ 2) - (1 - s ^ 2 + s ^ 4 - s ^ 6) = s ^ 8 / (1 + s ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
  linarith

private lemma arctan_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  have h : 0 ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - Real.arctan x := by
    refine deriv_nonneg_mono
      (g := fun s => s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - Real.arctan s)
      (g' := fun s => 1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - 1 / (1 + s ^ 2))
      (fun s _ => ?_) (fun s _ => ?_) (by simp) hx
    · have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)
          (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8) s := by
        refine (((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).add
          ((hasDerivAt_pow 5 s).div_const 5)).sub ((hasDerivAt_pow 7 s).div_const 7)).add
          ((hasDerivAt_pow 9 s).div_const 9)).congr_deriv (by norm_num)
      exact h1.sub (Real.hasDerivAt_arctan s)
    · have heq :
          1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - 1 / (1 + s ^ 2) = s ^ 10 / (1 + s ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
  linarith

private lemma arctan_eq_pi_div_four_add {u : ℝ} (hu : -1 < u) :
    Real.arctan u = Real.pi / 4 + Real.arctan ((u - 1) / (u + 1)) := by
  let g : ℝ → ℝ := fun s => Real.arctan s - (Real.pi / 4 + Real.arctan ((s - 1) / (s + 1)))
  have hdg : ∀ s > (-1 : ℝ), HasDerivAt g 0 s := by
    intro s hs
    have hsp : s + 1 ≠ 0 := by linarith
    have hq : HasDerivAt (fun t : ℝ => (t - 1) / (t + 1)) (2 / (s + 1) ^ 2) s := by
      refine (((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℝ))).div
        ((hasDerivAt_id s).add (hasDerivAt_const s (1 : ℝ))) hsp).congr_deriv
        (by dsimp; ring)
    have ha : HasDerivAt (fun t : ℝ => Real.arctan ((t - 1) / (t + 1))) (1 / (1 + s ^ 2)) s :=
      hq.arctan.congr_deriv (by field_simp; ring)
    exact ((Real.hasDerivAt_arctan s).sub
      ((hasDerivAt_const s (Real.pi / 4)).add ha)).congr_deriv (by ring)
  have hconst : g u = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hdg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hdg s hs).deriv) hu (by norm_num : (1 : ℝ) ∈ Set.Ioi (-1))
  have hg1 : g 1 = 0 := by simp [g, Real.arctan_one]
  rw [hg1] at hconst
  dsimp only [g] at hconst
  linarith

private lemma pi_gt_three : (3 : ℝ) < Real.pi := by
  have h1 : (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
  have h2 : Real.sin (Real.pi / 6) < Real.pi / 6 :=
    Real.sin_lt (by linarith [Real.pi_pos])
  linarith

private lemma machin_pi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have ha_pos : 0 < Real.arctan (1 / 5) := by
    have := arctan_ge_taylor3 (x := (1 / 5 : ℝ)) (by norm_num)
    linarith
  have ha_lt : Real.arctan (1 / 5) < 1 / 5 := by
    have := arctan_le_taylor5 (x := (1 / 5 : ℝ)) (by norm_num)
    linarith
  have hpi_gt : (3 : ℝ) < Real.pi := pi_gt_three
  have htan1 : Real.tan (Real.arctan (1 / 5)) = 1 / 5 := Real.tan_arctan (1 / 5)
  have hdbl : ∀ x : ℝ, Real.cos x ≠ 0 → 1 - Real.tan x ^ 2 ≠ 0 →
      Real.tan (2 * x) = 2 * Real.tan x / (1 - Real.tan x ^ 2) := by
    intro x hcx htx
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul']
    have h1 : Real.sin x = Real.tan x * Real.cos x := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcx]
    rw [h1]
    have hcx2 : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcx
    field_simp [hcx, hcx2, htx]
  have htan2 : Real.tan (2 * Real.arctan (1 / 5)) = 5 / 12 := by
    rw [hdbl _ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne' (by rw [htan1]; norm_num),
      htan1]
    norm_num
  have htan4 : Real.tan (4 * Real.arctan (1 / 5)) = 120 / 119 := by
    rw [show 4 * Real.arctan (1 / 5) = 2 * (2 * Real.arctan (1 / 5)) by ring,
      hdbl _ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne' (by rw [htan2]; norm_num),
      htan2]
    norm_num
  have h4_eq : 4 * Real.arctan (1 / 5) = Real.arctan (120 / 119) := by
    symm
    rw [← htan4]
    exact Real.arctan_tan (by linarith) (by linarith)
  have hshift := arctan_eq_pi_div_four_add (u := (120 / 119 : ℝ)) (by norm_num)
  have hfrac : ((120 / 119 : ℝ) - 1) / ((120 / 119 : ℝ) + 1) = 1 / 239 := by norm_num
  rw [hfrac] at hshift
  linarith

private lemma pi_gt_3141592 : (3141592 / 1000000 : ℝ) < Real.pi := by
  have h239 := arctan_le_self (x := (1 / 239 : ℝ)) (by norm_num)
  -- Refine using 9th-order alternating remainder: arctan(1/5) >= sum_9 - (1/5)^11/11
  have h5_11 : (1 / 5 : ℝ) - (1 / 5) ^ 3 / 3 + (1 / 5) ^ 5 / 5 - (1 / 5) ^ 7 / 7 +
      (1 / 5) ^ 9 / 9 - (1 / 5) ^ 11 / 11 ≤ Real.arctan (1 / 5) := by
    have h : 0 ≤ Real.arctan (1 / 5) - ((1 / 5 : ℝ) - (1 / 5) ^ 3 / 3 + (1 / 5) ^ 5 / 5 -
        (1 / 5) ^ 7 / 7 + (1 / 5) ^ 9 / 9 - (1 / 5) ^ 11 / 11) := by
      refine deriv_nonneg_mono
        (g := fun s => Real.arctan s -
          (s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11))
        (g' := fun s => 1 / (1 + s ^ 2) - (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - s ^ 10))
        (fun s _ => ?_) (fun s _ => ?_) (by norm_num) (by norm_num)
      · have h1 : HasDerivAt
            (fun u : ℝ => u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)
            (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - s ^ 10) s := by
          refine ((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).add
            ((hasDerivAt_pow 5 s).div_const 5)).sub ((hasDerivAt_pow 7 s).div_const 7)).add
            ((hasDerivAt_pow 9 s).div_const 9)).sub
            ((hasDerivAt_pow 11 s).div_const 11)).congr_deriv (by norm_num)
        exact (Real.hasDerivAt_arctan s).sub h1
      · have heq : 1 / (1 + s ^ 2) - (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - s ^ 10) =
            s ^ 12 / (1 + s ^ 2) := by
          field_simp
          ring
        rw [heq]
        positivity
    linarith
  rw [machin_pi]
  linarith

private lemma pi_lt_3141593 : Real.pi < (3141593 / 1000000 : ℝ) := by
  have h5 := arctan_le_taylor9 (x := (1 / 5 : ℝ)) (by norm_num)
  have h239 := arctan_ge_taylor3 (x := (1 / 239 : ℝ)) (by norm_num)
  rw [machin_pi]
  linarith

/-! ## Section 3: Poisson Kernel Identities, Arc Antiderivatives, and Harmonicity -/

private lemma poissonDiskKernel_denom_pos {r : ℝ} (hr : |r| < 1) (ψ : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.cos ψ := by
  have h1 : (1 - |r|) ^ 2 ≤ 1 + r ^ 2 - 2 * r * Real.cos ψ := by
    have habs : r * Real.cos ψ ≤ |r| := by
      calc r * Real.cos ψ ≤ |r * Real.cos ψ| := le_abs_self _
        _ = |r| * |Real.cos ψ| := abs_mul r (Real.cos ψ)
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (abs_nonneg r)
        _ = |r| := mul_one _
    nlinarith [sq_abs r]
  have h2 : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

private lemma poissonDiskKernel_pos {r : ℝ} (hr : |r| < 1) (ψ : ℝ) :
    0 < poissonDiskKernel r ψ := by
  refine div_pos ?_ (poissonDiskKernel_denom_pos hr ψ)
  nlinarith [sq_abs r, abs_nonneg r]

private lemma poissonDiskKernel_even (r ψ : ℝ) :
    poissonDiskKernel r (-ψ) = poissonDiskKernel r ψ := by
  simp [poissonDiskKernel, Real.cos_neg]

private lemma poissonDiskKernel_periodic (r : ℝ) :
    Function.Periodic (poissonDiskKernel r) (2 * Real.pi) := fun ψ => by
  simp [poissonDiskKernel, Real.cos_add_two_pi]

private lemma poissonDiskKernel_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ : ℝ) :
    poissonDiskKernel r ψ ≤ (1 + r) / (1 - r) := by
  have hr : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  rw [poissonDiskKernel, div_le_div_iff₀ (poissonDiskKernel_denom_pos hr ψ) (by linarith)]
  nlinarith [Real.cos_le_one ψ, mul_nonneg hr0 (show 0 ≤ 1 - Real.cos ψ by
    linarith [Real.cos_le_one ψ])]

private lemma poissonDiskKernel_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ : ℝ) :
    (1 - r) / (1 + r) ≤ poissonDiskKernel r ψ := by
  rw [poissonDiskKernel, div_le_div_iff₀ (by linarith)
    (poissonDiskKernel_denom_pos (by rw [abs_of_nonneg hr0]; exact hr1) ψ)]
  nlinarith [Real.neg_one_le_cos ψ, mul_nonneg (show 0 ≤ r * (1 - r) by nlinarith)
    (show 0 ≤ 1 + Real.cos ψ by linarith [Real.neg_one_le_cos ψ])]

private lemma poissonDiskKernel_continuous {r : ℝ} (hr : |r| < 1) :
    Continuous (poissonDiskKernel r) := by
  unfold poissonDiskKernel
  exact continuous_const.div
    (continuous_const.add (continuous_const) |>.sub (continuous_const.mul Real.continuous_cos))
    (fun ψ => (poissonDiskKernel_denom_pos hr ψ).ne')

/-- The holomorphic Herglotz kernel `(exp(i φ) + w) / (exp(i φ) - w)` on the open unit disc. -/
private noncomputable def herglotz (φ : ℝ) (w : ℂ) : ℂ :=
  (Complex.exp ((φ : ℂ) * Complex.I) + w) / (Complex.exp ((φ : ℂ) * Complex.I) - w)

private lemma exp_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) - w ≠ 0 := by
  intro h
  have : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = ‖w‖ := by rw [sub_eq_zero.1 h]
  rw [norm_exp_iθ] at this
  linarith

private lemma re_herglotz_eq_norm (φ : ℝ) {w : ℂ} (_hw : ‖w‖ < 1) :
    (herglotz φ w).re = (1 - ‖w‖ ^ 2) / ‖Complex.exp ((φ : ℂ) * Complex.I) - w‖ ^ 2 := by
  set ζ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hζ : Complex.normSq ζ = 1 := by
    rw [← Complex.sq_norm, norm_exp_iθ, one_pow]
  have hnum : (ζ + w).re * (ζ - w).re + (ζ + w).im * (ζ - w).im =
      Complex.normSq ζ - Complex.normSq w := by
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.normSq_apply]
    ring
  rw [herglotz, Complex.div_re, ← add_div, hnum, hζ,
    ← Complex.sq_norm w, ← Complex.sq_norm (ζ - w)]

private lemma re_herglotz_polar (φ r θ : ℝ) (hr : |r| < 1) :
    (herglotz φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
      poissonDiskKernel r (θ - φ) := by
  have hw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    simpa [norm_mul, norm_exp_iθ] using hr
  rw [re_herglotz_eq_norm φ hw, poissonDiskKernel]
  have hnw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_iθ, mul_one, sq_abs]
  have hnd : ‖Complex.exp ((φ : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos (θ - φ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    rw [Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [hnw, hnd]

private lemma hasDerivAt_poissonArcAntideriv {r : ℝ} (hr : |r| < 1) {ψ : ℝ}
    (hψ1 : -Real.pi < ψ) (hψ2 : ψ < Real.pi) :
    HasDerivAt (fun t => 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (t / 2)))
      (poissonDiskKernel r ψ) ψ := by
  have h1r : (1 : ℝ) - r ≠ 0 := by
    have := (abs_lt.1 hr).2
    linarith
  have hc : Real.cos (ψ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have ht : HasDerivAt (Real.tan ∘ fun t : ℝ => t / 2)
      ((1 / Real.cos (ψ / 2) ^ 2) * (1 / 2)) ψ :=
    (Real.hasDerivAt_tan hc).comp ψ ((hasDerivAt_id' ψ).div_const 2)
  have hm : HasDerivAt (fun t : ℝ => ((1 + r) / (1 - r)) * Real.tan (t / 2))
      (((1 + r) / (1 - r)) * ((1 / Real.cos (ψ / 2) ^ 2) * (1 / 2))) ψ :=
    ht.const_mul ((1 + r) / (1 - r))
  have ha := (hm.arctan).const_mul 2
  refine ha.congr_deriv ?_
  rw [poissonDiskKernel, Real.tan_eq_sin_div_cos]
  have hcos : Real.cos ψ = Real.cos (ψ / 2) ^ 2 - Real.sin (ψ / 2) ^ 2 := by
    conv_lhs => rw [show ψ = 2 * (ψ / 2) by ring]
    exact Real.cos_two_mul' (ψ / 2)
  have hsc : Real.cos (ψ / 2) ^ 2 + Real.sin (ψ / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
  have hden : 0 < 1 + r ^ 2 - 2 * r * Real.cos ψ := poissonDiskKernel_denom_pos hr ψ
  have hden' : (1 - r) ^ 2 * Real.cos (ψ / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (ψ / 2) ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos ψ := by
    rw [hcos]
    linear_combination (1 + r ^ 2) * hsc
  have hne2 : (1 - r) ^ 2 * Real.cos (ψ / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (ψ / 2) ^ 2 ≠ 0 := by
    rw [hden']
    exact hden.ne'
  field_simp [h1r, hc, hden.ne']
  rw [← hden']
  ring

private lemma integral_poissonDiskKernel_arc {r : ℝ} (hr : |r| < 1) {a b : ℝ}
    (ha : -Real.pi < a) (hab : a ≤ b) (hb : b < Real.pi) :
    (∫ ψ in a..b, poissonDiskKernel r ψ) =
      2 * (Real.arctan (((1 + r) / (1 - r)) * Real.tan (b / 2)) -
        Real.arctan (((1 + r) / (1 - r)) * Real.tan (a / 2))) := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (s / 2)))
        (poissonDiskKernel r t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_poissonArcAntideriv hr (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hb)
  have hi : IntervalIntegrable (poissonDiskKernel r) MeasureTheory.volume a b :=
    (poissonDiskKernel_continuous hr).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

private lemma integral_poissonDiskKernel_sub {r : ℝ} (_hr : |r| < 1) (θ a b : ℝ) :
    (∫ φ in a..b, poissonDiskKernel r (θ - φ)) =
      ∫ ψ in (θ - b)..(θ - a), poissonDiskKernel r ψ := by
  have := intervalIntegral.integral_comp_sub_left (fun ψ => poissonDiskKernel r ψ) θ (a := a)
    (b := b)
  exact this

private lemma integral_poissonDiskKernel_two_pi {r : ℝ} (hr : |r| < 1) :
    (∫ ψ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r ψ) = 2 * Real.pi := by
  have hper : Function.Periodic (poissonDiskKernel r) (2 * Real.pi) :=
    poissonDiskKernel_periodic r
  have hshift : (∫ ψ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r ψ) =
      ∫ ψ in (-Real.pi)..Real.pi, poissonDiskKernel r ψ := by
    have := hper.intervalIntegral_add_eq 0 (-Real.pi)
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using this
  rw [hshift]
  have h1r : 0 < (1 + r) / (1 - r) := by
    have h := abs_lt.1 hr
    exact div_pos (by linarith) (by linarith)
  have hlim : Filter.Tendsto
      (fun δ : ℝ => ∫ ψ in (-Real.pi + δ)..(Real.pi - δ), poissonDiskKernel r ψ)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2)))
      (nhds (∫ ψ in (-Real.pi)..Real.pi, poissonDiskKernel r ψ)) := by
    have hc : Continuous (fun p : ℝ × ℝ => ∫ ψ in p.1..p.2, poissonDiskKernel r ψ) := by
      have h1 : Continuous (fun x : ℝ => ∫ ψ in (0 : ℝ)..x, poissonDiskKernel r ψ) :=
        intervalIntegral.continuous_primitive
          (fun a b => (poissonDiskKernel_continuous hr).intervalIntegrable a b) 0
      have heq : (fun p : ℝ × ℝ => ∫ ψ in p.1..p.2, poissonDiskKernel r ψ) =
          fun p : ℝ × ℝ => (∫ ψ in (0 : ℝ)..p.2, poissonDiskKernel r ψ) -
            (∫ ψ in (0 : ℝ)..p.1, poissonDiskKernel r ψ) := by
        ext ⟨a, b⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((poissonDiskKernel_continuous hr).intervalIntegrable (μ := MeasureTheory.volume) 0 a)
          ((poissonDiskKernel_continuous hr).intervalIntegrable (μ := MeasureTheory.volume) a b)
        linarith
      rw [heq]
      exact (h1.comp continuous_snd).sub (h1.comp continuous_fst)
    have hp : Filter.Tendsto (fun δ : ℝ => (-Real.pi + δ, Real.pi - δ))
        (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds (-Real.pi, Real.pi)) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hcp : Continuous (fun δ : ℝ => (-Real.pi + δ, Real.pi - δ)) := by fun_prop
      simpa using hcp.tendsto 0
    exact (hc.tendsto (-Real.pi, Real.pi)).comp hp
  have hlim2 : Filter.Tendsto
      (fun δ : ℝ => ∫ ψ in (-Real.pi + δ)..(Real.pi - δ), poissonDiskKernel r ψ)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds (2 * Real.pi)) := by
    have hev : (fun δ : ℝ => ∫ ψ in (-Real.pi + δ)..(Real.pi - δ), poissonDiskKernel r ψ)
        =ᶠ[nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))]
        fun δ : ℝ => 4 * Real.arctan (((1 + r) / (1 - r)) * Real.tan ((Real.pi - δ) / 2)) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [integral_poissonDiskKernel_arc hr (by linarith [hδ.1])
        (by linarith [hδ.2, Real.pi_pos]) (by linarith [hδ.1]),
        show (-Real.pi + δ) / 2 = -((Real.pi - δ) / 2) by ring,
        Real.tan_neg, mul_neg, Real.arctan_neg]
      ring
    refine Filter.Tendsto.congr' hev.symm ?_
    have hev2 : (fun δ : ℝ =>
          4 * Real.arctan (((1 + r) / (1 - r)) * Real.tan ((Real.pi - δ) / 2)))
        =ᶠ[nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))]
        fun δ : ℝ => 4 * (Real.pi / 2 -
          Real.arctan ((((1 + r) / (1 - r))⁻¹) * Real.tan (δ / 2))) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have htd : 0 < Real.tan (δ / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hδ.1]) (by linarith [hδ.2, Real.pi_pos])
      have hcot : Real.tan ((Real.pi - δ) / 2) = (Real.tan (δ / 2))⁻¹ := by
        rw [show (Real.pi - δ) / 2 = Real.pi / 2 - δ / 2 by ring, Real.tan_pi_div_two_sub]
      rw [hcot]
      have hinv := Real.arctan_inv_of_pos (mul_pos (inv_pos.2 h1r) htd)
      rw [mul_inv, inv_inv] at hinv
      rw [hinv]
    refine Filter.Tendsto.congr' hev2.symm ?_
    have hc : ContinuousAt (fun δ : ℝ =>
        4 * (Real.pi / 2 - Real.arctan ((((1 + r) / (1 - r))⁻¹) * Real.tan (δ / 2)))) 0 := by
      have ht : ContinuousAt (fun δ : ℝ => Real.tan (δ / 2)) 0 :=
        (Real.continuousAt_tan.2 (by simp)).comp (continuous_id.div_const 2).continuousAt
      exact continuousAt_const.mul (continuousAt_const.sub
        (Real.continuous_arctan.continuousAt.comp (continuousAt_const.mul ht)))
    have h0 : 4 * (Real.pi / 2 - Real.arctan (((1 + r) / (1 - r))⁻¹ * Real.tan ((0 : ℝ) / 2))) =
        2 * Real.pi := by
      simp
      ring
    simpa only [h0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 (Real.pi / 2)))
  have hnt : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (Real.pi / 2))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hcl : closure (Set.Ioo (0 : ℝ) (Real.pi / 2)) = Set.Icc 0 (Real.pi / 2) :=
      closure_Ioo (by linarith [Real.pi_pos])
    rw [hcl]
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  exact tendsto_nhds_unique hlim hlim2

/-- Closed-form holomorphic lift of the Poisson integral of an arc indicator `1_{[a, b]}` on the
open unit disc `ball 0 1`: `((b - a) - 2 i (Log(1 - w e^{-ib}) - Log(1 - w e^{-ia}))) / (2π)`. -/
private noncomputable def holomorphicArc (a b : ℝ) (w : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (((b - a : ℝ) : ℂ) - 2 * Complex.I *
      (Complex.log (1 - w * Complex.exp (-(b : ℂ) * Complex.I)) -
        Complex.log (1 - w * Complex.exp (-(a : ℂ) * Complex.I))))

private lemma one_sub_mul_exp_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) (φ : ℝ) :
    1 - w * Complex.exp (-(φ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have hn : ‖w * Complex.exp (-(φ : ℂ) * Complex.I)‖ < 1 := by
    have he : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by simp
    rw [norm_mul, he, norm_exp_iθ, mul_one]
    exact hw
  have hre : (w * Complex.exp (-(φ : ℂ) * Complex.I)).re ≤
      ‖w * Complex.exp (-(φ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma holomorphicArc_eq_integral (a b : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    holomorphicArc a b w =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in a..b, herglotz φ w := by
  let Φ : ℝ → ℂ := fun φ =>
    (φ : ℂ) - 2 * Complex.I * Complex.log (1 - w * Complex.exp (-(φ : ℂ) * Complex.I))
  have hd : ∀ φ ∈ Set.uIcc a b, HasDerivAt Φ (herglotz φ w) φ := by
    intro φ _
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I))
        (-Complex.I * Complex.exp (-(φ : ℂ) * Complex.I)) φ := by
      have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ) * Complex.I) (-Complex.I) φ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := φ)).neg).mul_const Complex.I
      refine (h1.cexp).congr_deriv (by norm_num; ring)
    have hsub : HasDerivAt (fun t : ℝ => 1 - w * Complex.exp (-(t : ℂ) * Complex.I))
        (Complex.I * w * Complex.exp (-(φ : ℂ) * Complex.I)) φ := by
      refine ((hasDerivAt_const φ (1 : ℂ)).sub (hexp.const_mul w)).congr_deriv (by norm_num; ring)
    have hlog := hsub.clog_real (one_sub_mul_exp_mem_slitPlane hw φ)
    have htot := (Complex.ofRealCLM.hasDerivAt (x := φ)).sub (hlog.const_mul (2 * Complex.I))
    refine htot.congr_deriv ?_
    have hslit : 1 - w * Complex.exp (-(φ : ℂ) * Complex.I) ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_mul_exp_mem_slitPlane hw φ)
    have hne : Complex.exp ((φ : ℂ) * Complex.I) - w ≠ 0 := exp_sub_ne_zero hw φ
    have hexp_mul : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    change (1 : ℂ) - 2 * Complex.I *
        (Complex.I * w * Complex.exp (-(φ : ℂ) * Complex.I) /
          (1 - w * Complex.exp (-(φ : ℂ) * Complex.I))) =
      (Complex.exp ((φ : ℂ) * Complex.I) + w) / (Complex.exp ((φ : ℂ) * Complex.I) - w)
    have h1 : (1 : ℂ) - 2 * Complex.I *
        (Complex.I * w * Complex.exp (-(φ : ℂ) * Complex.I) /
          (1 - w * Complex.exp (-(φ : ℂ) * Complex.I))) =
        (1 + w * Complex.exp (-(φ : ℂ) * Complex.I)) /
          (1 - w * Complex.exp (-(φ : ℂ) * Complex.I)) := by
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [mul_div_assoc', eq_div_iff hslit, sub_mul, one_mul, div_mul_cancel₀ _ hslit]
      linear_combination -2 * w * Complex.exp (-(φ : ℂ) * Complex.I) * hII
    rw [h1, div_eq_div_iff hslit hne]
    linear_combination 2 * w * hexp_mul
  have hcont : Continuous (fun φ : ℝ => herglotz φ w) := by
    refine Continuous.div ?_ ?_ (fun φ => exp_sub_ne_zero hw φ)
    · exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
    · exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
  unfold holomorphicArc
  congr 1
  simp only [Φ, Complex.ofReal_sub]
  ring

private lemma re_holomorphicArc_eq_integral (a b : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    (holomorphicArc a b w).re =
      (2 * Real.pi)⁻¹ * ∫ φ in a..b, (herglotz φ w).re := by
  rw [holomorphicArc_eq_integral a b hw]
  have hcont : Continuous (fun φ : ℝ => herglotz φ w) := by
    refine Continuous.div
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      (fun φ => exp_sub_ne_zero hw φ)
  have hmul : (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in a..b, herglotz φ w).re =
      (2 * Real.pi)⁻¹ * (∫ φ in a..b, herglotz φ w).re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hmul]
  congr 1
  exact (Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)).symm

private lemma differentiableOn_holomorphicArc (a b : ℝ) :
    DifferentiableOn ℂ (holomorphicArc a b) (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hlog : ∀ φ : ℝ, DifferentiableAt ℂ
      (fun z : ℂ => Complex.log (1 - z * Complex.exp (-(φ : ℂ) * Complex.I))) w := fun φ =>
    ((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.mul (differentiableAt_const _))).clog
      (one_sub_mul_exp_mem_slitPlane hw φ)
  exact ((differentiableAt_const _).mul
    ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((hlog b).sub (hlog a))))).differentiableWithinAt

private lemma contDiffOn_holomorphicArc (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (holomorphicArc a b) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_holomorphicArc a b).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ

private lemma differentiableOn_herglotz (φ : ℝ) :
    DifferentiableOn ℂ (herglotz φ) (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact ((differentiableAt_const _).add differentiableAt_id |>.div
    ((differentiableAt_const _).sub differentiableAt_id)
    (exp_sub_ne_zero hw φ)).differentiableWithinAt

private lemma contDiffOn_herglotz (φ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (herglotz φ) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_herglotz φ).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ

/-- Cauchy mean-value theorem for the real part of any holomorphic function on an open set. -/
private lemma circleAverage_re_of_differentiableOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : DifferentiableOn ℂ F U) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall z r ⊆ U) :
    Real.circleAverage (fun w => (F w).re) z r = (F z).re := by
  have hdc : DiffContOnCl ℂ F (Metric.ball z r) := by
    refine ⟨hF.mono (Metric.ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball z hr.ne']
    exact hF.continuousOn.mono hsub
  have hcauchy : Real.circleAverage F z r = F z := by
    have hci := hdc.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
    rw [Real.circleAverage_def, circleIntegral] at *
    have heq : (∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap z r) θ • ((circleMap z r θ - z)⁻¹ • F (circleMap z r θ))) =
        Complex.I • ∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap z r θ) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [deriv_circleMap]
      have hne : circleMap z r θ - z ≠ 0 := by
        simp [circleMap, hr.ne', Complex.exp_ne_zero]
      have hsub_eq : circleMap 0 r θ = circleMap z r θ - z := by simp [circleMap]
      simp only [smul_eq_mul, hsub_eq]
      field_simp [hne]
    rw [heq] at hci
    have hci2 : (∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap z r θ)) =
        ((2 * Real.pi : ℝ) : ℂ) * F z := by
      have h1 : Complex.I * (∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap z r θ)) =
          Complex.I * (((2 * Real.pi : ℝ) : ℂ) * F z) := by
        calc Complex.I * (∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap z r θ))
            = Complex.I • ∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap z r θ) := rfl
          _ = ((2 * (Real.pi : ℂ) * Complex.I) • F z) := by simpa using hci
          _ = Complex.I * (((2 * Real.pi : ℝ) : ℂ) * F z) := by
              simp only [smul_eq_mul]; push_cast; ring
      exact mul_left_cancel₀ Complex.I_ne_zero h1
    rw [hci2]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc (2 * Real.pi)⁻¹ • (((2 * Real.pi : ℝ) : ℂ) * F z)
        = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * F z) := by
          rw [Complex.real_smul]
      _ = F z := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpi, Complex.ofReal_one, one_mul]
  have hciF : CircleIntegrable F z r :=
    (hF.continuousOn.mono (Metric.sphere_subset_closedBall.trans
      (by simpa [abs_of_pos hr] using hsub))).circleIntegrable'
  have hcomm : Complex.reCLM (Real.circleAverage F z r) =
      Real.circleAverage (Complex.reCLM ∘ F) z r :=
    (Complex.reCLM.circleAverage_comp_comm hciF).symm
  rw [hcauchy] at hcomm
  exact hcomm.symm

/-! ## Section 4: Smooth Convex Truncation and Logarithmic Subharmonicity -/

/-- Smooth convex nondecreasing truncation `t ↦ ∫_0^t expNegInvGlue (s / δ) ds`, vanishing on
`(-∞, 0]`, `C^∞` on `ℝ`, and approximating `max 0 t` uniformly as `δ → 0⁺`. -/
private noncomputable def smoothPos (δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, expNegInvGlue (s / δ)

private lemma expNegInvGlue_lt_one (x : ℝ) : expNegInvGlue x < 1 := by
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    norm_num
  · have hpos : 0 < x := lt_of_not_ge hx
    simp only [expNegInvGlue, if_neg hx, Real.exp_lt_one_iff]
    linarith [inv_pos.2 hpos]

private lemma smoothPos_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) : smoothPos δ t = 0 := by
  rw [smoothPos, intervalIntegral.integral_symm]
  have hzero : ∫ s in t..(0 : ℝ), expNegInvGlue (s / δ) = ∫ _ in t..(0 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    exact expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 hδ.le)
  rw [hzero, intervalIntegral.integral_zero, neg_zero]

private lemma smoothPos_pos_of_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 < smoothPos δ t := by
  have hcont : Continuous (fun s : ℝ => expNegInvGlue (s / δ)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.div_const δ)
  exact intervalIntegral.integral_pos ht hcont.continuousOn
    (fun s _ => expNegInvGlue.nonneg (s / δ))
    ⟨t / 2, ⟨by linarith, by linarith⟩, expNegInvGlue.pos_of_pos (div_pos (by linarith) hδ)⟩

private lemma smoothPos_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ smoothPos δ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothPos_of_nonpos hδ ht]
  · exact (smoothPos_pos_of_pos hδ ht).le

private lemma smoothPos_le_max {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : smoothPos δ t ≤ max 0 t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothPos_of_nonpos hδ ht, max_eq_left ht]
  · rw [max_eq_right ht.le, smoothPos]
    have hcont : Continuous (fun s : ℝ => expNegInvGlue (s / δ)) :=
      (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.div_const δ)
    calc (∫ s in (0 : ℝ)..t, expNegInvGlue (s / δ))
        ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht.le (hcont.intervalIntegrable 0 t)
            intervalIntegrable_const (fun s _ => (expNegInvGlue_lt_one (s / δ)).le)
      _ = t := by simp

private lemma smoothPos_ge_sub {η t : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (1 - η) * (t - η) ≤ smoothPos (η ^ 2) t := by
  rcases le_or_gt t η with hle | hgt
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans
      (smoothPos_nonneg (sq_pos_of_pos hη) t)
  · have hcont : Continuous (fun s : ℝ => expNegInvGlue (s / η ^ 2)) :=
      (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.div_const (η ^ 2))
    rw [smoothPos, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 η) (hcont.intervalIntegrable η t)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..η, expNegInvGlue (s / η ^ 2) :=
      intervalIntegral.integral_nonneg hη.le (fun s _ => expNegInvGlue.nonneg _)
    have h2 : (1 - η) * (t - η) ≤ ∫ s in η..t, expNegInvGlue (s / η ^ 2) := by
      calc (1 - η) * (t - η)
          = ∫ _ in η..t, (1 - η) := by simp; ring
        _ ≤ ∫ s in η..t, expNegInvGlue (s / η ^ 2) := by
            refine intervalIntegral.integral_mono_on hgt.le intervalIntegrable_const
              (hcont.intervalIntegrable η t) fun s hs => ?_
            have hge : 1 / η ≤ s / η ^ 2 := by
              rw [div_le_div_iff₀ hη (sq_pos_of_pos hη)]
              nlinarith [hs.1]
            have hmono := expNegInvGlue.monotone hge
            have hval : expNegInvGlue (1 / η) = Real.exp (-η) := by
              simp [expNegInvGlue, not_le.2 hη]
            have hexp : 1 - η ≤ Real.exp (-η) := by
              linarith [Real.add_one_le_exp (-η)]
            linarith
    linarith

private lemma hasDerivAt_smoothPos (δ t : ℝ) :
    HasDerivAt (smoothPos δ) (expNegInvGlue (t / δ)) t := by
  have hcont : Continuous (fun s : ℝ => expNegInvGlue (s / δ)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.div_const δ)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hcont.continuousAt

private lemma contDiff_smoothPos (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothPos δ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothPos δ t).differentiableAt, ?_⟩
  have hdeq : deriv (smoothPos δ) = fun t => expNegInvGlue (t / δ) :=
    funext fun t => (hasDerivAt_smoothPos δ t).deriv
  rw [hdeq]
  exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.div_const δ)

private lemma smoothPos_supporting_line {δ : ℝ} (hδ : 0 < δ) (t s : ℝ) :
    smoothPos δ t + expNegInvGlue (t / δ) * (s - t) ≤ smoothPos δ s := by
  have hcont : Continuous (fun u : ℝ => expNegInvGlue (u / δ)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.div_const δ)
  have hdiff : smoothPos δ s - smoothPos δ t = ∫ u in t..s, expNegInvGlue (u / δ) := by
    rw [smoothPos, smoothPos]
    exact sub_eq_iff_eq_add'.2 (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t s)).symm
  have hmono : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ → expNegInvGlue (u₁ / δ) ≤ expNegInvGlue (u₂ / δ) :=
    fun u₁ u₂ hu => expNegInvGlue.monotone (div_le_div_of_nonneg_right hu hδ.le)
  rcases le_total t s with hts | hst
  · have hge : expNegInvGlue (t / δ) * (s - t) ≤ ∫ u in t..s, expNegInvGlue (u / δ) := by
      calc expNegInvGlue (t / δ) * (s - t)
          = ∫ _ in t..s, expNegInvGlue (t / δ) := by simp [mul_comm]
        _ ≤ ∫ u in t..s, expNegInvGlue (u / δ) :=
            intervalIntegral.integral_mono_on hts intervalIntegrable_const
              (hcont.intervalIntegrable t s) (fun u hu => hmono t u hu.1)
    linarith
  · have hle : ∫ u in s..t, expNegInvGlue (u / δ) ≤ expNegInvGlue (t / δ) * (t - s) := by
      calc (∫ u in s..t, expNegInvGlue (u / δ))
          ≤ ∫ _ in s..t, expNegInvGlue (t / δ) :=
            intervalIntegral.integral_mono_on hst (hcont.intervalIntegrable s t)
              intervalIntegrable_const (fun u hu => hmono u t hu.2)
        _ = expNegInvGlue (t / δ) * (t - s) := by simp [mul_comm]
    rw [intervalIntegral.integral_symm] at hdiff
    linarith

private lemma smoothPos_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (smoothPos δ) := fun t s hts => by
  have h := smoothPos_supporting_line hδ t s
  have hnn : 0 ≤ expNegInvGlue (t / δ) * (s - t) :=
    mul_nonneg (expNegInvGlue.nonneg _) (sub_nonneg.2 hts)
  linarith

private lemma circleIntegrable_log_norm (z : ℂ) {r : ℝ} (_hr : 0 < r) :
    CircleIntegrable (fun w : ℂ => Real.log ‖w‖) z r := by
  simpa using circleIntegrable_log_norm_sub_const (a := (0 : ℂ)) (c := z) r

private lemma log_norm_le_circleAverage {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    Real.log ‖z‖ ≤ Real.circleAverage (fun w : ℂ => Real.log ‖w‖) z r := by
  have heq := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    (a := (0 : ℂ)) (c := z) hr.ne'
  simp only [sub_zero] at heq
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hlog : Real.log |r⁻¹ * ‖z‖| = Real.log ‖z‖ - Real.log r := by
    rw [abs_of_pos (by positivity), Real.log_mul (inv_ne_zero hr.ne') hpos.ne', Real.log_inv]
    ring
  have hle : Real.log |r⁻¹ * ‖z‖| ≤ (r⁻¹ * ‖z‖).posLog := by
    rw [Real.posLog_def, abs_of_pos (by positivity)]
    exact le_max_right (0 : ℝ) _
  rw [heq]
  linarith

/-- Master smoothness and subharmonicity lemma for `z ↦ smoothPos δ (u z + η * log ‖z‖)` whenever
`u` is the real part of a holomorphic function on `ball 0 R` that is bounded above on a sub-disc. -/
private lemma smoothPos_add_log_subharmonic {F : ℂ → ℂ} {R δ η : ℝ}
    (hR : 1 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hFd : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R))
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Metric.ball (0 : ℂ) R)) :
    let R' : ℝ := (1 + R) / 2
    let f : ℂ → ℝ := fun z =>
      if z = 0 then 0 else smoothPos δ ((F z).re + η * Real.log ‖z‖)
    1 < R' ∧ ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball (0 : ℂ) R') ∧
      SubharmonicOn f (Metric.ball (0 : ℂ) R') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R', 0 ≤ f z) ∧ f 0 = 0 := by
  intro R' f
  have hR'1 : 1 < R' := by dsimp [R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  have hR'pos : 0 < R' := by linarith
  have hsubR : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hR'R
  -- Upper bound M on (F z).re over closedBall 0 R' gives an open disc ball 0 r₀ where f = 0.
  have hcont_u : ContinuousOn (fun z => (F z).re) (Metric.closedBall (0 : ℂ) R') :=
    (Complex.continuous_re.comp_continuousOn hFc.continuousOn).mono hsubR
  obtain ⟨zM, _, hzM⟩ := isCompact_closedBall (0 : ℂ) R' |>.exists_isMaxOn
    (Metric.nonempty_closedBall.2 hR'pos.le) hcont_u
  set M : ℝ := max 1 ((F zM).re)
  have hM_ge : ∀ z ∈ Metric.closedBall (0 : ℂ) R', (F z).re ≤ M := fun z hz =>
    (hzM hz).trans (le_max_right 1 _)
  set r₀ : ℝ := min (R' / 2) (Real.exp (-(M + 1) / η))
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (Real.exp_pos _)
  have hf_zero_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₀, f z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [f, hz0]
    · simp only [f, if_neg hz0]
      refine smoothPos_of_nonpos hδ ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hzR' : z ∈ Metric.closedBall (0 : ℂ) R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hz.trans_le (min_le_left _ _)).le.trans (by linarith)
      have hlt : ‖z‖ < Real.exp (-(M + 1) / η) := hz.trans_le (min_le_right _ _)
      have hlog : Real.log ‖z‖ < -(M + 1) / η :=
        (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 hlt
      have hmul : η * Real.log ‖z‖ < -(M + 1) := by
        have := (lt_div_iff₀' hη).1 hlog
        linarith
      linarith [hM_ge z hzR']
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball (0 : ℂ) R') := by
    intro z hz
    by_cases hz0 : z = 0
    · have hzero_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℂ => (0 : ℝ)) z := contDiffAt_const
      have heq : f =ᶠ[nhds z] fun _ : ℂ => (0 : ℝ) := by
        rw [hz0]
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_pos] with w hw
        exact hf_zero_ball w hw
      exact (hzero_at.congr_of_eventuallyEq heq).contDiffWithinAt
    · have hu_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (F w).re) z :=
        Complex.reCLM.contDiff.contDiffAt.comp z
          (hFc.contDiffAt (Metric.isOpen_ball.mem_nhds
            (hsubR (Metric.ball_subset_closedBall hz))))
      have hlog_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Real.log ‖w‖) z := by
        have hns : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖ ^ 2) z := by
          have heq : (fun w : ℂ => ‖w‖ ^ 2) =
              fun w : ℂ => (Complex.reCLM w) ^ 2 + (Complex.imCLM w) ^ 2 := by
            ext w
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp [sq]
          rw [heq]
          exact (Complex.reCLM.contDiff.contDiffAt.pow 2).add
            (Complex.imCLM.contDiff.contDiffAt.pow 2)
        have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2)) z :=
          contDiffAt_const.mul (hns.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0)))
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [compl_singleton_mem_nhds hz0] with w hw
        rw [Real.log_pow]
        push_cast
        ring
      have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (F w).re + η * Real.log ‖w‖) z :=
        hu_at.add (contDiffAt_const.mul hlog_at)
      have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
          ((smoothPos δ) ∘ fun w : ℂ => (F w).re + η * Real.log ‖w‖) z :=
        ((contDiff_smoothPos δ).contDiffAt (x := (F z).re + η * Real.log ‖z‖)).comp z hinner
      have heq : f =ᶠ[nhds z] fun w : ℂ => smoothPos δ ((F w).re + η * Real.log ‖w‖) := by
        filter_upwards [compl_singleton_mem_nhds hz0] with w hw
        have hw0 : w ≠ 0 := hw
        simp [f, hw0]
      exact (hcomp.congr_of_eventuallyEq heq).contDiffWithinAt
  have hnonneg : ∀ z ∈ Metric.ball (0 : ℂ) R', 0 ≤ f z := by
    intro z _
    by_cases hz0 : z = 0
    · simp [f, hz0]
    · simp only [f, if_neg hz0]
      exact smoothPos_nonneg hδ _
  have hsubh : SubharmonicOn f (Metric.ball (0 : ℂ) R') := by
    refine ⟨Metric.isOpen_ball, hsmooth.continuousOn.upperSemicontinuousOn, ?_⟩
    intro z hz r hr hcb
    by_cases hz0 : z = 0
    · simp only [f, if_pos hz0]
      exact Real.circleAverage_nonneg_of_nonneg fun w hw =>
        hnonneg w (hcb (Metric.sphere_subset_closedBall (by simpa [abs_of_pos hr] using hw)))
    · simp only [f, if_neg hz0]
      set g : ℂ → ℝ := fun w => (F w).re + η * Real.log ‖w‖
      have hcbR : Metric.closedBall z r ⊆ Metric.ball (0 : ℂ) R :=
        hcb.trans (Metric.ball_subset_closedBall.trans hsubR)
      have hci_u : CircleIntegrable (fun w => (F w).re) z r :=
        ((Complex.continuous_re.comp_continuousOn hFc.continuousOn).mono
          (Metric.sphere_subset_closedBall.trans
            (by simpa [abs_of_pos hr] using hcbR))).circleIntegrable'
      have hci_l : CircleIntegrable (fun w : ℂ => Real.log ‖w‖) z r :=
        circleIntegrable_log_norm z hr
      have hci_g : CircleIntegrable g z r := hci_u.add (hci_l.const_mul η)
      have hci_f : CircleIntegrable f z r :=
        (hsmooth.continuousOn.mono
          (Metric.sphere_subset_closedBall.trans
            (by simpa [abs_of_pos hr] using hcb))).circleIntegrable'
      have hmean_g : g z ≤ Real.circleAverage g z r := by
        have hadd : Real.circleAverage g z r =
            Real.circleAverage (fun w => (F w).re) z r +
              η * Real.circleAverage (fun w : ℂ => Real.log ‖w‖) z r := by
          have hci_ηl : CircleIntegrable (fun w : ℂ => η * Real.log ‖w‖) z r := hci_l.smul η
          have h1 := Real.circleAverage_add hci_u hci_ηl
          have h2 : Real.circleAverage (fun w : ℂ => η * Real.log ‖w‖) z r =
              η * Real.circleAverage (fun w : ℂ => Real.log ‖w‖) z r :=
            by simp only [← smul_eq_mul, Real.circleAverage_fun_smul]
          simpa only [g, Pi.add_def, h2] using h1
        rw [hadd, circleAverage_re_of_differentiableOn hFd hr hcbR]
        have hll := log_norm_le_circleAverage hz0 hr
        dsimp [g]
        nlinarith
      set t : ℝ := Real.circleAverage g z r
      have hmono_t : smoothPos δ (g z) ≤ smoothPos δ t := smoothPos_mono hδ hmean_g
      set slope : ℝ := expNegInvGlue (t / δ)
      have hlin : ∀ w ∈ Metric.sphere z |r|, w ≠ 0 →
          smoothPos δ t + slope * (g w - t) ≤ f w := by
        intro w _ hw0
        simp only [f, if_neg hw0]
        exact smoothPos_supporting_line hδ t (g w)
      have hci_lhs : CircleIntegrable (fun w => smoothPos δ t + slope * (g w - t)) z r :=
        (circleIntegrable_const _ z r).add ((hci_g.sub (circleIntegrable_const t z r)).smul slope)
      have hae_le : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          smoothPos δ t + slope * (g (circleMap z r θ) - t) ≤ f (circleMap z r θ) := by
        by_cases h0s : (0 : ℂ) ∈ Metric.sphere z |r|
        · have hcnt : ({θ : ℝ | circleMap z r θ = 0}).Countable := by
            have hsub : {θ : ℝ | circleMap z r θ = 0} ⊆
                {θ : ℝ | Complex.exp ((θ : ℂ) * Complex.I) = -(z / (r : ℂ))} := by
              intro θ hθ
              simp only [Set.mem_ofPred_eq, circleMap] at hθ ⊢
              have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
              field_simp [hrc]
              linear_combination hθ
            refine Set.Countable.mono hsub ?_
            by_cases hne :
                Set.Nonempty {θ : ℝ | Complex.exp ((θ : ℂ) * Complex.I) = -(z / (r : ℂ))}
            · rcases hne with ⟨θ₀, hθ₀⟩
              refine (Set.countable_range (fun k : ℤ => θ₀ + k * (2 * Real.pi))).mono ?_
              intro θ hθ
              simp only [Set.mem_ofPred_eq] at hθ₀ hθ
              rw [← hθ₀, Complex.exp_eq_exp_iff_exists_int] at hθ
              rcases hθ with ⟨k, hk⟩
              refine ⟨k, ?_⟩
              have hmul : ((θ - θ₀ : ℝ) : ℂ) * Complex.I =
                  ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                            push_cast; linear_combination hk
              have hinj := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
              linarith
            · rw [Set.not_nonempty_iff_eq_empty.1 hne]
              exact Set.countable_empty
          filter_upwards [MeasureTheory.ae_restrict_of_ae (hcnt.ae_notMem MeasureTheory.volume)]
            with θ hθ
          exact hlin (circleMap z r θ) (by simp [abs_of_pos hr]) hθ
        · refine Filter.Eventually.of_forall fun θ =>
            hlin (circleMap z r θ) (by simp [abs_of_pos hr]) fun h0 =>
              h0s (h0 ▸ by simp [abs_of_pos hr])
      have hint_le : Real.circleAverage (fun w => smoothPos δ t + slope * (g w - t)) z r ≤
          Real.circleAverage f z r := by
        rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
        rw [intervalIntegral.integral_of_le (by positivity),
          intervalIntegral.integral_of_le (by positivity)]
        exact MeasureTheory.integral_mono_ae hci_lhs.1 hci_f.1 hae_le
      have hlhs_eq :
          Real.circleAverage (fun w => smoothPos δ t + slope * (g w - t)) z r = smoothPos δ t := by
        have hci_sl : CircleIntegrable (fun w => slope * (g w - t)) z r :=
          (hci_g.sub (circleIntegrable_const t z r)).smul slope
        change Real.circleAverage ((fun _ => smoothPos δ t) + fun w => slope * (g w - t)) z r =
          smoothPos δ t
        rw [Real.circleAverage_add (circleIntegrable_const _ z r) hci_sl,
          Real.circleAverage_const,
          show (fun w => slope * (g w - t)) = fun w => slope • (g w - t) from rfl,
          Real.circleAverage_fun_smul, smul_eq_mul,
          show (fun w => g w - t) = g - fun _ => t from rfl,
          Real.circleAverage_sub hci_g (circleIntegrable_const _ z r),
          Real.circleAverage_const, show Real.circleAverage g z r - t = 0 from sub_self t,
          mul_zero, add_zero]
      linarith
  exact ⟨hR'1, hsmooth, hsubh, hnonneg, by simp [f]⟩

/-! ## Section 5: Smooth Counterexamples for Every `lam > 0` and Ratio `2π / (2π - 1 / 50)` -/

private lemma hasDerivAt_poissonDiskKernel {r : ℝ} (hr : |r| < 1) (ψ : ℝ) :
    HasDerivAt (poissonDiskKernel r)
      (-2 * r * (1 - r ^ 2) * Real.sin ψ / (1 + r ^ 2 - 2 * r * Real.cos ψ) ^ 2) ψ := by
  unfold poissonDiskKernel
  have hden : 1 + r ^ 2 - 2 * r * Real.cos ψ ≠ 0 := (poissonDiskKernel_denom_pos hr ψ).ne'
  have hd : HasDerivAt (fun t : ℝ => 1 + r ^ 2 - 2 * r * Real.cos t)
      (2 * r * Real.sin ψ) ψ := by
    refine ((hasDerivAt_const ψ (1 + r ^ 2)).sub
      ((Real.hasDerivAt_cos ψ).const_mul (2 * r))).congr_deriv (by ring)
  refine ((hasDerivAt_const ψ (1 - r ^ 2)).div hd hden).congr_deriv (by norm_num; ring)

private lemma integral_poissonDiskKernel_add_two_pi {r : ℝ} (hr : |r| < 1) (a : ℝ) :
    (∫ ψ in a..(a + 2 * Real.pi), poissonDiskKernel r ψ) = 2 * Real.pi := by
  have h1 := (poissonDiskKernel_periodic r).intervalIntegral_add_eq a 0
  rw [zero_add] at h1
  rw [h1, integral_poissonDiskKernel_two_pi hr]

private lemma exp_neg_one_le : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_neg_three_le : Real.exp (-3) ≤ (3 / 20 : ℝ) := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 3)]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
  linarith

private lemma exp_neg_ten_le : Real.exp (-10) ≤ (1 / 10000 : ℝ) := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have he2 : (729 / 100 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (by norm_num : (729 / 100 : ℝ) ≤ (27 / 10) * (27 / 10)).trans
      (mul_le_mul he1 he1 (by norm_num) (Real.exp_nonneg _))
  have he4 : (50 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    exact (by norm_num : (50 : ℝ) ≤ (729 / 100) * (729 / 100)).trans
      (mul_le_mul he2 he2 (by norm_num) (Real.exp_nonneg _))
  have he8 : (2500 : ℝ) ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
    exact (by norm_num : (2500 : ℝ) ≤ 50 * 50).trans
      (mul_le_mul he4 he4 (by norm_num) (Real.exp_nonneg _))
  have he10 : (10000 : ℝ) ≤ Real.exp 10 := by
    rw [show (10 : ℝ) = 8 + 2 by norm_num, Real.exp_add]
    exact (by norm_num : (10000 : ℝ) ≤ 2500 * (729 / 100)).trans
      (mul_le_mul he8 he2 (by norm_num) (Real.exp_nonneg _))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 10)]
  linarith

private lemma poisson_dipole_excess_deriv {r d ε θ : ℝ} (hr : |r| < 1)
    (h1 : -Real.pi < θ - d) (h2 : θ + d < Real.pi) (hd : 0 ≤ d) :
    let D : ℝ → ℝ := fun ψ => 1 + r ^ 2 - 2 * r * Real.cos ψ
    HasDerivAt (fun t => ε * poissonDiskKernel r t -
        ∫ ψ in (t - d)..(t + d), poissonDiskKernel r ψ)
      (2 * r * (1 - r ^ 2) * Real.sin θ *
        (2 * Real.sin d * D θ ^ 2 - ε * D (θ - d) * D (θ + d)) /
        (D θ ^ 2 * D (θ - d) * D (θ + d))) θ := by
  intro D
  have hle : θ - d ≤ θ + d := by linarith
  have hda : HasDerivAt (fun t => 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan ((t + d) / 2)))
      (poissonDiskKernel r (θ + d)) θ := by
    refine ((hasDerivAt_poissonArcAntideriv hr (lt_of_lt_of_le h1 hle) h2).comp θ
      ((hasDerivAt_id θ).add (hasDerivAt_const θ d))).congr_deriv (by norm_num; ring)
  have hdb : HasDerivAt (fun t => 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan ((t - d) / 2)))
      (poissonDiskKernel r (θ - d)) θ := by
    refine ((hasDerivAt_poissonArcAntideriv hr h1 (lt_of_le_of_lt hle h2)).comp θ
      ((hasDerivAt_id θ).sub (hasDerivAt_const θ d))).congr_deriv (by norm_num; ring)
  have hev : (fun t => ∫ ψ in (t - d)..(t + d), poissonDiskKernel r ψ) =ᶠ[nhds θ]
      fun t => 2 * (Real.arctan (((1 + r) / (1 - r)) * Real.tan ((t + d) / 2)) -
        Real.arctan (((1 + r) / (1 - r)) * Real.tan ((t - d) / 2))) := by
    have hδ : 0 < min ((θ - d) - (-Real.pi)) (Real.pi - (θ + d)) :=
      lt_min (by linarith) (by linarith)
    filter_upwards [Metric.ball_mem_nhds θ hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hm1 := lt_of_lt_of_le ht (min_le_left _ _)
    have hm2 := lt_of_lt_of_le ht (min_le_right _ _)
    exact integral_poissonDiskKernel_arc hr
      (by linarith [(abs_lt.1 hm1).1]) (by linarith) (by linarith [(abs_lt.1 hm2).2])
  have hdint : HasDerivAt (fun t => ∫ ψ in (t - d)..(t + d), poissonDiskKernel r ψ)
      (poissonDiskKernel r (θ + d) - poissonDiskKernel r (θ - d)) θ := by
    have hsub : HasDerivAt (fun t =>
        2 * (Real.arctan (((1 + r) / (1 - r)) * Real.tan ((t + d) / 2)) -
          Real.arctan (((1 + r) / (1 - r)) * Real.tan ((t - d) / 2))))
        (poissonDiskKernel r (θ + d) - poissonDiskKernel r (θ - d)) θ := by
      exact (hda.sub hdb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [Pi.sub_apply]; ring)
    exact hsub.congr_of_eventuallyEq hev
  have htot := ((hasDerivAt_poissonDiskKernel hr θ).const_mul ε).sub hdint
  refine htot.congr_deriv ?_
  have hD0 : D θ ≠ 0 := (poissonDiskKernel_denom_pos hr θ).ne'
  have hDm : D (θ - d) ≠ 0 := (poissonDiskKernel_denom_pos hr (θ - d)).ne'
  have hDp : D (θ + d) ≠ 0 := (poissonDiskKernel_denom_pos hr (θ + d)).ne'
  have htrig : Real.cos (θ - d) - Real.cos (θ + d) = 2 * Real.sin θ * Real.sin d := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hdiffD : D (θ + d) - D (θ - d) = 4 * r * Real.sin θ * Real.sin d := by
    dsimp only [D]
    linear_combination 2 * r * htrig
  change ε * (-2 * r * (1 - r ^ 2) * Real.sin θ / D θ ^ 2) -
      ((1 - r ^ 2) / D (θ + d) - (1 - r ^ 2) / D (θ - d)) = _
  field_simp [hD0, hDm, hDp]
  linear_combination (1 - r ^ 2) * D θ ^ 2 * hdiffD

/-- Strict positivity of the punctured-arc plus central-dipole excess at `d = 4 / 5`,
`ε = 79 / 50 < 2 d`, uniformly across `|θ| ≤ 161 / 200` and `R ∈ [149999 / 1000000, 3 / 20]`. -/
private lemma smooth_dipole_excess_ge {R θ : ℝ}
    (hRlo : (149999 / 1000000 : ℝ) ≤ R) (hRhi : R ≤ (3 / 20 : ℝ))
    (hθ : |θ| ≤ (161 / 200 : ℝ)) :
    (3 / 2000 : ℝ) ≤ (79 / 50 : ℝ) * poissonDiskKernel R θ -
      ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ) := by
  have hRabs : |R| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  have hpi_ub : Real.pi < (3141593 / 1000000 : ℝ) := pi_lt_3141593
  let g : ℝ → ℝ := fun t => (79 / 50 : ℝ) * poissonDiskKernel R t -
    ∫ ψ in (t - 4 / 5)..(t + 4 / 5), poissonDiskKernel R ψ
  have hrew : (79 / 50 : ℝ) * poissonDiskKernel R θ -
      (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) = g |θ| := by
    rw [integral_poissonDiskKernel_sub hRabs, show θ - -(4 / 5 : ℝ) = θ + 4 / 5 by ring]
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]
      dsimp only [g]
      rw [poissonDiskKernel_even R θ]
      congr 1
      have hcomp := intervalIntegral.integral_comp_neg (poissonDiskKernel R)
        (a := -θ - 4 / 5) (b := -θ + 4 / 5)
      simp only [poissonDiskKernel_even, show -(-θ + (4 / 5 : ℝ)) = θ - 4 / 5 by ring,
        show -(-θ - (4 / 5 : ℝ)) = θ + 4 / 5 by ring] at hcomp
      exact hcomp.symm
  rw [hrew]
  -- Step 1: g is antitone on [0, 161 / 200].
  have hanti : AntitoneOn g (Set.Icc 0 (161 / 200)) := by
    let D : ℝ → ℝ := fun ψ => 1 + R ^ 2 - 2 * R * Real.cos ψ
    have hdg : ∀ t ∈ Set.Icc (0 : ℝ) (161 / 200), HasDerivAt g
        (2 * R * (1 - R ^ 2) * Real.sin t *
          (2 * Real.sin (4 / 5) * D t ^ 2 - (79 / 50) * D (t - 4 / 5) * D (t + 4 / 5)) /
          (D t ^ 2 * D (t - 4 / 5) * D (t + 4 / 5))) t := fun t ht =>
      poisson_dipole_excess_deriv hRabs (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (161 / 200))
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hden_pos : 0 < D t ^ 2 * D (t - 4 / 5) * D (t + 4 / 5) :=
      mul_pos (mul_pos (sq_pos_of_pos (poissonDiskKernel_denom_pos hRabs t))
        (poissonDiskKernel_denom_pos hRabs (t - 4 / 5)))
        (poissonDiskKernel_denom_pos hRabs (t + 4 / 5))
    refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
    have hpref : 0 ≤ 2 * R * (1 - R ^ 2) * Real.sin t :=
      mul_nonneg (by nlinarith)
        (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])).le
    refine mul_nonpos_of_nonneg_of_nonpos hpref ?_
    have hsind : 2 * Real.sin (4 / 5) ≤ (8 / 5 : ℝ) := by
      linarith [sin_le_self (x := (4 / 5 : ℝ)) (by norm_num)]
    have hDm : (289 / 400 : ℝ) ≤ D (t - 4 / 5) := by
      have : (1 - R) ^ 2 ≤ D (t - 4 / 5) := by dsimp [D]; nlinarith [Real.cos_le_one (t - 4 / 5)]
      nlinarith
    have hDt_pos : 0 < D t := poissonDiskKernel_denom_pos hRabs t
    have hDp_pos : 0 < D (t + 4 / 5) := poissonDiskKernel_denom_pos hRabs (t + 4 / 5)
    have hstep : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → D t ≤ a → b ≤ D (t + 4 / 5) →
        (8 / 5 : ℝ) * a ^ 2 ≤ (79 / 50 : ℝ) * (289 / 400) * b →
        2 * Real.sin (4 / 5) * D t ^ 2 - (79 / 50) * D (t - 4 / 5) * D (t + 4 / 5) ≤ 0 := by
      intro a b _ hb hDa hDb hnum
      have h1 : 2 * Real.sin (4 / 5) * D t ^ 2 ≤ (8 / 5 : ℝ) * a ^ 2 :=
        mul_le_mul hsind (pow_le_pow_left₀ hDt_pos.le hDa 2) (sq_nonneg _) (by norm_num)
      have h2 : (79 / 50 : ℝ) * (289 / 400) * b ≤ (79 / 50) * D (t - 4 / 5) * D (t + 4 / 5) := by
        have h2' : (289 / 400 : ℝ) * b ≤ D (t - 4 / 5) * D (t + 4 / 5) :=
          mul_le_mul hDm hDb hb (by linarith)
        linarith
      linarith
    have hD_ub : ∀ c a : ℝ, 0 ≤ c → c ≤ Real.cos t →
        1 + (3 / 20 : ℝ) ^ 2 - 2 * (149999 / 1000000) * c ≤ a → D t ≤ a := by
      intro c a hc hct hca
      have hR2 : R ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hRhi 2
      have hRc : (149999 / 1000000 : ℝ) * c ≤ R * Real.cos t :=
        mul_le_mul hRlo hct hc (by linarith)
      dsimp only [D]; linarith
    have hD_lb : ∀ c b : ℝ, 0 ≤ c → Real.cos (t + 4 / 5) ≤ c →
        b ≤ 1 + (149999 / 1000000 : ℝ) ^ 2 - 2 * (3 / 20) * c → b ≤ D (t + 4 / 5) := by
      intro c b _ hcp hcb
      have hR2 : (149999 / 1000000 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hRlo 2
      have hRc : R * Real.cos (t + 4 / 5) ≤ (3 / 20 : ℝ) * c := by
        rcases le_or_gt 0 (Real.cos (t + 4 / 5)) with h0 | h0
        · exact mul_le_mul hRhi hcp h0 (by norm_num)
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le).trans (by positivity)
      dsimp only [D]; linarith
    rcases le_total t (2 / 5 : ℝ) with ht1 | ht1
    · refine hstep (75 / 100) (81 / 100) (by norm_num) (by norm_num)
        (hD_ub (92 / 100) (75 / 100) (by norm_num) ?_ (by norm_num))
        (hD_lb (70 / 100) (81 / 100) (by norm_num) ?_ (by norm_num)) (by norm_num)
      · linarith [Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith) ht1,
          cos_ge_taylor6 (x := (2 / 5 : ℝ)) (by norm_num)]
      · linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith)
          (show (4 / 5 : ℝ) ≤ t + 4 / 5 by linarith [ht.1]),
          cos_le_taylor4 (x := (4 / 5 : ℝ)) (by norm_num)]
    · rcases le_total t (3 / 5 : ℝ) with ht2 | ht2
      · refine hstep (78 / 100) (91 / 100) (by norm_num) (by norm_num)
          (hD_ub (82 / 100) (78 / 100) (by norm_num) ?_ (by norm_num))
          (hD_lb (37 / 100) (91 / 100) (by norm_num) ?_ (by norm_num)) (by norm_num)
        · linarith [Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith) ht2,
            cos_ge_taylor6 (x := (3 / 5 : ℝ)) (by norm_num)]
        · linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith)
            (show (6 / 5 : ℝ) ≤ t + 4 / 5 by linarith),
            cos_le_taylor4 (x := (6 / 5 : ℝ)) (by norm_num)]
      · refine hstep (82 / 100) (96 / 100) (by norm_num) (by norm_num)
          (hD_ub (69 / 100) (82 / 100) (by norm_num) ?_ (by norm_num))
          (hD_lb (19 / 100) (96 / 100) (by norm_num) ?_ (by norm_num)) (by norm_num)
        · linarith [Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith) ht.2.le,
            cos_ge_taylor6 (x := (161 / 200 : ℝ)) (by norm_num)]
        · have hc75 := cos_le_taylor4 (x := (7 / 5 : ℝ)) (by norm_num)
          have hcm := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [ht.2, hpi])
            (show (7 / 5 : ℝ) ≤ t + 4 / 5 by linarith [ht2])
          linarith
  have hge : g (161 / 200) ≤ g |θ| :=
    hanti ⟨abs_nonneg θ, hθ⟩ ⟨by norm_num, le_rfl⟩ hθ
  refine le_trans ?_ hge
  -- Step 2: Single-endpoint rational Taylor lower bound at t = 161 / 200.
  dsimp only [g]
  rw [show (161 / 200 : ℝ) - 4 / 5 = 1 / 200 by norm_num,
    show (161 / 200 : ℝ) + 4 / 5 = 321 / 200 by norm_num,
    integral_poissonDiskKernel_arc hRabs (by linarith) (by norm_num) (by linarith),
    show (321 / 200 : ℝ) / 2 = 321 / 400 by norm_num,
    show (1 / 200 : ℝ) / 2 = 1 / 400 by norm_num]
  set k : ℝ := (1 + R) / (1 - R)
  have hk_lo : (1149999 / 850001 : ℝ) ≤ k := by
    dsimp only [k]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hk_hi : k ≤ (23 / 17 : ℝ) := by
    dsimp only [k]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hP_lb : (189602 / 100000 : ℝ) ≤ (79 / 50 : ℝ) * poissonDiskKernel R (161 / 200) := by
    have hc : (693106 / 1000000 : ℝ) ≤ Real.cos (161 / 200) := by
      linarith [cos_ge_taylor6 (x := (161 / 200 : ℝ)) (by norm_num)]
    have hden_pos : 0 < 1 + R ^ 2 - 2 * R * Real.cos (161 / 200) :=
      poissonDiskKernel_denom_pos hRabs (161 / 200)
    have hR2 : R ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hRhi 2
    have hRc : (149999 / 1000000 : ℝ) * (693106 / 1000000) ≤ R * Real.cos (161 / 200) :=
      mul_le_mul hRlo hc (by norm_num) (by linarith)
    rw [poissonDiskKernel, mul_div_assoc', le_div_iff₀ hden_pos]
    linarith
  have hat_lo : (3382 / 1000000 : ℝ) ≤ Real.arctan (k * Real.tan (1 / 400)) := by
    have ht : (1 / 400 : ℝ) ≤ Real.tan (1 / 400) :=
      self_le_tan (by norm_num) (by linarith)
    have hkm : (1149999 / 850001 : ℝ) * (1 / 400) ≤ k * Real.tan (1 / 400) :=
      mul_le_mul hk_lo ht (by norm_num) (by linarith)
    have ha1 : Real.arctan ((1149999 / 850001 : ℝ) * (1 / 400)) ≤
        Real.arctan (k * Real.tan (1 / 400)) := Real.arctan_mono hkm
    have ha2 := arctan_ge_taylor3 (x := (1149999 / 850001 : ℝ) * (1 / 400)) (by norm_num)
    linarith
  have hat_hi : Real.arctan (k * Real.tan (321 / 400)) ≤ (950610 / 1000000 : ℝ) := by
    have hs := sin_le_taylor5 (x := (321 / 400 : ℝ)) (by norm_num)
    have hc := cos_ge_taylor6 (x := (321 / 400 : ℝ)) (by norm_num)
    have hcpos : 0 < Real.cos (321 / 400) := by linarith
    have ht : Real.tan (321 / 400) ≤ (1034871 / 1000000 : ℝ) := by
      have hs' : Real.sin (321 / 400) ≤ (719138 / 1000000 : ℝ) := by linarith
      have hc' : (694906 / 1000000 : ℝ) ≤ Real.cos (321 / 400) := by linarith
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos]
      linarith
    have htp : 0 ≤ Real.tan (321 / 400) := (self_le_tan (by norm_num) (by linarith)).trans'
      (by norm_num)
    have hu : k * Real.tan (321 / 400) ≤ (23 / 17 : ℝ) * (1034871 / 1000000) :=
      mul_le_mul hk_hi ht htp (by norm_num)
    set u₀ : ℝ := (23 / 17 : ℝ) * (1034871 / 1000000)
    have ha1 : Real.arctan (k * Real.tan (321 / 400)) ≤ Real.arctan u₀ :=
      Real.arctan_mono hu
    have hshift := arctan_eq_pi_div_four_add (u := u₀) (by dsimp [u₀]; norm_num)
    set w₀ : ℝ := (u₀ - 1) / (u₀ + 1)
    have ha2 := arctan_le_taylor5 (x := w₀) (by dsimp [w₀, u₀]; norm_num)
    have hw_num : (3141593 / 1000000 : ℝ) / 4 + (w₀ - w₀ ^ 3 / 3 + w₀ ^ 5 / 5) ≤
        (950610 / 1000000 : ℝ) := by
      dsimp [w₀, u₀]
      norm_num
    linarith
  linarith

private lemma angle_mod_two_pi_dist {θ φ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (_habs : δ ≤ |θ|) (hφ : |φ| ≤ |θ| - δ) :
    δ ^ 2 / 4 ≤ 1 - Real.cos (θ - φ) := by
  have hpi : (3 : ℝ) < Real.pi := pi_gt_three
  have h1 : δ ≤ |θ - φ| := by
    have _ : 0 < δ := hδ0
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at hφ
      have : δ ≤ θ - φ := by linarith [(abs_le.1 hφ).2]
      exact this.trans (le_abs_self _)
    · rw [abs_of_neg h0] at hφ
      have : δ ≤ φ - θ := by linarith [(abs_le.1 hφ).1]
      exact this.trans (by rw [← abs_neg (θ - φ), neg_sub]; exact le_abs_self _)
  have h2 : |θ - φ| ≤ 2 * Real.pi - δ := by
    have hφabs : |φ| ≤ Real.pi - δ := by
      have : |θ| ≤ Real.pi := abs_le.2 hθ
      linarith
    have htri : |θ - φ| ≤ |θ| + |φ| := by
      simpa [sub_eq_add_neg] using abs_add_le θ (-φ)
    have hθabs : |θ| ≤ Real.pi := abs_le.2 hθ
    linarith
  have hcos : Real.cos |θ - φ| = Real.cos (θ - φ) := by
    rcases le_total 0 (θ - φ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  rw [← hcos]
  exact one_sub_cos_ge_of_mem hδ0 hδ1 h1 h2

private lemma exists_shifted_in_Icc_pi (θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Set.Icc (-Real.pi) Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have hk := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
    have := (le_div_iff₀ h2pi).1 hk
    linarith
  · have hk := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi).1 hk
    linarith

private lemma exp_sub_int_two_pi (θ : ℝ) (k : ℤ) :
    Complex.exp (((θ - k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  push_cast
  ring

private lemma radialUpcrossings_eq_one_of_isGreatest {f : ℂ → ℝ} {lam θ : ℝ}
    (hg : IsGreatest {N : ℕ | HasRadialUpcrossings f lam θ N} 1) :
    radialUpcrossings f lam θ = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun N hN => ?_
    exact_mod_cast hg.2 hN
  · exact le_iSup₂_of_le (1 : ℕ) hg.1 (by simp)

private lemma hasRadialUpcrossings_zero (f : ℂ → ℝ) (lam θ : ℝ) :
    HasRadialUpcrossings f lam θ 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

private lemma smooth_dipole_outer_arc_le {R s τ θ : ℝ}
    (hτ0 : 0 < τ) (hs : s = (1 / 100000000 : ℝ) * τ) (hs1 : s ≤ (1 / 100000000000 : ℝ))
    (hR : R = (1 - s) * (1 - s))
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hout : (161 / 200 : ℝ) < |θ|) :
    (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) ≤ τ / 50 := by
  have hs_pos : 0 < s := by rw [hs]; positivity
  have hR_half : (1 / 2 : ℝ) ≤ R := by rw [hR]; nlinarith [sq_nonneg s]
  have hR_lt : R < 1 := by rw [hR]; nlinarith [sq_nonneg s]
  have hRabs : |R| < 1 := by rw [abs_of_nonneg (by linarith)]; exact hR_lt
  have hnum : 1 - R ^ 2 ≤ 4 * s := by
    have h1 : 1 - 2 * s ≤ R := by rw [hR]; nlinarith [sq_nonneg s]
    have h2 : (1 - 2 * s) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith [sq_nonneg s]
  have hpt : ∀ φ ∈ Set.Icc (-(4 / 5) : ℝ) (4 / 5), poissonDiskKernel R (θ - φ) ≤ 640000 * s := by
    intro φ hφ
    have hφ' : |φ| ≤ 4 / 5 := abs_le.2 hφ
    have hcos : (1 / 200 : ℝ) ^ 2 / 4 ≤ 1 - Real.cos (θ - φ) :=
      angle_mod_two_pi_dist (by norm_num) (by norm_num) hθ (by linarith) (by linarith)
    have hden : (1 / 160000 : ℝ) ≤ 1 + R ^ 2 - 2 * R * Real.cos (θ - φ) := by
      have hid : 1 + R ^ 2 - 2 * R * Real.cos (θ - φ) =
          (1 - R) ^ 2 + 2 * R * (1 - Real.cos (θ - φ)) := by ring
      have hm : 2 * R * ((1 / 200 : ℝ) ^ 2 / 4) ≤ 2 * R * (1 - Real.cos (θ - φ)) :=
        mul_le_mul_of_nonneg_left hcos (by linarith)
      have hm2 : (1 / 160000 : ℝ) ≤ 2 * R * ((1 / 200 : ℝ) ^ 2 / 4) := by linarith
      linarith [sq_nonneg (1 - R)]
    rw [poissonDiskKernel, div_le_iff₀ (poissonDiskKernel_denom_pos hRabs _)]
    linarith [mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 640000 * s by linarith)]
  calc (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ))
      ≤ ∫ _ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), (640000 * s) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (((poissonDiskKernel_continuous hRabs).comp (by fun_prop)).intervalIntegrable _ _)
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          (fun φ hφ => hpt φ hφ)
    _ = (8 / 5 : ℝ) * (640000 * s) := by simp; ring
    _ ≤ τ / 50 := by rw [hs]; linarith

private lemma smooth_dipole_lower_bound {s R θ : ℝ} (hs0 : 0 < s) (hR0 : 0 ≤ R)
    (hRs : R ≤ 1 - s) :
    (79 / 50 : ℝ) * s / (4 * Real.pi) ≤
      1 + (2 * Real.pi)⁻¹ * ((79 / 50 : ℝ) * poissonDiskKernel R θ -
        ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hR1 : R < 1 := by linarith
  have hRabs : |R| < 1 := by rw [abs_of_nonneg hR0]; exact hR1
  have harc_le : (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) ≤
      2 * Real.pi := by
    have hci : ∀ a b, IntervalIntegrable (fun φ => poissonDiskKernel R (θ - φ))
        MeasureTheory.volume a b := fun a b =>
      ((poissonDiskKernel_continuous hRabs).comp
        (continuous_const.sub continuous_id)).intervalIntegrable a b
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hci (-Real.pi) (-(4 / 5))) (hci (-(4 / 5)) (4 / 5))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hci (-Real.pi) (4 / 5)) (hci (4 / 5) Real.pi)).symm
    have hn1 : 0 ≤ ∫ φ in (-Real.pi)..(-(4 / 5) : ℝ), poissonDiskKernel R (θ - φ) :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun φ _ => (poissonDiskKernel_pos hRabs _).le)
    have hn2 : 0 ≤ ∫ φ in (4 / 5 : ℝ)..Real.pi, poissonDiskKernel R (θ - φ) :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun φ _ => (poissonDiskKernel_pos hRabs _).le)
    have h2 : (∫ φ in (-Real.pi)..Real.pi, poissonDiskKernel R (θ - φ)) = 2 * Real.pi := by
      rw [integral_poissonDiskKernel_sub hRabs,
        show θ - -Real.pi = (θ - Real.pi) + 2 * Real.pi by ring,
        integral_poissonDiskKernel_add_two_pi hRabs]
    linarith
  have hdip : s / 2 ≤ poissonDiskKernel R θ := by
    have hge := poissonDiskKernel_ge hR0 hR1 θ
    have hfr : s / 2 ≤ (1 - R) / (1 + R) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact hfr.trans hge
  have hsub_ge : (79 / 50 : ℝ) * (s / 2) - 2 * Real.pi ≤
      (79 / 50 : ℝ) * poissonDiskKernel R θ -
        ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ) := by linarith
  have h1 : 1 + (2 * Real.pi)⁻¹ * ((79 / 50 : ℝ) * (s / 2) - 2 * Real.pi) =
      (79 / 50 : ℝ) * s / (4 * Real.pi) := by
    field_simp [hpi_pos.ne']
    ring
  rw [← h1]
  linarith [mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.2 h2pi_pos.le)]

private lemma smooth_dipole_small_radius_le {R θ : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ (1 / 10000 : ℝ)) :
    1 + (2 * Real.pi)⁻¹ * ((79 / 50 : ℝ) * poissonDiskKernel R θ -
      ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) <
      (1 - 1 / 1000 : ℝ) := by
  have hRabs : |R| < 1 := by rw [abs_of_nonneg hR0]; linarith
  have hP_ub : poissonDiskKernel R θ ≤ (10001 / 9999 : ℝ) :=
    (poissonDiskKernel_le hR0 (by linarith) θ).trans
      ((div_le_iff₀ (by linarith)).2 (by linarith))
  have harc_lb : (8 / 5 : ℝ) * (9999 / 10001) ≤
      ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ) := by
    have hlow : ∀ φ : ℝ, (9999 / 10001 : ℝ) ≤ poissonDiskKernel R (θ - φ) := fun φ =>
      ((le_div_iff₀ (by linarith)).2 (by linarith)).trans
        (poissonDiskKernel_ge hR0 (by linarith) (θ - φ))
    calc (8 / 5 : ℝ) * (9999 / 10001)
        = ∫ _ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), (9999 / 10001 : ℝ) := by simp; ring
      _ ≤ ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_const (μ := MeasureTheory.volume))
            (((poissonDiskKernel_continuous hRabs).comp
              (continuous_const.sub continuous_id)).intervalIntegrable _ _)
            (fun φ _ => hlow φ)
  have hnum : (79 / 50 : ℝ) * poissonDiskKernel R θ -
      (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) ≤ -(19 / 1000 : ℝ) := by
    linarith
  have hpi : Real.pi < (3141593 / 1000000 : ℝ) := pi_lt_3141593
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdiv : (2 * Real.pi)⁻¹ * (-(19 / 1000 : ℝ)) < -(1 / 1000 : ℝ) := by
    rw [mul_neg, neg_lt_neg_iff, lt_inv_mul_iff₀ h2pi]
    linarith
  have hmul : (2 * Real.pi)⁻¹ * ((79 / 50 : ℝ) * poissonDiskKernel R θ -
      ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel R (θ - φ)) ≤
      (2 * Real.pi)⁻¹ * (-(19 / 1000 : ℝ)) :=
    mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 h2pi.le)
  linarith

/-- **Theorem 1 (Smooth counterexample family for every `lam > 0` and ratio approaching
`2π / (2π - 1 / 50)`).**
For every threshold `lam > 0` and every slack `τ ∈ (0, 1 / 1000]`, there exist a radius `R > 1`
and a `C^∞`-smooth nonnegative subharmonic function `f : ℂ → ℝ` on `Metric.ball 0 R` (strictly
containing `Metric.closedBall 0 1`) such that `f 0 = 0`, along every direction `θ ∈ ℝ` the set of
attained radial `[0, lam]`-upcrossing counts has exact maximum `1` (so `radialUpcrossings f lam θ
= 1` and `sSup {N : ℕ | HasRadialUpcrossings f lam θ N} = 1` identically), and
`lam⁻¹ * ∫ θ in 0..2π, f(exp(i θ)) ≤ (2π - 1 / 50) / (1 - τ)`. Setting `τ = 1 / 1000` makes the
right-hand side strictly smaller than `2π = ∫_0^{2π} U_lam(f, θ) dθ`. -/
theorem smooth_counterexample_all_lambda (lam τ : ℝ) (hlam : 0 < lam)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ (1 / 1000 : ℝ)) :
    ∃ (R : ℝ) (f : ℂ → ℝ),
      1 < R ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball (0 : ℂ) R) ∧
      SubharmonicOn f (Metric.ball (0 : ℂ) R) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R, 0 ≤ f z) ∧
      f 0 = 0 ∧
      (∀ θ : ℝ, IsGreatest {N : ℕ | HasRadialUpcrossings f lam θ N} 1) ∧
      (∀ θ : ℝ, radialUpcrossings f lam θ = 1) ∧
      0 < (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∧
      lam⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ≤
        (2 * Real.pi - 1 / 50) / (1 - τ) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := pi_lt_3141593
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Normalized parameters for unit scale lam₀ = 1 - τ, then rescaled by lam / lam₀.
  set lam₀ : ℝ := 1 - τ
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; linarith
  set s : ℝ := (1 / 100000000 : ℝ) * τ
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ (1 / 100000000000 : ℝ) := by dsimp [s]; linarith
  set ρ : ℝ := 1 - s
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  set R₀ : ℝ := ρ⁻¹
  have hR₀_gt : 1 < R₀ := one_lt_inv₀ hρ_pos |>.2 hρ_lt
  set ηs : ℝ := τ / 10
  have hηs_pos : 0 < ηs := by positivity
  set δ : ℝ := ηs ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hηs_pos
  set η : ℝ := (1 / 1000000000000 : ℝ) * τ ^ 2
  have hη_pos : 0 < η := by positivity
  -- Holomorphic lift F(z) = 1 - holomorphicArc (-4/5) (4/5) (ρ z) + (79/50)/(2π) * herglotz 0 (ρ z)
  let F : ℂ → ℂ := fun z =>
    1 - holomorphicArc (-(4 / 5)) (4 / 5) ((ρ : ℂ) * z) +
      (((79 / 50 : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * herglotz 0 ((ρ : ℂ) * z)
  have hmap : Set.MapsTo (fun z : ℂ => (ρ : ℂ) * z) (Metric.ball (0 : ℂ) R₀)
      (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le]
    exact (mul_lt_mul_of_pos_left hz hρ_pos).trans_eq (mul_inv_cancel₀ hρ_pos.ne')
  have hFd : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R₀) :=
    ((differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_holomorphicArc _ _).comp
        ((differentiableOn_const _).mul differentiableOn_id) hmap)).add
      ((differentiableOn_const _).mul
        ((differentiableOn_herglotz 0).comp
          ((differentiableOn_const _).mul differentiableOn_id) hmap))
  have hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Metric.ball (0 : ℂ) R₀) :=
    ((contDiffOn_const (c := (1 : ℂ))).sub
      ((contDiffOn_holomorphicArc _ _).comp
        (contDiffOn_const.mul contDiffOn_id) hmap)).add
      (contDiffOn_const.mul
        ((contDiffOn_herglotz 0).comp (contDiffOn_const.mul contDiffOn_id) hmap))
  obtain ⟨hR1, hsm₀, hsub₀, hnn₀, hf₀0⟩ :=
    smoothPos_add_log_subharmonic hR₀_gt hδ_pos hη_pos hFd hFc
  set R : ℝ := (1 + R₀) / 2
  let f₀ : ℂ → ℝ := fun z =>
    if z = 0 then 0 else smoothPos δ ((F z).re + η * Real.log ‖z‖)
  -- Polar formula for u(r e^{iθ}) = (F (r e^{iθ})).re when 0 ≤ r ≤ 1.
  have hu_polar : ∀ r θ : ℝ, 0 ≤ r → r ≤ 1 →
      (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
        1 + (2 * Real.pi)⁻¹ *
          ((79 / 50 : ℝ) * poissonDiskKernel (ρ * r) θ -
            ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel (ρ * r) (θ - φ)) := by
    intro r θ hr0 hr1
    have hρr0 : 0 ≤ ρ * r := mul_nonneg hρ_pos.le hr0
    have hρr1 : ρ * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hρ_pos.le hr1) hρ_lt
    have hρrabs : |ρ * r| < 1 := by rw [abs_of_nonneg hρr0]; exact hρr1
    have hmulz : (ρ : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((ρ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast; ring
    have hnw : ‖((ρ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_ray_of_nonneg hρr0]
      exact hρr1
    simp only [F, hmulz, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [re_holomorphicArc_eq_integral _ _ hnw, re_herglotz_polar 0 (ρ * r) θ hρrabs, sub_zero]
    have hint_eq : (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ),
          (herglotz φ (((ρ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
        ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel (ρ * r) (θ - φ) :=
      intervalIntegral.integral_congr fun φ _ => re_herglotz_polar φ (ρ * r) θ hρrabs
    rw [hint_eq]
    ring
  -- Strict positivity of u on the closed unit disc (from the dipole term).
  have hf₀_z : f₀ 0 = 0 := if_pos rfl
  have hf₀_ne : ∀ {z : ℂ}, z ≠ 0 → f₀ z = smoothPos δ ((F z).re + η * Real.log ‖z‖) :=
    fun hne => if_neg hne
  have hu_lower : ∀ r θ : ℝ, 0 ≤ r → r ≤ 1 →
      (79 / 50 : ℝ) * s / (4 * Real.pi) ≤
        (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := fun r θ hr0 hr1 => by
    rw [hu_polar r θ hr0 hr1]
    exact smooth_dipole_lower_bound hs_pos (mul_nonneg hρ_pos.le hr0)
      (mul_le_of_le_one_right hρ_pos.le hr1)
  -- Step A: Every direction θ ∈ ℝ admits a radius y ∈ (0, 1) with lam₀ ≤ f₀(y e^{iθ}).
  have hexists_y : ∀ θ : ℝ, ∃ y : ℝ, 0 < y ∧ y < 1 ∧
      lam₀ ≤ f₀ ((y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    obtain ⟨k, hk⟩ := exists_shifted_in_Icc_pi θ
    set θ' : ℝ := θ - k * (2 * Real.pi)
    have hexp_eq : Complex.exp ((θ' : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) :=
      exp_sub_int_two_pi θ k
    rcases le_or_gt |θ'| (161 / 200 : ℝ) with hin | hout
    · refine ⟨3 / 20, by norm_num, by norm_num, ?_⟩
      rw [← hexp_eq]
      have hne : ((3 / 20 : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
      rw [hf₀_ne hne]
      have hu_ge : 1 ≤ (F (((3 / 20 : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))).re := by
        rw [hu_polar (3 / 20) θ' (by norm_num) (by norm_num)]
        have hex := smooth_dipole_excess_ge (R := ρ * (3 / 20)) (θ := θ')
          (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) hin
        have hpos : 0 ≤ (2 * Real.pi)⁻¹ * ((79 / 50 : ℝ) * poissonDiskKernel (ρ * (3 / 20)) θ' -
            ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel (ρ * (3 / 20)) (θ' - φ)) :=
          mul_nonneg (inv_nonneg.2 h2pi_pos.le) (by linarith)
        linarith
      have hlog_ge :
          (-3 : ℝ) ≤ Real.log ‖((3 / 20 : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)‖ := by
        rw [norm_ray_of_nonneg (by norm_num), Real.le_log_iff_exp_le (by norm_num)]
        exact exp_neg_three_le
      set t : ℝ := (F (((3 / 20 : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))).re +
        η * Real.log ‖((3 / 20 : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)‖
      have ht_ge : 1 - τ / 100 ≤ t := by
        dsimp [t, η]
        nlinarith
      have hsp := smoothPos_ge_sub hηs_pos (by dsimp only [ηs]; linarith) (t := t)
      have h1 : (1 - ηs) * (1 - τ / 100 - ηs) ≤ (1 - ηs) * (t - ηs) :=
        mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [ηs]; linarith)
      have h2 : lam₀ ≤ (1 - ηs) * (1 - τ / 100 - ηs) := by
        dsimp only [lam₀, ηs]; nlinarith [sq_nonneg τ]
      change lam₀ ≤ smoothPos δ t
      dsimp only [δ]; linarith
    · set y : ℝ := 1 - s
      refine ⟨y, by dsimp [y]; linarith, by dsimp [y]; linarith, ?_⟩
      rw [← hexp_eq]
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hy1 : y < 1 := by dsimp [y]; linarith
      have hne : (y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hy0.ne') (Complex.exp_ne_zero _)
      rw [hf₀_ne hne]
      have hρy0 : 0 < ρ * y := mul_pos hρ_pos hy0
      have hρy1 : ρ * y < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hρ_pos.le hy1.le) hρ_lt
      have hρyabs : |ρ * y| < 1 := by rw [abs_of_nonneg hρy0.le]; exact hρy1
      have harc_small :
          (∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel (ρ * y) (θ' - φ)) ≤ τ / 50 :=
        smooth_dipole_outer_arc_le hτ0 rfl hs_le rfl hk hout
      have hu_ge : 1 - τ / 100 ≤ (F ((y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))).re := by
        rw [hu_polar y θ' hy0.le hy1.le]
        have hdp : 0 ≤ (79 / 50 : ℝ) * poissonDiskKernel (ρ * y) θ' :=
          mul_nonneg (by norm_num) (poissonDiskKernel_pos hρyabs θ').le
        have hge : -(τ / 50) ≤ (79 / 50 : ℝ) * poissonDiskKernel (ρ * y) θ' -
            ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel (ρ * y) (θ' - φ) := by
          linarith
        have hmul : (2 * Real.pi)⁻¹ * (-(τ / 50)) ≤ (2 * Real.pi)⁻¹ *
            ((79 / 50 : ℝ) * poissonDiskKernel (ρ * y) θ' -
              ∫ φ in (-(4 / 5) : ℝ)..(4 / 5 : ℝ), poissonDiskKernel (ρ * y) (θ' - φ)) :=
          mul_le_mul_of_nonneg_left hge (inv_nonneg.2 h2pi_pos.le)
        have hbd : -(τ / 100) ≤ (2 * Real.pi)⁻¹ * (-(τ / 50)) := by
          rw [mul_neg, neg_le_neg_iff, inv_mul_le_iff₀ h2pi_pos]
          have : (2 : ℝ) ≤ 2 * Real.pi := by linarith [pi_gt_3141592]
          nlinarith
        linarith
      have hlog_ge : (-1 : ℝ) ≤ Real.log ‖(y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)‖ := by
        rw [norm_ray_of_nonneg hy0.le, Real.le_log_iff_exp_le hy0]
        exact exp_neg_one_le.trans (by dsimp only [y]; linarith)
      set t : ℝ := (F ((y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))).re +
        η * Real.log ‖(y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)‖
      have hηl : -(τ / 100) ≤ η * Real.log ‖(y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)‖ := by
        have h1 : η * (-1) ≤ η * Real.log ‖(y : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left hlog_ge hη_pos.le
        have h2 : η ≤ τ / 100 := by dsimp only [η]; nlinarith
        linarith
      have ht_ge : 1 - τ / 50 ≤ t := by dsimp only [t]; linarith
      have hηs_le : ηs ≤ 1 := by dsimp only [ηs]; linarith
      have hsp := smoothPos_ge_sub hηs_pos hηs_le (t := t)
      have hsp2 : (1 - ηs) * (1 - τ / 50 - ηs) ≤ (1 - ηs) * (t - ηs) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hlam_le : lam₀ ≤ (1 - ηs) * (1 - τ / 50 - ηs) := by
        dsimp only [ηs, lam₀]
        nlinarith [sq_nonneg τ]
      change lam₀ ≤ smoothPos δ t
      dsimp only [δ]
      linarith
  -- Step B: Separation at radius 1 / 10000 forces U_{lam₀}(f₀, θ) ≤ 1 for every θ ∈ ℝ.
  have hno_two : ∀ θ : ℝ, ∀ r : ℝ, 0 ≤ r → r < 1 →
      (f₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 → r < (1 / 10000 : ℝ)) ∧
      (lam₀ ≤ f₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) → (1 / 10000 : ℝ) < r) := by
    intro θ r hr0 hr1
    refine ⟨fun hzero => ?_, fun hhigh => ?_⟩
    · by_contra hge
      have hr_ge : (1 / 10000 : ℝ) ≤ r := le_of_not_gt hge
      have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (Complex.exp_ne_zero _)
      have hul := hu_lower r θ hr0 hr1.le
      have hul' : (1 / 1000000000 : ℝ) * τ ≤
          (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
        have : (1 / 1000000000 : ℝ) * τ ≤ (79 / 50 : ℝ) * s / (4 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          dsimp [s]
          nlinarith
        exact this.trans hul
      have hlog : (-10 : ℝ) ≤ Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        rw [norm_ray_of_nonneg hr0, Real.le_log_iff_exp_le (by linarith)]
        exact exp_neg_ten_le.trans hr_ge
      have hpos_arg : 0 < (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
          η * Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        have h1 : η * (-10) ≤ η * Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left hlog hη_pos.le
        have h2 : 10 * η < (1 / 1000000000 : ℝ) * τ := by
          dsimp only [η]
          have : τ ^ 2 ≤ (1 / 1000 : ℝ) * τ := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hτ1 hτ0.le
          linarith
        linarith
      have hfp : 0 < f₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [hf₀_ne hne]
        exact smoothPos_pos_of_pos hδ_pos hpos_arg
      linarith
    · by_contra hle
      have hr_le : r ≤ (1 / 10000 : ℝ) := le_of_not_gt hle
      rcases eq_or_lt_of_le hr0 with rfl | hrp
      · rw [Complex.ofReal_zero, zero_mul, hf₀_z] at hhigh
        linarith
      · have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.2 hrp.ne') (Complex.exp_ne_zero _)
        rw [hf₀_ne hne] at hhigh
        have hlog_neg : Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 0 := by
          rw [norm_ray_of_nonneg hrp.le]
          exact Real.log_nonpos hrp.le hr1.le
        have hρr0 : 0 ≤ ρ * r := mul_nonneg hρ_pos.le hrp.le
        have hρr1 : ρ * r ≤ (1 / 10000 : ℝ) :=
          (mul_le_of_le_one_left hrp.le hρ_lt.le).trans hr_le
        have hu_lt : (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re < lam₀ := by
          rw [hu_polar r θ hrp.le hr1.le]
          exact (smooth_dipole_small_radius_le hρr0 hρr1).trans_le (by dsimp only [lam₀]; linarith)
        have harg_lt : (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
            η * Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < lam₀ := by
          nlinarith
        have hsm_le := smoothPos_le_max hδ_pos
          ((F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
            η * Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)
        have hmx_lt : max 0 ((F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
            η * Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) < lam₀ :=
          max_lt hlam₀_pos harg_lt
        linarith
  -- Step C: Exact boundary integral bound ∫_0^{2π} f₀(e^{iθ}) dθ ≤ 2π - 1 / 50.
  have hbdry_le : (∫ θ in (0 : ℝ)..2 * Real.pi, f₀ (Complex.exp ((θ : ℂ) * Complex.I))) ≤
      2 * Real.pi - 1 / 50 := by
    have hcb1 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball hR1
    have hcb0 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R₀ :=
      Metric.closedBall_subset_ball hR₀_gt
    have hpt : ∀ θ : ℝ, f₀ (Complex.exp ((θ : ℂ) * Complex.I)) ≤
        (F (Complex.exp ((θ : ℂ) * Complex.I))).re := by
      intro θ
      have hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [hf₀_ne hne, norm_exp_iθ, Real.log_one, mul_zero, add_zero]
      have hup : 0 ≤ (F (Complex.exp ((θ : ℂ) * Complex.I))).re := by
        have := hu_lower 1 θ (by norm_num) le_rfl
        simp only [Complex.ofReal_one, one_mul] at this
        exact le_trans (by positivity) this
      exact (smoothPos_le_max hδ_pos _).trans (max_eq_right hup).le
    have hcont_exp : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hmem_cb1 : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 :=
      fun θ => by rw [Metric.mem_closedBall, dist_zero_right, norm_exp_iθ]
    have hci_f₀ : IntervalIntegrable (fun θ : ℝ => f₀ (Complex.exp ((θ : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hsm₀.continuousOn.mono hcb1).comp_continuous hcont_exp hmem_cb1).intervalIntegrable
        0 (2 * Real.pi)
    have hci_u : IntervalIntegrable (fun θ : ℝ => (F (Complex.exp ((θ : ℂ) * Complex.I))).re)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (((Complex.continuous_re.comp_continuousOn hFc.continuousOn).mono hcb0).comp_continuous
        hcont_exp hmem_cb1).intervalIntegrable 0 (2 * Real.pi)
    have hle := intervalIntegral.integral_mono_on h2pi_pos.le hci_f₀ hci_u (fun θ _ => hpt θ)
    have hmean := circleAverage_re_of_differentiableOn hFd zero_lt_one hcb0
    rw [Real.circleAverage_def, smul_eq_mul] at hmean
    have heq_int : (∫ θ in (0 : ℝ)..2 * Real.pi, (F (Complex.exp ((θ : ℂ) * Complex.I))).re) =
        2 * Real.pi * (F 0).re := by
      have h1 : (∫ θ in (0 : ℝ)..2 * Real.pi, (F (Complex.exp ((θ : ℂ) * Complex.I))).re) =
          ∫ θ in (0 : ℝ)..2 * Real.pi, (F (circleMap 0 1 θ)).re := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [h1]
      exact (inv_mul_eq_iff_eq_mul₀ h2pi_pos.ne').1 hmean
    have hF0 : 2 * Real.pi * (F 0).re = 2 * Real.pi - 1 / 50 := by
      have := hu_polar 0 0 le_rfl zero_le_one
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, poissonDiskKernel, sq, sub_zero,
        add_zero, div_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      rw [this]
      field_simp [hpi_pos.ne']
      ring
    linarith
  have hbdry_pos : 0 < ∫ θ in (0 : ℝ)..2 * Real.pi, f₀ (Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hcb1 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball hR1
    have hcont : Continuous (fun θ : ℝ => f₀ (Complex.exp ((θ : ℂ) * Complex.I))) :=
      (hsm₀.continuousOn.mono hcb1).comp_continuous
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        (fun θ => by rw [Metric.mem_closedBall, dist_zero_right, norm_exp_iθ])
    refine intervalIntegral.integral_pos h2pi_pos hcont.continuousOn (fun θ _ => hnn₀ _ (hcb1
      (by rw [Metric.mem_closedBall, dist_zero_right, norm_exp_iθ]))) ⟨0, ⟨le_rfl, h2pi_pos.le⟩, ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, f₀, if_neg one_ne_zero,
      norm_one, Real.log_one, mul_zero, add_zero]
    refine smoothPos_pos_of_pos hδ_pos ?_
    have := hu_lower 1 0 zero_le_one le_rfl
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
    exact lt_of_lt_of_le (by positivity) this
  -- Step D: Rescale f := (lam / lam₀) * f₀ to match the arbitrary target threshold lam > 0.
  set scale : ℝ := lam / lam₀
  have hscale_pos : 0 < scale := div_pos hlam hlam₀_pos
  let f : ℂ → ℝ := fun z => scale * f₀ z
  have hgreatest : ∀ θ : ℝ, IsGreatest {N : ℕ | HasRadialUpcrossings f lam θ N} 1 := by
    intro θ
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy0, hy1, hfy⟩ := hexists_y θ
      refine ⟨fun _ => 0, fun _ => y, fun _ => ⟨le_rfl, hy0, hy1⟩,
        fun i j hij => absurd hij (by omega), fun _ => ⟨?_, ?_⟩⟩
      · change scale * f₀ ((0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0
        rw [zero_mul, hf₀_z, mul_zero]
      · dsimp only [f, scale]
        have := mul_le_mul_of_nonneg_left hfy hscale_pos.le
        rwa [div_mul_cancel₀ lam hlam₀_pos.ne'] at this
    · intro N hN
      by_contra hgt
      have hN2 : 2 ≤ N := by omega
      rcases hN with ⟨x, y, hxy, hord, hval⟩
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      have hy0_hi : lam₀ ≤ f₀ ((y i0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        have h := (hval i0).2
        dsimp only [f, scale] at h
        have h' : lam ≤ (lam / lam₀) * f₀ ((y i0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := h
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam₀_pos] at h'
        exact le_of_mul_le_mul_left (by linarith) hlam
      have hx1_z : f₀ ((x i1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
        (mul_eq_zero.1 (hval i1).1).resolve_left hscale_pos.ne'
      have hgt1 : (1 / 10000 : ℝ) < y i0 :=
        (hno_two θ (y i0) (by linarith [(hxy i0).1, (hxy i0).2.1]) (hxy i0).2.2).2 hy0_hi
      have hlt1 : x i1 < (1 / 10000 : ℝ) :=
        (hno_two θ (x i1) (hxy i1).1 (lt_trans (hxy i1).2.1 (hxy i1).2.2)).1 hx1_z
      have hord01 : y i0 < x i1 := hord i0 i1 (by change (0 : ℕ) < 1; omega)
      exact absurd (lt_trans hgt1 hord01) (not_lt.2 hlt1.le)
  have hf_z : f 0 = 0 := mul_eq_zero_of_right scale hf₀_z
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball (0 : ℂ) R) := contDiffOn_const.mul hsm₀
  have hf_sub : SubharmonicOn f (Metric.ball (0 : ℂ) R) := by
    refine ⟨hsub₀.1, hf_sm.continuousOn.upperSemicontinuousOn, fun z hz r hr hcb => ?_⟩
    change scale * f₀ z ≤ Real.circleAverage (scale • f₀) z r
    rw [Real.circleAverage_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hsub₀.2.2 z hz r hr hcb) hscale_pos.le
  have hf_int : (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) =
      scale * ∫ θ in (0 : ℝ)..2 * Real.pi, f₀ (Complex.exp ((θ : ℂ) * Complex.I)) :=
    intervalIntegral.integral_const_mul scale _
  have hf_pos : 0 < ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [hf_int]; exact mul_pos hscale_pos hbdry_pos
  have hf_le : lam⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ≤
      (2 * Real.pi - 1 / 50) / (1 - τ) := by
    rw [hf_int, ← mul_assoc]
    have hsc : lam⁻¹ * scale = (1 - τ)⁻¹ := by
      dsimp only [scale, lam₀]; field_simp [hlam.ne', hlam₀_pos.ne']
    rw [hsc, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hbdry_le hlam₀_pos.le
  exact ⟨R, f, hR1, hf_sm, hf_sub, fun z hz => mul_nonneg hscale_pos.le (hnn₀ z hz), hf_z,
    hgreatest, fun θ => radialUpcrossings_eq_one_of_isGreatest (hgreatest θ), hf_pos, hf_le⟩

/-- **Theorem 2 (Main negative resolution of MathOverflow 464399).**
The proposed radial `[0, lam]`-upcrossing inequality fails; in fact, for every `lam > 0` there is a
`C^∞`-smooth nonnegative subharmonic function on an open neighborhood of `closedBall 0 1` whose
radial `[0, lam]`-upcrossing integral strictly exceeds `lam⁻¹ * ∫_0^{2π} f(exp(i θ)) dθ`. -/
theorem mathoverflow_464399 :
    ¬ (∀ (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ),
      Metric.closedBall (0 : ℂ) 1 ⊆ U →
      SubharmonicOn f U →
      (∀ z ∈ U, 0 ≤ f z) →
      0 < lam →
      (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ) ≤
        ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          f (Complex.exp ((θ : ℂ) * Complex.I)))) := by
  intro H
  obtain ⟨R, f, hR1, _, hsub, hnn, _, _, hU1, _, hbd⟩ :=
    smooth_counterexample_all_lambda 1 (1 / 1000) zero_lt_one (by norm_num) le_rfl
  have happ := H (Metric.ball (0 : ℂ) R) f 1 (Metric.closedBall_subset_ball hR1) hsub hnn
    zero_lt_one
  have hlhs : (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f 1 θ) =
      ENNReal.ofReal (2 * Real.pi) := by
    simp [hU1, Real.volume_Ico]
  rw [hlhs] at happ
  have hle_real : 2 * Real.pi ≤
      (1 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hlt : (2 * Real.pi - 1 / 50) / (1 - (1 / 1000 : ℝ)) < 2 * Real.pi := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith [pi_lt_3141593]
    by_cases hpos : 0 ≤ (1 : ℝ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))
    · exact (ENNReal.ofReal_le_ofReal_iff hpos).1 happ
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos)] at happ
      have h0 : ENNReal.ofReal (2 * Real.pi) = 0 := le_bot_iff.1 happ
      have h2p : 0 < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.2 (by positivity)
      exact absurd h0 h2p.ne'
  have hlt : (2 * Real.pi - 1 / 50) / (1 - (1 / 1000 : ℝ)) < 2 * Real.pi := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith [pi_lt_3141593]
  linarith

/-! ## Section 6: Pure Harmonic Positive-Part Counterexample `f(z) = max 0 (u(z))` -/

private lemma harmonic_dipole_endpoint_ge {R : ℝ}
    (hR0 : R = (1 - (1 / 10 ^ 24 : ℝ)) * (1 - (1 / 40000 : ℝ))) :
    let d : ℝ := 1 / 100000
    let D₀ : ℝ := 1 / 100
    let ε : ℝ := 1976 / 100000000
    let θ₂ : ℝ := 1001 / 100000000
    2 * Real.pi + 3 / 2000 ≤
      ((∫ ψ in (θ₂ + d)..(θ₂ + D₀), poissonDiskKernel R ψ) +
        ∫ ψ in (θ₂ - D₀)..(θ₂ - d), poissonDiskKernel R ψ) +
      ε * poissonDiskKernel R θ₂ := by
  intro d D₀ ε θ₂
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := pi_lt_3141593
  have hRpos : 0 < R := by rw [hR0]; norm_num
  have hRlt : R < 1 := by rw [hR0]; norm_num
  have hRabs : |R| < 1 := by rw [abs_of_pos hRpos]; exact hRlt
  rw [integral_poissonDiskKernel_arc hRabs (by dsimp [θ₂, d]; linarith)
      (by dsimp [θ₂, d, D₀]; norm_num) (by dsimp [θ₂, D₀]; linarith),
    integral_poissonDiskKernel_arc hRabs (by dsimp [θ₂, D₀]; linarith)
      (by dsimp [θ₂, d, D₀]; norm_num) (by dsimp [θ₂, d]; linarith)]
  set k : ℝ := (1 + R) / (1 - R)
  have hk_pos : 0 < k := div_pos (by linarith) (by linarith)
  have h1 : Real.arctan (k * Real.tan ((θ₂ - D₀) / 2)) =
      -Real.arctan (k * Real.tan ((D₀ - θ₂) / 2)) := by
    rw [show (θ₂ - D₀) / 2 = -((D₀ - θ₂) / 2) by ring, Real.tan_neg, mul_neg, Real.arctan_neg]
  rw [h1]
  have hD_plus : Real.pi / 2 - (k * ((θ₂ + D₀) / 2))⁻¹ ≤
      Real.arctan (k * Real.tan ((θ₂ + D₀) / 2)) := by
    have hs0 : 0 < (θ₂ + D₀) / 2 := by dsimp [θ₂, D₀]; norm_num
    have ht : (θ₂ + D₀) / 2 ≤ Real.tan ((θ₂ + D₀) / 2) :=
      self_le_tan hs0.le (by dsimp [θ₂, D₀]; linarith)
    have htp : 0 < k * Real.tan ((θ₂ + D₀) / 2) := mul_pos hk_pos (lt_of_lt_of_le hs0 ht)
    have hinv := Real.arctan_inv_of_pos (x := (k * Real.tan ((θ₂ + D₀) / 2))⁻¹) (inv_pos.2 htp)
    rw [inv_inv] at hinv
    have hub := arctan_le_self (inv_nonneg.2 htp.le)
    have hmon : (k * Real.tan ((θ₂ + D₀) / 2))⁻¹ ≤ (k * ((θ₂ + D₀) / 2))⁻¹ :=
      inv_anti₀ (mul_pos hk_pos hs0) (mul_le_mul_of_nonneg_left ht hk_pos.le)
    linarith
  have hD_minus : Real.pi / 2 - (k * ((D₀ - θ₂) / 2))⁻¹ ≤
      Real.arctan (k * Real.tan ((D₀ - θ₂) / 2)) := by
    have hs0 : 0 < (D₀ - θ₂) / 2 := by dsimp [θ₂, D₀]; norm_num
    have ht : (D₀ - θ₂) / 2 ≤ Real.tan ((D₀ - θ₂) / 2) :=
      self_le_tan hs0.le (by dsimp [θ₂, D₀]; linarith)
    have htp : 0 < k * Real.tan ((D₀ - θ₂) / 2) := mul_pos hk_pos (lt_of_lt_of_le hs0 ht)
    have hinv := Real.arctan_inv_of_pos (x := (k * Real.tan ((D₀ - θ₂) / 2))⁻¹) (inv_pos.2 htp)
    rw [inv_inv] at hinv
    have hub := arctan_le_self (inv_nonneg.2 htp.le)
    have hmon : (k * Real.tan ((D₀ - θ₂) / 2))⁻¹ ≤ (k * ((D₀ - θ₂) / 2))⁻¹ :=
      inv_anti₀ (mul_pos hk_pos hs0) (mul_le_mul_of_nonneg_left ht hk_pos.le)
    linarith
  set sm : ℝ := (θ₂ - d) / 2
  set sp : ℝ := (θ₂ + d) / 2
  set tp : ℝ := sp / (1 - sp ^ 2 / 2)
  set xp : ℝ := k * tp
  set wp : ℝ := (1 - xp) / (1 + xp)
  have hwp_pos : 0 ≤ wp := by
    dsimp only [wp, xp, k, tp, sp, θ₂, d]
    rw [hR0]
    norm_num
  have hd_plus : Real.arctan (k * Real.tan sp) ≤
      (3141593 / 1000000 : ℝ) / 4 - (wp - wp ^ 3 / 3) := by
    have ht : Real.tan sp ≤ tp :=
      tan_le_div_of_small (by dsimp [sp, θ₂, d]; norm_num) (by dsimp [sp, θ₂, d]; norm_num)
    have ha1 : Real.arctan (k * Real.tan sp) ≤ Real.arctan xp :=
      Real.arctan_mono (mul_le_mul_of_nonneg_left ht hk_pos.le)
    have hxp_gt : -1 < xp := by
      have : 0 < xp := mul_pos hk_pos (by dsimp [tp, sp, θ₂, d]; norm_num)
      linarith
    have hsh := arctan_eq_pi_div_four_add hxp_gt
    have hneg_w : (xp - 1) / (xp + 1) = -wp := by dsimp [wp]; ring
    rw [hneg_w, Real.arctan_neg] at hsh
    have ha3 := arctan_ge_taylor3 hwp_pos
    calc Real.arctan (k * Real.tan ((θ₂ + d) / 2))
        ≤ Real.arctan xp := ha1
      _ = Real.pi / 4 - Real.arctan wp := by linarith [hsh]
      _ ≤ (3141593 / 1000000 : ℝ) / 4 - (wp - wp ^ 3 / 3) := by linarith [hpi_hi, ha3]
  have hP_lb : ε * ((1 - R ^ 2) / ((1 - R) ^ 2 + R * θ₂ ^ 2)) ≤
      ε * poissonDiskKernel R θ₂ := by
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [ε]; norm_num)
    rw [poissonDiskKernel]
    refine div_le_div_of_nonneg_left (by linarith [pow_le_pow_left₀ hRpos.le hRlt.le 2])
      (poissonDiskKernel_denom_pos hRabs θ₂) ?_
    have hRc : R * (1 - θ₂ ^ 2 / 2) ≤ R * Real.cos θ₂ :=
      mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos θ₂) hRpos.le
    calc 1 + R ^ 2 - 2 * R * Real.cos θ₂
        ≤ 1 + R ^ 2 - 2 * (R * (1 - θ₂ ^ 2 / 2)) := by linarith [hRc]
      _ = (1 - R) ^ 2 + R * θ₂ ^ 2 := by ring
  have hrat : (3 / 2000 : ℝ) ≤ ε * ((1 - R ^ 2) / ((1 - R) ^ 2 + R * θ₂ ^ 2)) -
      2 * ((k * ((θ₂ + D₀) / 2))⁻¹ + (k * ((D₀ - θ₂) / 2))⁻¹ +
        ((3141593 / 1000000 : ℝ) / 4 - (wp - wp ^ 3 / 3))) := by
    dsimp only [wp, xp, k, tp, sp, θ₂, d, D₀, ε]
    rw [hR0]
    norm_num
  have hsm_nn : 0 ≤ Real.arctan (k * Real.tan sm) := Real.arctan_nonneg.2
    (mul_nonneg hk_pos.le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      (by dsimp only [sm, θ₂, d]; norm_num) (by dsimp only [sm, θ₂, d]; linarith [hpi_lo])))
  have hsubA := mul_le_mul_of_nonneg_left (sub_le_sub hD_plus hd_plus) (zero_le_two (α := ℝ))
  have hsubB := mul_le_mul_of_nonneg_left (sub_le_sub hsm_nn (neg_le_neg hD_minus))
    (zero_le_two (α := ℝ))
  have hsum := add_le_add (add_le_add hsubA hsubB) hP_lb
  refine le_trans ?_ hsum
  set A : ℝ := (k * ((θ₂ + D₀) / 2))⁻¹
  set B : ℝ := (k * ((D₀ - θ₂) / 2))⁻¹
  set C : ℝ := (3141593 / 1000000 : ℝ) / 4 - (wp - wp ^ 3 / 3)
  set E : ℝ := ε * ((1 - R ^ 2) / ((1 - R) ^ 2 + R * θ₂ ^ 2))
  have hrat' : (3 / 2000 : ℝ) ≤ E - 2 * (A + B + C) := hrat
  linarith [hrat']


private lemma harmonic_dipole_excess_ge {R θ : ℝ}
    (hR0 : R = (1 - 1 / 10 ^ 24 : ℝ) * (1 - 1 / 40000))
    (hθ : |θ| ≤ (1001 / 100000000 : ℝ)) :
    let d : ℝ := 1 / 100000
    let D₀ : ℝ := 1 / 100
    let ε : ℝ := 1976 / 100000000
    2 * Real.pi + 3 / 2000 ≤
      (∫ φ in (-D₀)..(-d), poissonDiskKernel R (θ - φ)) +
        (∫ φ in d..D₀, poissonDiskKernel R (θ - φ)) +
        ε * poissonDiskKernel R θ := by
  intro d D₀ ε
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := pi_lt_3141593
  have hRpos : 0 < R := by rw [hR0]; norm_num
  have hRlt : R < 1 := by rw [hR0]; norm_num
  have hRabs : |R| < 1 := by rw [abs_of_nonneg hRpos.le]; exact hRlt
  let G : ℝ → ℝ := fun t =>
    (∫ ψ in (t + d)..(t + D₀), poissonDiskKernel R ψ) +
      (∫ ψ in (t - D₀)..(t - d), poissonDiskKernel R ψ) +
      ε * poissonDiskKernel R t
  have hrew : (∫ φ in (-D₀)..(-d), poissonDiskKernel R (θ - φ)) +
      (∫ φ in d..D₀, poissonDiskKernel R (θ - φ)) + ε * poissonDiskKernel R θ = G |θ| := by
    rw [integral_poissonDiskKernel_sub hRabs θ (-D₀) (-d),
      integral_poissonDiskKernel_sub hRabs θ d D₀,
      show θ - -d = θ + d by ring, show θ - -D₀ = θ + D₀ by ring]
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0]
      dsimp only [G]
      rw [poissonDiskKernel_even R θ]
      have hc1 := intervalIntegral.integral_comp_neg (poissonDiskKernel R)
        (a := -θ + d) (b := -θ + D₀)
      have hc2 := intervalIntegral.integral_comp_neg (poissonDiskKernel R)
        (a := -θ - D₀) (b := -θ - d)
      simp only [poissonDiskKernel_even, show -(-θ + D₀) = θ - D₀ by ring,
        show -(-θ + d) = θ - d by ring, show -(-θ - d) = θ + d by ring,
        show -(-θ - D₀) = θ + D₀ by ring] at hc1 hc2
      linarith
  rw [hrew]
  -- Split G(t) = (∫_{t-D₀}^{t+D₀} P_R) + (ε P_R(t) - ∫_{t-d}^{t+d} P_R); both are antitone.
  have hG_split : ∀ t : ℝ, G t =
      (∫ ψ in (t - D₀)..(t + D₀), poissonDiskKernel R ψ) +
        (ε * poissonDiskKernel R t - ∫ ψ in (t - d)..(t + d), poissonDiskKernel R ψ) := by
    intro t
    have hci : ∀ a b, IntervalIntegrable (poissonDiskKernel R) MeasureTheory.volume a b :=
      fun a b => (poissonDiskKernel_continuous hRabs).intervalIntegrable a b
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hci (t - D₀) (t - d)) (hci (t - d) (t + d))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hci (t - D₀) (t + d)) (hci (t + d) (t + D₀))).symm
    dsimp only [G]
    linarith
  set θ₂ : ℝ := 1001 / 100000000
  have hanti1 : AntitoneOn (fun t => ∫ ψ in (t - D₀)..(t + D₀), poissonDiskKernel R ψ)
      (Set.Icc 0 θ₂) := by
    have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) θ₂,
        HasDerivAt (fun s => ∫ ψ in (s - D₀)..(s + D₀), poissonDiskKernel R ψ)
          (poissonDiskKernel R (t + D₀) - poissonDiskKernel R (t - D₀)) t := by
      intro t ht
      have h0d := poisson_dipole_excess_deriv (r := R) (d := D₀) (ε := 0) (θ := t) hRabs
        (by dsimp [D₀, θ₂] at ht ⊢; linarith [ht.1])
        (by dsimp [D₀, θ₂] at ht ⊢; linarith [ht.2]) (by dsimp [D₀]; norm_num)
      simp only [zero_mul, sub_zero] at h0d
      have hneg := h0d.neg
      simp only [zero_sub] at hneg
      have hneg' : HasDerivAt (fun s => ∫ ψ in (s - D₀)..(s + D₀), poissonDiskKernel R ψ)
          (-(2 * R * (1 - R ^ 2) * Real.sin t *
            (2 * Real.sin D₀ * (1 + R ^ 2 - 2 * R * Real.cos t) ^ 2) /
            ((1 + R ^ 2 - 2 * R * Real.cos t) ^ 2 *
              (1 + R ^ 2 - 2 * R * Real.cos (t - D₀)) *
              (1 + R ^ 2 - 2 * R * Real.cos (t + D₀))))) t := by
        exact (h0d.neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
      refine hneg'.congr_deriv ?_
      have hD0 : 1 + R ^ 2 - 2 * R * Real.cos t ≠ 0 := (poissonDiskKernel_denom_pos hRabs t).ne'
      have hDm : 1 + R ^ 2 - 2 * R * Real.cos (t - D₀) ≠ 0 :=
        (poissonDiskKernel_denom_pos hRabs (t - D₀)).ne'
      have hDp : 1 + R ^ 2 - 2 * R * Real.cos (t + D₀) ≠ 0 :=
        (poissonDiskKernel_denom_pos hRabs (t + D₀)).ne'
      have hcs : Real.cos (t - D₀) - Real.cos (t + D₀) = 2 * Real.sin t * Real.sin D₀ := by
        rw [Real.cos_sub, Real.cos_add]; ring
      rw [poissonDiskKernel, poissonDiskKernel]
      field_simp [hD0, hDm, hDp]
      linear_combination 2 * R * (1 - R ^ 2) * hcs
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ₂)
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd1 t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hcos_le : Real.cos (t + D₀) ≤ Real.cos (D₀ - t) :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        (by dsimp only [D₀, θ₂] at ht ⊢; linarith [ht.2])
        (by dsimp only [D₀, θ₂] at ht ⊢; linarith [ht.2, hpi_lo])
        (by linarith [ht.1])
    rw [show D₀ - t = -(t - D₀) by ring, Real.cos_neg] at hcos_le
    have hle : poissonDiskKernel R (t + D₀) ≤ poissonDiskKernel R (t - D₀) := by
      rw [poissonDiskKernel, poissonDiskKernel]
      refine div_le_div_of_nonneg_left (by linarith [pow_le_pow_left₀ hRpos.le hRlt.le 2])
        (poissonDiskKernel_denom_pos hRabs _) ?_
      linarith [mul_le_mul_of_nonneg_left hcos_le hRpos.le]
    linarith
  have hanti2 : AntitoneOn
      (fun t => ε * poissonDiskKernel R t - ∫ ψ in (t - d)..(t + d), poissonDiskKernel R ψ)
      (Set.Icc 0 θ₂) := by
    let D : ℝ → ℝ := fun ψ => 1 + R ^ 2 - 2 * R * Real.cos ψ
    have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) θ₂,
        HasDerivAt (fun s => ε * poissonDiskKernel R s -
            ∫ ψ in (s - d)..(s + d), poissonDiskKernel R ψ)
          (2 * R * (1 - R ^ 2) * Real.sin t *
            (2 * Real.sin d * D t ^ 2 - ε * D (t - d) * D (t + d)) /
            (D t ^ 2 * D (t - d) * D (t + d))) t := fun t ht =>
      poisson_dipole_excess_deriv hRabs (by dsimp [d, θ₂] at ht ⊢; linarith [ht.1])
        (by dsimp [d, θ₂] at ht ⊢; linarith [ht.2]) (by dsimp [d]; norm_num)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ₂)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd2 t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hden_pos : 0 < D t ^ 2 * D (t - d) * D (t + d) :=
      mul_pos (mul_pos (sq_pos_of_pos (poissonDiskKernel_denom_pos hRabs t))
        (poissonDiskKernel_denom_pos hRabs (t - d)))
        (poissonDiskKernel_denom_pos hRabs (t + d))
    refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
    refine mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by nlinarith)
        (Real.sin_pos_of_pos_of_lt_pi ht.1 (by
          dsimp only [θ₂] at ht; linarith [ht.2, hpi_lo])).le) ?_
    -- Exact bounds on D(ψ) = (1 - R)² + 2 R (1 - cos ψ) with ψ² / 2 - ψ⁴ / 24 ≤ 1 - cos ψ ≤ ψ² / 2.
    have hD_ub : D t ≤ (1 - R) ^ 2 + R * t ^ 2 := by
      have hc := one_sub_sq_div_two_le_cos t
      dsimp only [D]
      nlinarith
    have hD_lb : ∀ ψ : ℝ, |ψ| ≤ (3 / 100000 : ℝ) →
        (1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * ψ ^ 2 ≤ D ψ := by
      intro ψ hψ
      have hc : Real.cos ψ ≤ 1 - ψ ^ 2 / 2 + ψ ^ 4 / 24 := by
        have := cos_le_taylor4 (abs_nonneg ψ)
        rwa [Real.cos_abs, sq_abs, show |ψ| ^ 4 = ψ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl,
          pow_mul, pow_mul, sq_abs]] at this
      have hψ2 : ψ ^ 2 ≤ (9 / 10000000000 : ℝ) := by
        have := sq_le_sq.2 (show |ψ| ≤ |3 / 100000| by simpa [abs_of_pos] using hψ)
        linarith
      have hψ4 : ψ ^ 4 ≤ (9 / 10000000000 : ℝ) * ψ ^ 2 := by
        rw [show ψ ^ 4 = ψ ^ 2 * ψ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hψ2 (sq_nonneg ψ)
      have hc' : Real.cos ψ ≤ 1 - (9999 / 10000 : ℝ) * ψ ^ 2 / 2 := by linarith [sq_nonneg ψ]
      have hRc : R * Real.cos ψ ≤ R * (1 - (9999 / 10000 : ℝ) * ψ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hc' hRpos.le
      dsimp only [D]; linarith
    have hDm := hD_lb (t - d) (by
      rw [abs_le]; dsimp only [d, θ₂] at ht ⊢
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
    have hDp := hD_lb (t + d) (by
      rw [abs_le]; dsimp only [d, θ₂] at ht ⊢
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
    have hsind : Real.sin d ≤ d := sin_le_self (by dsimp [d]; norm_num)
    have ht2_lo : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_hi : t ^ 2 ≤ θ₂ ^ 2 := sq_le_sq' (by linarith [ht.1, ht.2]) ht.2.le
    have hprod_lb : ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t - d) ^ 2) *
        ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t + d) ^ 2) ≤ D (t - d) * D (t + d) :=
      mul_le_mul hDm hDp (by positivity) (poissonDiskKernel_denom_pos hRabs (t - d)).le
    have hsq_ub : D t ^ 2 ≤ ((1 - R) ^ 2 + R * t ^ 2) ^ 2 :=
      sq_le_sq' (by linarith [poissonDiskKernel_denom_pos hRabs t]) hD_ub
    have halg : 2 * d * ((1 - R) ^ 2 + R * t ^ 2) ^ 2 <
        ε * (((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t - d) ^ 2) *
          ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t + d) ^ 2)) := by
      set u : ℝ := t ^ 2
      have hu0 : 0 ≤ u := ht2_lo
      have hu1 : u ≤ θ₂ ^ 2 := ht2_hi
      have hpoly : ε * (((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t - d) ^ 2) *
            ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t + d) ^ 2)) -
          2 * d * ((1 - R) ^ 2 + R * t ^ 2) ^ 2 =
          (ε * ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * d ^ 2) ^ 2 - 2 * d * (1 - R) ^ 4) +
          (2 * ε * (9999 / 10000 : ℝ) * R * ((1 - R) ^ 2 - (9999 / 10000 : ℝ) * R * d ^ 2) -
            4 * d * (1 - R) ^ 2 * R) * u +
          (ε * (9999 / 10000 : ℝ) ^ 2 - 2 * d) * R ^ 2 * u ^ 2 := by
        dsimp only [u]
        ring
      have hpos_poly : 0 <
          (ε * ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * d ^ 2) ^ 2 - 2 * d * (1 - R) ^ 4) +
          (2 * ε * (9999 / 10000 : ℝ) * R * ((1 - R) ^ 2 - (9999 / 10000 : ℝ) * R * d ^ 2) -
            4 * d * (1 - R) ^ 2 * R) * u +
          (ε * (9999 / 10000 : ℝ) ^ 2 - 2 * d) * R ^ 2 * u ^ 2 := by
        have hu2 : u ^ 2 ≤ (θ₂ ^ 2) ^ 2 := sq_le_sq' (by linarith) hu1
        rw [hR0] at *
        dsimp only [d, ε, θ₂] at hu1 hu2 ⊢
        nlinarith
      linarith
    have hsin_nn : 0 ≤ Real.sin d :=
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp [d]; norm_num) (by dsimp [d]; linarith)).le
    have hε_pos : 0 < ε := by dsimp [ε]; norm_num
    have h1 : 2 * Real.sin d * D t ^ 2 ≤ 2 * d * ((1 - R) ^ 2 + R * t ^ 2) ^ 2 :=
      mul_le_mul (by linarith [hsind]) hsq_ub (sq_nonneg _) (by dsimp only [d]; norm_num)
    have h2 : ε * (((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t - d) ^ 2) *
        ((1 - R) ^ 2 + (9999 / 10000 : ℝ) * R * (t + d) ^ 2)) ≤ ε * D (t - d) * D (t + d) := by
      rw [mul_assoc ε (D (t - d)) (D (t + d))]
      exact mul_le_mul_of_nonneg_left hprod_lb hε_pos.le
    exact (sub_neg.2 (lt_of_le_of_lt h1 (lt_of_lt_of_le halg h2))).le
  have hge : G θ₂ ≤ G |θ| := by
    rw [hG_split θ₂, hG_split |θ|]
    exact add_le_add
      (hanti1 ⟨abs_nonneg θ, hθ⟩ ⟨by dsimp [θ₂]; norm_num, le_rfl⟩ hθ)
      (hanti2 ⟨abs_nonneg θ, hθ⟩ ⟨by dsimp [θ₂]; norm_num, le_rfl⟩ hθ)
  exact (harmonic_dipole_endpoint_ge hR0).trans hge
/-- **Theorem 3 (Pure harmonic positive-part counterexample for every `lam > 0`).**
For every threshold `lam > 0`, there exist a radius `R > 1` and a holomorphic function `F : ℂ → ℂ`
on `Metric.ball 0 R` with `(F 0).re = 0` such that the positive part `f z := max 0 (F z).re` of the
harmonic function `z ↦ (F z).re` is continuous, nonnegative, and subharmonic on `Metric.ball 0 R`,
vanishes at `0`, and strictly violates the radial `[0, lam]`-upcrossing inequality. -/
theorem harmonic_posPart_counterexample_all_lambda (lam : ℝ) (hlam : 0 < lam) :
    ∃ (R : ℝ) (F : ℂ → ℂ),
      1 < R ∧
      DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R) ∧
      (F 0).re = 0 ∧
      SubharmonicOn (fun z => max 0 (F z).re) (Metric.ball (0 : ℂ) R) ∧
      ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        max 0 (F (Complex.exp ((θ : ℂ) * Complex.I))).re) <
        ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          radialUpcrossings (fun z => max 0 (F z).re) lam θ := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := pi_lt_3141593
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set d : ℝ := 1 / 100000
  set D₀ : ℝ := 1 / 100
  set ε : ℝ := 1976 / 100000000
  set ρ : ℝ := 1 - 1 / 10 ^ 24
  have hρ_pos : 0 < ρ := by dsimp [ρ]; norm_num
  have hρ_lt : ρ < 1 := by dsimp [ρ]; norm_num
  set R : ℝ := ρ⁻¹
  have hR_gt : 1 < R := (one_lt_inv₀ hρ_pos).2 hρ_lt
  set u₀ : ℝ := (2 * (D₀ - d) + ε) / (2 * Real.pi)
  have hu₀_lo : (318 / 100000 : ℝ) < u₀ := by
    dsimp only [u₀, D₀, d, ε]
    rw [lt_div_iff₀ h2pi_pos]
    linarith
  have hu₀_hi : u₀ < (319 / 100000 : ℝ) := by
    dsimp only [u₀, D₀, d, ε]
    rw [div_lt_iff₀ h2pi_pos]
    linarith
  set lam₀ : ℝ := 1 - u₀ - 1 / 10 ^ 9
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; linarith
  set scale : ℝ := lam / lam₀
  have hscale_pos : 0 < scale := div_pos hlam hlam₀_pos
  let F₀ : ℂ → ℂ := fun z =>
    holomorphicArc (-D₀) (-d) ((ρ : ℂ) * z) +
      holomorphicArc d D₀ ((ρ : ℂ) * z) +
      ((ε / (2 * Real.pi) : ℝ) : ℂ) * herglotz 0 ((ρ : ℂ) * z) - (u₀ : ℂ)
  let F : ℂ → ℂ := fun z => (scale : ℂ) * F₀ z
  have hmap : Set.MapsTo (fun z : ℂ => (ρ : ℂ) * z) (Metric.ball (0 : ℂ) R)
      (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le]
    exact (mul_lt_mul_of_pos_left hz hρ_pos).trans_eq (mul_inv_cancel₀ hρ_pos.ne')
  have hF₀d : DifferentiableOn ℂ F₀ (Metric.ball (0 : ℂ) R) :=
    ((((differentiableOn_holomorphicArc (-D₀) (-d)).comp
        ((differentiableOn_const _).mul differentiableOn_id) hmap).add
      ((differentiableOn_holomorphicArc d D₀).comp
        ((differentiableOn_const _).mul differentiableOn_id) hmap)).add
      ((differentiableOn_const _).mul
        ((differentiableOn_herglotz 0).comp
          ((differentiableOn_const _).mul differentiableOn_id) hmap))).sub
      (differentiableOn_const _)
  have hFd : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R) :=
    (differentiableOn_const _).mul hF₀d
  have hpolar : ∀ r θ : ℝ, 0 ≤ r → r ≤ 1 →
      (F₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
        (2 * Real.pi)⁻¹ *
          ((∫ φ in (-D₀)..(-d), poissonDiskKernel (ρ * r) (θ - φ)) +
            (∫ φ in d..D₀, poissonDiskKernel (ρ * r) (θ - φ))) +
          (ε / (2 * Real.pi)) * poissonDiskKernel (ρ * r) θ - u₀ := by
    intro r θ hr0 hr1
    have hρr0 : 0 ≤ ρ * r := mul_nonneg hρ_pos.le hr0
    have hρr1 : ρ * r < 1 := by nlinarith
    have hρrabs : |ρ * r| < 1 := by rw [abs_of_nonneg hρr0]; exact hρr1
    have hmz : (ρ : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((ρ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
    have hnw : ‖((ρ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_ray_of_nonneg hρr0]; exact hρr1
    simp only [F₀, hmz, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [re_holomorphicArc_eq_integral (-D₀) (-d) hnw, re_holomorphicArc_eq_integral d D₀ hnw,
      re_herglotz_polar 0 (ρ * r) θ hρrabs, sub_zero,
      intervalIntegral.integral_congr (fun φ _ => re_herglotz_polar φ (ρ * r) θ hρrabs),
      intervalIntegral.integral_congr (fun φ _ => re_herglotz_polar φ (ρ * r) θ hρrabs)]
    ring
  have hF₀0 : (F₀ 0).re = 0 := by
    have := hpolar 0 0 le_rfl zero_le_one
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, poissonDiskKernel, sq, sub_zero,
      add_zero, div_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    rw [this]
    dsimp only [u₀]
    field_simp [hpi_pos.ne']
    ring
  have hF0 : (F 0).re = 0 := by simp [F, hF₀0]
  have hsub : SubharmonicOn (fun z => max 0 (F z).re) (Metric.ball (0 : ℂ) R) := by
    have hcont : ContinuousOn (fun z => max 0 (F z).re) (Metric.ball (0 : ℂ) R) :=
      continuousOn_const.sup (Complex.continuous_re.comp_continuousOn hFd.continuousOn)
    refine ⟨Metric.isOpen_ball, hcont.upperSemicontinuousOn, ?_⟩
    intro z _ r hr hcb
    refine max_le ?_ ?_
    · exact Real.circleAverage_nonneg_of_nonneg fun _ _ => le_max_left 0 _
    · rw [← circleAverage_re_of_differentiableOn hFd hr hcb]
      have hci1 : CircleIntegrable (fun w => (F w).re) z r :=
        ((Complex.continuous_re.comp_continuousOn hFd.continuousOn).mono
          (Metric.sphere_subset_closedBall.trans
            (by simpa [abs_of_pos hr] using hcb))).circleIntegrable'
      have hci2 : CircleIntegrable (fun w => max 0 (F w).re) z r :=
        (hcont.mono (Metric.sphere_subset_closedBall.trans
          (by simpa [abs_of_pos hr] using hcb))).circleIntegrable'
      exact Real.circleAverage_mono hci1 hci2 fun _ _ => le_max_right 0 _
  -- Step 1: Lower bound on the upcrossing integral: 1 ≤ U_lam(f, θ) for |θ| ≤ D₀ - 10⁻¹⁰.
  set dc : ℝ := 1 / 10 ^ 10
  have hhit : ∀ θ : ℝ, |θ| ≤ D₀ - dc →
      (1 : ENNReal) ≤ radialUpcrossings (fun z => max 0 (F z).re) lam θ := by
    intro θ hθ
    suffices hex : ∃ y : ℝ, 0 < y ∧ y < 1 ∧
        lam₀ ≤ (F₀ ((y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re by
      rcases hex with ⟨y, hy0, hy1, hfy⟩
      refine le_iSup₂_of_le (1 : ℕ) ?_ (by simp)
      refine ⟨fun _ => 0, fun _ => y, fun _ => ⟨le_rfl, hy0, hy1⟩,
        fun i j hij => absurd hij (by omega), fun _ => ⟨by simp [hF0], ?_⟩⟩
      refine le_trans ?_ (le_max_right 0 _)
      simp only [F, Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left hfy hscale_pos.le
      rwa [show scale * lam₀ = lam from div_mul_cancel₀ lam hlam₀_pos.ne'] at this
    rcases le_or_gt |θ| (1001 / 100000000 : ℝ) with hin | hout
    · set y : ℝ := 1 - 1 / 40000
      refine ⟨y, by dsimp [y]; norm_num, by dsimp [y]; norm_num, ?_⟩
      rw [hpolar y θ (by dsimp [y]; norm_num) (by dsimp [y]; norm_num)]
      have hex := harmonic_dipole_excess_ge (R := ρ * y) rfl hin
      have hge1 : 1 ≤ (2 * Real.pi)⁻¹ *
          ((∫ φ in (-D₀)..(-d), poissonDiskKernel (ρ * y) (θ - φ)) +
            (∫ φ in d..D₀, poissonDiskKernel (ρ * y) (θ - φ)) +
            ε * poissonDiskKernel (ρ * y) θ) := by
        rw [le_inv_mul_iff₀ h2pi_pos]
        dsimp only [d, D₀, ε] at hex ⊢
        linarith
      have hrewrite : (2 * Real.pi)⁻¹ *
            ((∫ φ in (-D₀)..(-d), poissonDiskKernel (ρ * y) (θ - φ)) +
              (∫ φ in d..D₀, poissonDiskKernel (ρ * y) (θ - φ))) +
            (ε / (2 * Real.pi)) * poissonDiskKernel (ρ * y) θ =
          (2 * Real.pi)⁻¹ *
            ((∫ φ in (-D₀)..(-d), poissonDiskKernel (ρ * y) (θ - φ)) +
              (∫ φ in d..D₀, poissonDiskKernel (ρ * y) (θ - φ)) +
              ε * poissonDiskKernel (ρ * y) θ) := by ring
      rw [hrewrite]
      dsimp only [lam₀]
      linarith
    · -- here 1001 / 10^8 < |θ| ≤ D₀ - 10^-10, so θ is at distance ≥ 10^-10 inside the arc.
      set y : ℝ := 1 - 1 / 10 ^ 32
      have hy0 : 0 < y := by dsimp [y]; norm_num
      have hy1 : y < 1 := by dsimp [y]; norm_num
      refine ⟨y, hy0, hy1, ?_⟩
      rw [hpolar y θ hy0.le hy1.le]
      set R' : ℝ := ρ * y
      have hR'0 : 0 < R' := mul_pos hρ_pos hy0
      have hR'1 : R' < 1 := by nlinarith
      have hR'abs : |R'| < 1 := by rw [abs_of_nonneg hR'0.le]; exact hR'1
      have h1subR' : 1 - R' ≤ (2 / 10 ^ 24 : ℝ) := by dsimp [R', ρ, y]; norm_num
      have hball_in : (∫ ψ in (-dc)..dc, poissonDiskKernel R' ψ) ≤
          (∫ φ in (-D₀)..(-d), poissonDiskKernel R' (θ - φ)) +
            ∫ φ in d..D₀, poissonDiskKernel R' (θ - φ) := by
        rw [integral_poissonDiskKernel_sub hR'abs, integral_poissonDiskKernel_sub hR'abs]
        have hci : ∀ a b, IntervalIntegrable (poissonDiskKernel R') MeasureTheory.volume a b :=
          fun a b => (poissonDiskKernel_continuous hR'abs).intervalIntegrable a b
        rcases le_or_gt 0 θ with hθ0 | hθ0
        · rw [abs_of_nonneg hθ0] at hθ hout
          have hn1 : 0 ≤ ∫ ψ in (θ - -d)..(θ - -D₀), poissonDiskKernel R' ψ :=
            intervalIntegral.integral_nonneg (by dsimp only [D₀, d]; linarith)
              (fun ψ _ => (poissonDiskKernel_pos hR'abs ψ).le)
          have hsub1 : θ - D₀ ≤ -dc := by linarith
          have hsub2 : dc ≤ θ - d := by dsimp [dc, d] at hout ⊢; linarith
          have hs1 := intervalIntegral.integral_add_adjacent_intervals
            (hci (θ - D₀) (-dc)) (hci (-dc) dc)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals
            (hci (θ - D₀) dc) (hci dc (θ - d))
          have hn2 : 0 ≤ ∫ ψ in (θ - D₀)..(-dc), poissonDiskKernel R' ψ :=
            intervalIntegral.integral_nonneg hsub1 (fun ψ _ => (poissonDiskKernel_pos hR'abs ψ).le)
          have hn3 : 0 ≤ ∫ ψ in dc..(θ - d), poissonDiskKernel R' ψ :=
            intervalIntegral.integral_nonneg hsub2 (fun ψ _ => (poissonDiskKernel_pos hR'abs ψ).le)
          have htot_i : (∫ ψ in (θ - D₀)..(-dc), poissonDiskKernel R' ψ) +
              (∫ ψ in (-dc)..dc, poissonDiskKernel R' ψ) +
              (∫ ψ in dc..(θ - d), poissonDiskKernel R' ψ) =
              ∫ ψ in (θ - D₀)..(θ - d), poissonDiskKernel R' ψ := by
            rw [hs1, hs2]
          linarith
        · rw [abs_of_neg hθ0] at hθ hout
          have hn1 : 0 ≤ ∫ ψ in (θ - D₀)..(θ - d), poissonDiskKernel R' ψ :=
            intervalIntegral.integral_nonneg (by dsimp only [D₀, d]; linarith)
              (fun ψ _ => (poissonDiskKernel_pos hR'abs ψ).le)
          have hsub1 : θ - -d ≤ -dc := by norm_num [dc, d] at hout ⊢; linarith
          have hsub2 : dc ≤ θ - -D₀ := by linarith
          have hs1 := intervalIntegral.integral_add_adjacent_intervals
            (hci (θ - -d) (-dc)) (hci (-dc) dc)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals
            (hci (θ - -d) dc) (hci dc (θ - -D₀))
          have hn2 : 0 ≤ ∫ ψ in (θ - -d)..(-dc), poissonDiskKernel R' ψ :=
            intervalIntegral.integral_nonneg hsub1 (fun ψ _ => (poissonDiskKernel_pos hR'abs ψ).le)
          have hn3 : 0 ≤ ∫ ψ in dc..(θ - -D₀), poissonDiskKernel R' ψ :=
            intervalIntegral.integral_nonneg hsub2 (fun ψ _ => (poissonDiskKernel_pos hR'abs ψ).le)
          have htot_i : (∫ ψ in (θ - -d)..(-dc), poissonDiskKernel R' ψ) +
              (∫ ψ in (-dc)..dc, poissonDiskKernel R' ψ) +
              (∫ ψ in dc..(θ - -D₀), poissonDiskKernel R' ψ) =
              ∫ ψ in (θ - -d)..(θ - -D₀), poissonDiskKernel R' ψ := by
            rw [hs1, hs2]
          linarith
      have htail : 2 * Real.pi - 1 / 10 ^ 9 ≤ ∫ ψ in (-dc)..dc, poissonDiskKernel R' ψ := by
        rw [integral_poissonDiskKernel_arc hR'abs (by dsimp [dc]; linarith)
          (by dsimp [dc]; norm_num) (by dsimp [dc]; linarith),
          show (-dc) / 2 = -(dc / 2) by ring, Real.tan_neg, mul_neg, Real.arctan_neg,
          sub_neg_eq_add,
          ← two_mul, show 2 * (2 * Real.arctan (((1 + R') / (1 - R')) * Real.tan (dc / 2))) =
            4 * Real.arctan (((1 + R') / (1 - R')) * Real.tan (dc / 2)) by ring]
        set k' : ℝ := (1 + R') / (1 - R')
        have hk' : (10 ^ 23 : ℝ) ≤ k' := by
          dsimp only [k', R', y, ρ]
          norm_num
        have ht : dc / 2 ≤ Real.tan (dc / 2) :=
          self_le_tan (by dsimp [dc]; norm_num) (by dsimp [dc]; linarith)
        have hprod : (5 * 10 ^ 12 : ℝ) ≤ k' * Real.tan (dc / 2) := by
          have : (10 ^ 23 : ℝ) * (dc / 2) ≤ k' * Real.tan (dc / 2) :=
            mul_le_mul hk' ht (by dsimp [dc]; norm_num) (by linarith)
          dsimp [dc] at this
          linarith
        have hpos' : 0 < k' * Real.tan (dc / 2) := by linarith
        have hinv := Real.arctan_inv_of_pos (x := (k' * Real.tan (dc / 2))⁻¹) (inv_pos.2 hpos')
        rw [inv_inv] at hinv
        have hub := arctan_le_self (inv_nonneg.2 hpos'.le)
        have hinv_le : (k' * Real.tan (dc / 2))⁻¹ ≤ (5 * 10 ^ 12 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hprod
        linarith
      have hdip_nn : 0 ≤ (ε / (2 * Real.pi)) * poissonDiskKernel R' θ :=
        mul_nonneg (by dsimp [ε]; positivity) (poissonDiskKernel_pos hR'abs θ).le
      have hmain : 1 - 1 / 10 ^ 9 ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi - 1 / 10 ^ 9) := by
        rw [le_inv_mul_iff₀ h2pi_pos]
        linarith
      have hmono := mul_le_mul_of_nonneg_left (htail.trans hball_in) (inv_nonneg.2 h2pi_pos.le)
      dsimp only [lam₀]
      linarith
  have hlhs_ge : ENNReal.ofReal (2 * (D₀ - dc)) ≤
      ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
        radialUpcrossings (fun z => max 0 (F z).re) lam θ := by
    set E₁ : Set ℝ := Set.Ico 0 (D₀ - dc)
    set E₂ : Set ℝ := Set.Ico (2 * Real.pi - (D₀ - dc)) (2 * Real.pi)
    have hE1_sub : E₁ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      fun θ hθ => ⟨hθ.1, lt_trans hθ.2 (by dsimp only [D₀, dc]; linarith [hpi_lo])⟩
    have hE2_sub : E₂ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      fun θ hθ => ⟨le_trans (by dsimp only [D₀, dc]; linarith [hpi_lo]) hθ.1, hθ.2⟩
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.2 fun θ h1 h2 => by
      have h1u : θ < D₀ - dc := h1.2
      have h2l : 2 * Real.pi - (D₀ - dc) ≤ θ := h2.1
      dsimp only [D₀, dc] at h1u h2l
      linarith [hpi_lo]
    have h1 : ENNReal.ofReal (D₀ - dc) ≤
        ∫⁻ θ in E₁, radialUpcrossings (fun z => max 0 (F z).re) lam θ := by
      calc ENNReal.ofReal (D₀ - dc)
          = ∫⁻ _ in E₁, (1 : ENNReal) := by simp [E₁, Real.volume_Ico]
        _ ≤ ∫⁻ θ in E₁, radialUpcrossings (fun z => max 0 (F z).re) lam θ :=
            MeasureTheory.setLIntegral_mono' measurableSet_Ico fun θ hθ =>
              hhit θ (by rw [abs_of_nonneg hθ.1]; exact hθ.2.le)
    have h2 : ENNReal.ofReal (D₀ - dc) ≤
        ∫⁻ θ in E₂, radialUpcrossings (fun z => max 0 (F z).re) lam θ := by
      calc ENNReal.ofReal (D₀ - dc)
          = ∫⁻ _ in E₂, (1 : ENNReal) := by
            simp only [MeasureTheory.lintegral_one, MeasureTheory.Measure.restrict_apply,
              MeasurableSet.univ, Set.univ_inter, E₂, Real.volume_Ico]
            congr 1
            ring
        _ ≤ ∫⁻ θ in E₂, radialUpcrossings (fun z => max 0 (F z).re) lam θ :=
            MeasureTheory.setLIntegral_mono' measurableSet_Ico fun θ hθ => by
              have hper : radialUpcrossings (fun z => max 0 (F z).re) lam θ =
                  radialUpcrossings (fun z => max 0 (F z).re) lam (θ - 2 * Real.pi) := by
                have hexp := exp_sub_int_two_pi θ 1
                simp only [Int.cast_one, one_mul] at hexp
                simp only [radialUpcrossings, HasRadialUpcrossings, hexp]
              rw [hper]
              refine hhit (θ - 2 * Real.pi) (abs_le.2 ?_)
              have hθ1 : 2 * Real.pi - (D₀ - dc) ≤ θ := hθ.1
              have hθ2 : θ < 2 * Real.pi := hθ.2
              have hdpos : 0 < D₀ - dc := by dsimp only [D₀, dc]; norm_num
              exact ⟨by linarith, by linarith⟩
    have hunion : (∫⁻ θ in E₁, radialUpcrossings (fun z => max 0 (F z).re) lam θ) +
          (∫⁻ θ in E₂, radialUpcrossings (fun z => max 0 (F z).re) lam θ) ≤
        ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          radialUpcrossings (fun z => max 0 (F z).re) lam θ := by
      rw [← MeasureTheory.lintegral_union measurableSet_Ico hdisj]
      exact MeasureTheory.lintegral_mono_set (Set.union_subset hE1_sub hE2_sub)
    calc ENNReal.ofReal (2 * (D₀ - dc))
        = ENNReal.ofReal (D₀ - dc) + ENNReal.ofReal (D₀ - dc) := by
          rw [← ENNReal.ofReal_add (by dsimp [D₀, dc]; norm_num)
            (by dsimp [D₀, dc]; norm_num), two_mul]
      _ ≤ _ := (add_le_add h1 h2).trans hunion
  -- Step 2: Collar upper bound on the boundary L¹ integral of max 0 (F₀ (e^{iθ})).re.
  have hrhs_lt : lam⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
      max 0 (F (Complex.exp ((θ : ℂ) * Complex.I))).re) < 2 * (D₀ - dc) := by
    have hscale_out : lam⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
          max 0 (F (Complex.exp ((θ : ℂ) * Complex.I))).re) =
        lam₀⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          max 0 (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re := by
      have heq : (fun θ : ℝ => max 0 (F (Complex.exp ((θ : ℂ) * Complex.I))).re) =
          fun θ : ℝ => scale * max 0 (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re := by
        ext θ
        simp only [F, Complex.re_ofReal_mul, mul_max_of_nonneg _ _ hscale_pos.le, mul_zero]
      rw [heq, intervalIntegral.integral_const_mul, ← mul_assoc]
      have hsc : lam⁻¹ * scale = lam₀⁻¹ := by
        dsimp only [scale]; field_simp [hlam.ne', hlam₀_pos.ne']
      rw [hsc]
    rw [hscale_out]
    have hρabs : |ρ| < 1 := by rw [abs_of_nonneg hρ_pos.le]; exact hρ_lt
    let A : ℝ → ℝ := fun θ => (2 * Real.pi)⁻¹ *
      ((∫ φ in (-D₀)..(-d), poissonDiskKernel ρ (θ - φ)) +
        ∫ φ in d..D₀, poissonDiskKernel ρ (θ - φ))
    let B : ℝ → ℝ := fun θ => (ε / (2 * Real.pi)) * poissonDiskKernel ρ θ
    have hperA : Function.Periodic A (2 * Real.pi) := fun θ => by
      dsimp only [A]
      simp [show ∀ φ, θ + 2 * Real.pi - φ = (θ - φ) + 2 * Real.pi by intro φ; ring,
        poissonDiskKernel_periodic ρ ( _ )]
    have hcontA : Continuous A := by
      have heq : A = fun θ : ℝ =>
          (holomorphicArc (-D₀) (-d) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
            (holomorphicArc d D₀ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
        ext θ
        have hnw : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
          rw [norm_ray_of_nonneg hρ_pos.le]; exact hρ_lt
        rw [re_holomorphicArc_eq_integral _ _ hnw, re_holomorphicArc_eq_integral _ _ hnw,
          intervalIntegral.integral_congr (fun φ _ => re_herglotz_polar φ ρ θ hρabs),
          intervalIntegral.integral_congr (fun φ _ => re_herglotz_polar φ ρ θ hρabs)]
        dsimp only [A]
        ring
      rw [heq]
      have hce : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hmem : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
        fun θ => by simp [abs_of_pos hρ_pos, hρ_lt]
      exact (Complex.continuous_re.comp
        ((differentiableOn_holomorphicArc (-D₀) (-d)).continuousOn.comp_continuous hce hmem)).add
        (Complex.continuous_re.comp
          ((differentiableOn_holomorphicArc d D₀).continuousOn.comp_continuous hce hmem))
    have hcontB : Continuous B :=
      continuous_const.mul (poissonDiskKernel_continuous hρabs)
    have hA_le_one : ∀ θ : ℝ, A θ ≤ 1 := by
      intro θ
      dsimp only [A]
      rw [inv_mul_le_iff₀ h2pi_pos, mul_one]
      have hci : ∀ a b, IntervalIntegrable (fun φ => poissonDiskKernel ρ (θ - φ))
          MeasureTheory.volume a b := fun a b =>
        ((poissonDiskKernel_continuous hρabs).comp
          (continuous_const.sub continuous_id)).intervalIntegrable a b
      have h1 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) (-D₀))
        (hci (-D₀) (-d))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) (-d))
        (hci (-d) d)).symm
      have h3 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) d)
        (hci d D₀)).symm
      have h4 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) D₀)
        (hci D₀ Real.pi)).symm
      have hn : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ φ in a..b, poissonDiskKernel ρ (θ - φ) :=
        fun a b hab => intervalIntegral.integral_nonneg hab
          (fun φ _ => (poissonDiskKernel_pos hρabs _).le)
      have h1n := hn (-Real.pi) (-D₀) (by dsimp [D₀]; linarith)
      have h2n := hn (-d) d (by dsimp [d]; norm_num)
      have h4n := hn D₀ Real.pi (by dsimp [D₀]; linarith)
      have hfull : (∫ φ in (-Real.pi)..Real.pi, poissonDiskKernel ρ (θ - φ)) = 2 * Real.pi := by
        rw [integral_poissonDiskKernel_sub hρabs]
        have hsh := (poissonDiskKernel_periodic ρ).intervalIntegral_add_eq (θ - Real.pi) 0
        rw [show θ - -Real.pi = (θ - Real.pi) + 2 * Real.pi by ring,
          integral_poissonDiskKernel_add_two_pi hρabs]
      linarith
    have hA_off : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        (|θ| ≤ d - dc ∨ D₀ + dc ≤ |θ|) → max 0 (A θ - u₀) = 0 := by
      intro θ hθ hoff
      refine max_eq_left ?_
      have hpt : ∀ φ : ℝ, (φ ∈ Set.Icc (-D₀) (-d) ∨ φ ∈ Set.Icc d D₀) →
          poissonDiskKernel ρ (θ - φ) ≤ (1 / 100 : ℝ) := by
        intro φ hφ
        have hdist1 : dc ≤ |θ - φ| := by
          rcases hoff with hsmall | hlarge
          · have habsθ := abs_le.1 hsmall
            rcases hφ with hφl | hφr
            · have : dc ≤ θ - φ := by linarith [habsθ.1, hφl.2]
              exact this.trans (le_abs_self _)
            · have : dc ≤ φ - θ := by linarith [habsθ.2, hφr.1]
              exact this.trans (by rw [← abs_neg (θ - φ), neg_sub]; exact le_abs_self _)
          · have hφabs : |φ| ≤ D₀ := by
              rcases hφ with hφl | hφr
              · rw [abs_le]; exact ⟨hφl.1, by dsimp [d, D₀] at hφl ⊢; linarith [hφl.2]⟩
              · rw [abs_le]; exact ⟨by dsimp [d, D₀] at hφr ⊢; linarith [hφr.1], hφr.2⟩
            have htri : |θ| ≤ |θ - φ| + |φ| := by
              simpa using abs_add_le (θ - φ) φ
            linarith
        have hdist2 : |θ - φ| ≤ 2 * Real.pi - dc := by
          have hφabs : |φ| ≤ D₀ := by
            rcases hφ with hφl | hφr
            · rw [abs_le]; exact ⟨hφl.1, by dsimp [d, D₀] at hφl ⊢; linarith [hφl.2]⟩
            · rw [abs_le]; exact ⟨by dsimp [d, D₀] at hφr ⊢; linarith [hφr.1], hφr.2⟩
          have hθabs : |θ| ≤ Real.pi := abs_le.2 hθ
          have htri : |θ - φ| ≤ |θ| + |φ| := by simpa [sub_eq_add_neg] using abs_add_le θ (-φ)
          dsimp [D₀, dc] at hφabs ⊢
          linarith
        have hcos : dc ^ 2 / 4 ≤ 1 - Real.cos (θ - φ) := by
          rw [← Real.cos_abs (θ - φ)]
          exact one_sub_cos_ge_of_mem (by dsimp [dc]; norm_num) (by dsimp [dc]; norm_num)
            hdist1 hdist2
        rw [poissonDiskKernel, div_le_iff₀ (poissonDiskKernel_denom_pos hρabs _)]
        have hden : 2 * ρ * (dc ^ 2 / 4) ≤ 1 + ρ ^ 2 - 2 * ρ * Real.cos (θ - φ) := by
          have : 1 + ρ ^ 2 - 2 * ρ * Real.cos (θ - φ) =
              (1 - ρ) ^ 2 + 2 * ρ * (1 - Real.cos (θ - φ)) := by ring
          rw [this]
          nlinarith [sq_nonneg (1 - ρ)]
        dsimp [ρ, dc] at hden ⊢
        nlinarith
      have hci : ∀ a b, IntervalIntegrable (fun φ => poissonDiskKernel ρ (θ - φ))
          MeasureTheory.volume a b := fun a b =>
        ((poissonDiskKernel_continuous hρabs).comp
          (continuous_const.sub continuous_id)).intervalIntegrable a b
      have hi1 : (∫ φ in (-D₀)..(-d), poissonDiskKernel ρ (θ - φ)) ≤
          (D₀ - d) * (1 / 100) := by
        calc (∫ φ in (-D₀)..(-d), poissonDiskKernel ρ (θ - φ))
            ≤ ∫ _ in (-D₀)..(-d), (1 / 100 : ℝ) :=
              intervalIntegral.integral_mono_on (by dsimp [D₀, d]; norm_num) (hci _ _)
                intervalIntegrable_const (fun φ hφ => hpt φ (Or.inl hφ))
          _ = (D₀ - d) * (1 / 100) := by norm_num [D₀, d]
      have hi2 : (∫ φ in d..D₀, poissonDiskKernel ρ (θ - φ)) ≤ (D₀ - d) * (1 / 100) := by
        calc (∫ φ in d..D₀, poissonDiskKernel ρ (θ - φ))
            ≤ ∫ _ in d..D₀, (1 / 100 : ℝ) :=
              intervalIntegral.integral_mono_on (by dsimp [D₀, d]; norm_num) (hci _ _)
                intervalIntegrable_const (fun φ hφ => hpt φ (Or.inr hφ))
          _ = (D₀ - d) * (1 / 100) := by norm_num [D₀, d]
      have hA_ub : A θ ≤ (1 / 1000 : ℝ) := by
        dsimp only [A]
        rw [inv_mul_le_iff₀ h2pi_pos]
        dsimp [D₀, d] at hi1 hi2
        linarith
      linarith
    have hint_split : (∫ θ in (0 : ℝ)..2 * Real.pi,
          max 0 (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤
        (∫ θ in (-Real.pi)..Real.pi, max 0 (A θ - u₀)) + ε := by
      have hpt : ∀ θ : ℝ, max 0 (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re ≤
          max 0 (A θ - u₀) + B θ := by
        intro θ
        have hp := hpolar 1 θ zero_le_one le_rfl
        simp only [Complex.ofReal_one, one_mul, one_mul] at hp
        have hAB : (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re = A θ + B θ - u₀ := by
          rw [hp]; dsimp only [A, B]; ring
        rw [hAB]
        have hBp : 0 ≤ B θ := mul_nonneg (by dsimp [ε]; positivity)
          (poissonDiskKernel_pos hρabs θ).le
        exact max_le (add_nonneg (le_max_left 0 _) hBp) (by linarith [le_max_right 0 (A θ - u₀)])
      have hcf : Continuous (fun θ : ℝ => max 0 (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re) :=
        continuous_const.sup (Complex.continuous_re.comp
          (hF₀d.continuousOn.comp_continuous
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
            (fun θ => by simp [hR_gt])))
      have hcA0 : Continuous (fun θ : ℝ => max 0 (A θ - u₀)) :=
        continuous_const.sup (hcontA.sub continuous_const)
      have hle : (∫ θ in (0 : ℝ)..2 * Real.pi,
            max 0 (F₀ (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤
          ∫ θ in (0 : ℝ)..2 * Real.pi, (max 0 (A θ - u₀) + B θ) :=
        intervalIntegral.integral_mono_on h2pi_pos.le
          (hcf.intervalIntegrable 0 (2 * Real.pi))
          ((hcA0.intervalIntegrable 0 (2 * Real.pi)).add
            (hcontB.intervalIntegrable 0 (2 * Real.pi))) (fun θ _ => hpt θ)
      rw [intervalIntegral.integral_add (hcA0.intervalIntegrable 0 (2 * Real.pi))
        (hcontB.intervalIntegrable 0 (2 * Real.pi))] at hle
      have hintB : (∫ θ in (0 : ℝ)..2 * Real.pi, B θ) = ε := by
        dsimp only [B]
        rw [intervalIntegral.integral_const_mul, integral_poissonDiskKernel_two_pi hρabs]
        field_simp [hpi_pos.ne']
      have hperA0 : Function.Periodic (fun θ : ℝ => max 0 (A θ - u₀)) (2 * Real.pi) :=
        fun θ => by simp [hperA θ]
      have hsh := hperA0.intervalIntegral_add_eq 0 (-Real.pi)
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
      linarith
    have hintA : (∫ θ in (-Real.pi)..Real.pi, max 0 (A θ - u₀)) ≤
        (1 - u₀) * (2 * (D₀ - d + 2 * dc)) := by
      let gA : ℝ → ℝ := fun θ => max 0 (A θ - u₀)
      have hci : ∀ a b, IntervalIntegrable gA MeasureTheory.volume a b := fun a b =>
        (continuous_const.sup (hcontA.sub continuous_const)).intervalIntegrable a b
      set a₁ : ℝ := -(D₀ + dc)
      set a₂ : ℝ := -(d - dc)
      set a₃ : ℝ := d - dc
      set a₄ : ℝ := D₀ + dc
      have hs1 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) a₁)
        (hci a₁ a₂)).symm
      have hs2 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) a₂)
        (hci a₂ a₃)).symm
      have hs3 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) a₃)
        (hci a₃ a₄)).symm
      have hs4 := (intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) a₄)
        (hci a₄ Real.pi)).symm
      have hz1 : (∫ θ in (-Real.pi)..a₁, gA θ) = 0 := by
        have : (∫ θ in (-Real.pi)..a₁, gA θ) = ∫ _ in (-Real.pi)..a₁, (0 : ℝ) :=
          intervalIntegral.integral_congr fun θ hθ => by
            rw [Set.uIcc_of_le (by dsimp [a₁, D₀, dc]; linarith)] at hθ
            exact hA_off θ ⟨hθ.1, by dsimp [a₁, D₀, dc] at hθ; linarith [hθ.2]⟩
              (Or.inr (by
                have hnp : θ ≤ 0 := by dsimp only [a₁, D₀, dc] at hθ; linarith [hθ.2]
                rw [abs_of_nonpos hnp]; dsimp only [a₁] at hθ; linarith [hθ.2]))
        simp [this]
      have hz3 : (∫ θ in a₂..a₃, gA θ) = 0 := by
        have : (∫ θ in a₂..a₃, gA θ) = ∫ _ in a₂..a₃, (0 : ℝ) :=
          intervalIntegral.integral_congr fun θ hθ => by
            rw [Set.uIcc_of_le (by dsimp [a₂, a₃, d, dc]; norm_num)] at hθ
            exact hA_off θ ⟨by dsimp [a₂, d, dc] at hθ; linarith [hθ.1],
              by dsimp [a₃, d, dc] at hθ; linarith [hθ.2]⟩
              (Or.inl (abs_le.2 ⟨hθ.1, hθ.2⟩))
        simp [this]
      have hz5 : (∫ θ in a₄..Real.pi, gA θ) = 0 := by
        have : (∫ θ in a₄..Real.pi, gA θ) = ∫ _ in a₄..Real.pi, (0 : ℝ) :=
          intervalIntegral.integral_congr fun θ hθ => by
            rw [Set.uIcc_of_le (by norm_num [a₄, D₀, dc]; linarith [hpi_lo])] at hθ
            have hp' : 0 ≤ θ := by norm_num [a₄, D₀, dc] at hθ; linarith [hθ.1]
            exact hA_off θ ⟨by linarith [hθ.1, hpi_pos], hθ.2⟩
              (Or.inr (by rw [abs_of_nonneg hp']; norm_num [a₄, D₀, dc] at hθ ⊢; linarith [hθ.1]))
        simp [this]
      have hcap : ∀ θ : ℝ, gA θ ≤ 1 - u₀ := fun θ =>
        max_le (by linarith) (by linarith [hA_le_one θ])
      have hb2 : (∫ θ in a₁..a₂, gA θ) ≤ (1 - u₀) * (D₀ - d + 2 * dc) := by
        calc (∫ θ in a₁..a₂, gA θ)
            ≤ ∫ _ in a₁..a₂, (1 - u₀) :=
              intervalIntegral.integral_mono_on (by dsimp [a₁, a₂, D₀, d, dc]; norm_num)
                (hci a₁ a₂) intervalIntegrable_const (fun θ _ => hcap θ)
          _ = (1 - u₀) * (D₀ - d + 2 * dc) := by simp [a₁, a₂]; ring
      have hb4 : (∫ θ in a₃..a₄, gA θ) ≤ (1 - u₀) * (D₀ - d + 2 * dc) := by
        calc (∫ θ in a₃..a₄, gA θ)
            ≤ ∫ _ in a₃..a₄, (1 - u₀) :=
              intervalIntegral.integral_mono_on (by dsimp [a₃, a₄, D₀, d, dc]; norm_num)
                (hci a₃ a₄) intervalIntegrable_const (fun θ _ => hcap θ)
          _ = (1 - u₀) * (D₀ - d + 2 * dc) := by simp [a₃, a₄]; ring
      linarith
    rw [inv_mul_lt_iff₀ hlam₀_pos]
    have hnum_lt : (1 - u₀) * (2 * (D₀ - d + 2 * dc)) + ε < lam₀ * (2 * (D₀ - dc)) := by
      dsimp only [lam₀, D₀, d, dc, ε]
      linarith
    linarith
  refine ⟨R, F, hR_gt, hFd, hF0, hsub, lt_of_lt_of_le ?_ hlhs_ge⟩
  exact ENNReal.ofReal_lt_ofReal_iff (by dsimp [D₀, dc]; norm_num) |>.2 hrhs_lt

/-! ## Section 7: Poisson Majorization, Weak-Type `(1, 1)` Bound, and Exact Constant Duality -/

private lemma uscOn_restrict {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X}
    (hf : UpperSemicontinuousOn f s) : UpperSemicontinuous (fun x : s => f x.1) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [isOpen_induced_iff]
  have h : ∀ x : X, ∀ _ : x ∈ s, ∀ _ : f x < y,
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ V ∩ s, f z < y := fun x hx hxy => by
    rcases mem_nhdsWithin.1 (hf x hx y hxy) with ⟨V, hVo, hxV, hVs⟩
    exact ⟨V, hVo, hxV, hVs⟩
  refine ⟨⋃ (x : X) (hx : x ∈ s) (hxy : f x < y), (h x hx hxy).choose,
    isOpen_iUnion fun x => isOpen_iUnion fun hx => isOpen_iUnion fun hxy =>
      (h x hx hxy).choose_spec.1, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.mem_iUnion]
  exact ⟨fun ⟨z, hz, hzy, hxz⟩ => (h z hz hzy).choose_spec.2.2 x ⟨hxz, hx⟩,
    fun hxy => ⟨x, hx, hxy, (h x hx hxy).choose_spec.2.1⟩⟩

private lemma uscOn_exists_isMaxOn {f : ℂ → ℝ} {s : Set ℂ} (hs : IsCompact s) (hne : s.Nonempty)
    (hf : UpperSemicontinuousOn f s) : ∃ z ∈ s, IsMaxOn f s z := by
  have husc := upperSemicontinuous_iff_isOpen_preimage.1 (uscOn_restrict hf)
  have hopen : ∀ y : ℝ, ∃ V : Set ℂ, IsOpen V ∧ {w ∈ s | f w < y} = V ∩ s := fun y => by
    rcases isOpen_induced_iff.1 (husc y) with ⟨V, hVo, hVe⟩
    refine ⟨V, hVo, ?_⟩
    ext w
    by_cases hw : w ∈ s
    · have := Set.ext_iff.1 hVe ⟨w, hw⟩
      simpa [hw] using this.symm
    · simp [hw]
  have hbdd : BddAbove (f '' s) := by
    choose V hVo hVe using fun x : ℂ => hopen (f x + 1)
    obtain ⟨t, hts, hcov⟩ := hs.elim_nhds_subcover V fun x hx =>
      (hVo x).mem_nhds (((Set.ext_iff.1 (hVe x) x).1 ⟨hx, by linarith⟩).1)
    rcases hne with ⟨z₀, hz₀⟩
    refine ⟨(insert z₀ t).sup' (Finset.insert_nonempty z₀ t) (fun x => f x + 1), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rcases Set.mem_iUnion₂.1 (hcov hw) with ⟨x, hxt, hwx⟩
    have hlt : f w < f x + 1 := ((Set.ext_iff.1 (hVe x) w).2 ⟨hwx, hw⟩).2
    exact hlt.le.trans (Finset.le_sup' (fun u => f u + 1) (Finset.mem_insert_of_mem hxt))
  set M : ℝ := sSup (f '' s)
  have hle : ∀ w ∈ s, f w ≤ M := fun w hw => le_csSup hbdd ⟨w, hw, rfl⟩
  by_contra hno
  have hlt : ∀ w ∈ s, f w < M := fun w hw =>
    lt_of_le_of_ne (hle w hw) fun heq => hno ⟨w, hw, fun u hu => heq ▸ hle u hu⟩
  choose W hWo hWe using fun x : ℂ => hopen ((f x + M) / 2)
  obtain ⟨t, hts, hcov⟩ := hs.elim_nhds_subcover W fun x hx =>
    (hWo x).mem_nhds (((Set.ext_iff.1 (hWe x) x).1 ⟨hx, by linarith [hlt x hx]⟩).1)
  have hne_t : t.Nonempty := by
    rcases hne with ⟨z₀, hz₀⟩
    rcases Set.mem_iUnion₂.1 (hcov hz₀) with ⟨x, hxt, _⟩
    exact ⟨x, hxt⟩
  set B : ℝ := t.sup' hne_t (fun x => (f x + M) / 2)
  have hBM : B < M := (Finset.sup'_lt_iff hne_t).2 fun x hxt => by linarith [hlt x (hts x hxt)]
  have hMB : M ≤ B := csSup_le (hne.image f) (by
    rintro _ ⟨w, hw, rfl⟩
    rcases Set.mem_iUnion₂.1 (hcov hw) with ⟨x, hxt, hwx⟩
    have hwlt : f w < (f x + M) / 2 := ((Set.ext_iff.1 (hWe x) w).2 ⟨hwx, hw⟩).2
    exact hwlt.le.trans (Finset.le_sup' (fun u => (f u + M) / 2) hxt))
  linarith

private lemma usc_nonneg_bdd_and_integrable {U : Set ℂ} {f : ℂ → ℝ}
    (hU : IsOpen U) (husc : UpperSemicontinuousOn f U) (hnn : ∀ z ∈ U, 0 ≤ f z)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hcb : Metric.closedBall c r ⊆ U) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall c r, f z ≤ M) ∧
      Measurable (fun z : Metric.closedBall c r => f z.1) ∧
      CircleIntegrable f c r := by
  have _ := hU
  have hcomp : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  obtain ⟨zM, _, hzM⟩ := uscOn_exists_isMaxOn hcomp (Metric.nonempty_closedBall.2 hr)
    (husc.mono hcb)
  set M : ℝ := max 0 (f zM)
  have hM : ∀ z ∈ Metric.closedBall c r, f z ≤ M := fun z hz =>
    (hzM hz).trans (le_max_right 0 _)
  have husc_sub : UpperSemicontinuous (fun z : Metric.closedBall c r => f z.1) :=
    uscOn_restrict (husc.mono hcb)
  have hmeas : Measurable (fun z : Metric.closedBall c r => f z.1) := husc_sub.measurable
  have hci : CircleIntegrable f c r := by
    rw [CircleIntegrable]
    have hcm : Continuous (fun θ : ℝ =>
        (⟨circleMap c r θ, Metric.sphere_subset_closedBall (by simp [abs_of_nonneg hr])⟩ :
          Metric.closedBall c r)) :=
      (continuous_circleMap c r).subtype_mk _
    have hm : Measurable (fun θ : ℝ => f (circleMap c r θ)) := hmeas.comp hcm.measurable
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    refine (MeasureTheory.integrable_const M).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    have hmem : circleMap c r θ ∈ Metric.closedBall c r :=
      Metric.sphere_subset_closedBall (by simp [abs_of_nonneg hr])
    rw [Real.norm_of_nonneg (hnn _ (hcb hmem))]
    exact hM _ hmem
  exact ⟨⟨M, le_max_left 0 _, hM⟩, hmeas, hci⟩

/-- Upper-semicontinuous subharmonic maximum principle on closed discs. -/
private lemma subharmonic_max_principle {U : Set ℂ} {v : ℂ → ℝ}
    (hU : IsOpen U) (husc : UpperSemicontinuousOn v U)
    (hmean : ∀ z ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ U →
      CircleIntegrable v z r ∧ v z ≤ Real.circleAverage v z r)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall c R ⊆ U)
    {B : ℝ} (hbdry : ∀ z ∈ Metric.sphere c R, v z ≤ B) :
    ∀ z ∈ Metric.closedBall c R, v z ≤ B := by
  have _ := hU
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := uscOn_exists_isMaxOn (isCompact_closedBall c R)
    (Metric.nonempty_closedBall.2 hR.le) (husc.mono hcb)
  set M : ℝ := v z₀
  suffices hMB : M ≤ B from fun z hz => (hz₀_max hz).trans hMB
  by_contra hgt
  have hBM : B < M := lt_of_not_ge hgt
  have hz₀_ball : z₀ ∈ Metric.ball c R := by
    rcases eq_or_lt_of_le (Metric.mem_closedBall.1 hz₀_mem) with heq | hlt
    · exfalso
      exact not_le_of_gt hBM (hbdry z₀ heq)
    · exact hlt
  set S : Set ℂ := {z ∈ Metric.ball c R | v z = M}
  have hS_ne : S.Nonempty := ⟨z₀, hz₀_ball, rfl⟩
  have hS_closed : IsClosed ((Subtype.val : Metric.ball c R → ℂ) ⁻¹' S) := by
    have heq : (Subtype.val : Metric.ball c R → ℂ) ⁻¹' S =
        {w : Metric.ball c R | M ≤ v w.1} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, w.2, true_and]
      exact ⟨fun h => h.ge, fun h => le_antisymm (hz₀_max (Metric.ball_subset_closedBall w.2)) h⟩
    rw [heq]
    have husc_b : UpperSemicontinuous (fun w : Metric.ball c R => v w.1) :=
      uscOn_restrict (husc.mono (Metric.ball_subset_closedBall.trans hcb))
    rw [← isOpen_compl_iff]
    have ho := upperSemicontinuous_iff_isOpen_preimage.1 husc_b M
    convert ho using 1
    ext w; simp
  have hS_open : IsOpen ((Subtype.val : Metric.ball c R → ℂ) ⁻¹' S) := by
    rw [Metric.isOpen_iff]
    intro ⟨z, hz⟩ hzS
    have hvz : v z = M := hzS.2
    set ρ : ℝ := R - dist z c
    have hρ : 0 < ρ := sub_pos.2 (Metric.mem_ball.1 hz)
    refine ⟨ρ, hρ, fun ⟨w, hw⟩ hdw => ?_⟩
    change w ∈ S
    refine ⟨hw, ?_⟩
    set r : ℝ := dist w z
    have hr_lt : r < ρ := hdw
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ r) with hr0 | hr_pos
    · have hwz : w = z := dist_eq_zero.1 hr0.symm
      rw [hwz, hvz]
    · by_contra hne
      have hlt_w : v w < M := lt_of_le_of_ne (hz₀_max (Metric.ball_subset_closedBall hw)) hne
      have hcb_zr : Metric.closedBall z r ⊆ Metric.ball c R := fun u hu => by
        rw [Metric.mem_ball]
        calc dist u c ≤ dist u z + dist z c := dist_triangle u z c
          _ ≤ r + dist z c := by linarith [Metric.mem_closedBall.1 hu]
          _ < ρ + dist z c := by linarith
          _ = R := sub_add_cancel R (dist z c)
      obtain ⟨hci, hmv⟩ := hmean z (hcb (Metric.ball_subset_closedBall hz)) r hr_pos
        (hcb_zr.trans (Metric.ball_subset_closedBall.trans hcb))
      set ε : ℝ := (M - v w) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hnhd := husc w (hcb (Metric.ball_subset_closedBall hw)) (M - ε)
        (by dsimp [ε]; linarith)
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnhd
      rcases hnhd with ⟨δ₁, hδ₁, hδ₁_lt⟩
      -- Choose θ₀ with circleMap z r θ₀ = w, shift to an interior angle in (0, 2π).
      have hws : w ∈ Metric.sphere z r := Metric.mem_sphere.2 rfl
      have hunit : ‖(w - z) / (r : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_of_nonneg hr_pos.le, dist_eq_norm] at *
        exact div_self hr_pos.ne'
      set θ₀ : ℝ := Complex.arg ((w - z) / (r : ℂ))
      have hcm₀ : circleMap z r θ₀ = w := by
        simp only [circleMap]
        have he := Complex.norm_mul_exp_arg_mul_I ((w - z) / (r : ℂ))
        rw [hunit, Complex.ofReal_one, one_mul] at he
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
        calc z + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)
            = z + (r : ℂ) * ((w - z) / (r : ℂ)) := by rw [he]
          _ = w := by field_simp [hrc]; ring
      have hcont_cm : Continuous (circleMap z r) :=
        (continuous_circleMap z r)
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.continuousAt_iff.1 (hcont_cm.continuousAt (x := θ₀))
        δ₁ hδ₁
      set η : ℝ := min (δ₂ / 2) (Real.pi / 2)
      have hη : 0 < η := lt_min (by linarith) (by positivity)
      have hlow : ∀ θ ∈ Set.Icc (θ₀ - η) (θ₀ + η), v (circleMap z r θ) ≤ M - ε := by
        intro θ hθ
        have hdθ : dist θ θ₀ < δ₂ := by
          rw [Real.dist_eq, abs_lt]
          have : η ≤ δ₂ / 2 := min_le_left _ _
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hdw' : dist (circleMap z r θ) w < δ₁ := by
          rw [← hcm₀]
          exact hδ₂_sub hdθ
        have hmemU : circleMap z r θ ∈ U :=
          hcb (Metric.ball_subset_closedBall
            (hcb_zr (Metric.sphere_subset_closedBall (circleMap_mem_sphere _ hr_pos.le _))))
        exact (hδ₁_lt ⟨hdw', hmemU⟩).le
      have hshift_avg := Real.circleAverage_eq_integral_add (f := v) (c := z) (R := r) (θ₀ - η)
      rw [smul_eq_mul] at hshift_avg
      have hci_shift : ∀ a b : ℝ,
          a ∈ Set.Icc (θ₀ - η) (θ₀ - η + 2 * Real.pi) →
          b ∈ Set.Icc (θ₀ - η) (θ₀ - η + 2 * Real.pi) →
          IntervalIntegrable (fun θ => v (circleMap z r θ)) MeasureTheory.volume a b := by
        have hper : Function.Periodic (fun θ => v (circleMap z r θ)) (2 * Real.pi) :=
          fun θ => congrArg v (periodic_circleMap z r θ)
        exact fun a b _ _ => hper.intervalIntegrable₀ Real.two_pi_pos.ne' hci a b
      have hmid_mem : θ₀ + η ∈ Set.Icc (θ₀ - η) (θ₀ - η + 2 * Real.pi) :=
        ⟨by linarith, by linarith [min_le_right (δ₂ / 2) (Real.pi / 2), Real.pi_pos]⟩
      have hleft_mem : θ₀ - η ∈ Set.Icc (θ₀ - η) (θ₀ - η + 2 * Real.pi) :=
        ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have hright_mem : θ₀ - η + 2 * Real.pi ∈ Set.Icc (θ₀ - η) (θ₀ - η + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], le_rfl⟩
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hci_shift _ _ hleft_mem hmid_mem) (hci_shift _ _ hmid_mem hright_mem)).symm
      have hi1 : (∫ θ in (θ₀ - η)..(θ₀ + η), v (circleMap z r θ)) ≤ (M - ε) * (2 * η) := by
        calc (∫ θ in (θ₀ - η)..(θ₀ + η), v (circleMap z r θ))
            ≤ ∫ _ in (θ₀ - η)..(θ₀ + η), (M - ε) :=
              intervalIntegral.integral_mono_on (by linarith)
                (hci_shift _ _ hleft_mem hmid_mem) intervalIntegrable_const
                (fun θ hθ => hlow θ hθ)
          _ = (M - ε) * (2 * η) := by simp; ring
      have hi2 : (∫ θ in (θ₀ + η)..(θ₀ - η + 2 * Real.pi), v (circleMap z r θ)) ≤
          M * (2 * Real.pi - 2 * η) := by
        calc (∫ θ in (θ₀ + η)..(θ₀ - η + 2 * Real.pi), v (circleMap z r θ))
            ≤ ∫ _ in (θ₀ + η)..(θ₀ - η + 2 * Real.pi), M :=
              intervalIntegral.integral_mono_on
                (by linarith [min_le_right (δ₂ / 2) (Real.pi / 2), Real.pi_pos])
                (hci_shift _ _ hmid_mem hright_mem) intervalIntegrable_const
                (fun θ _ => hz₀_max (Metric.ball_subset_closedBall
                  (hcb_zr (Metric.sphere_subset_closedBall (circleMap_mem_sphere _ hr_pos.le _)))))
          _ = M * (2 * Real.pi - 2 * η) := by simp; ring
      have havg_lt : Real.circleAverage v z r < M := by
        have h2p : 0 < 2 * Real.pi := by positivity
        have hshift_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, v (circleMap z r (θ + (θ₀ - η)))) =
            ∫ θ in (θ₀ - η)..(θ₀ - η + 2 * Real.pi), v (circleMap z r θ) := by
          simpa [zero_add, add_comm (2 * Real.pi) (θ₀ - η)] using
            intervalIntegral.integral_comp_add_right (fun θ => v (circleMap z r θ)) (θ₀ - η)
              (a := 0) (b := 2 * Real.pi)
        rw [hshift_avg, hshift_eq, inv_mul_lt_iff₀ h2p]
        nlinarith
      linarith [hvz, hmv]
  -- Connectedness of ball c R forces v = M on the entire open disc ball c R.
  have hconn : IsPreconnected (Set.univ : Set (Metric.ball c R)) := by
    let _ : PreconnectedSpace (Metric.ball c R) :=
      Subtype.preconnectedSpace (convex_ball c R).isPreconnected
    exact isPreconnected_univ
  have hall : ∀ z ∈ Metric.ball c R, v z = M := by
    have hclop : IsClopen ((Subtype.val : Metric.ball c R → ℂ) ⁻¹' S) := ⟨hS_closed, hS_open⟩
    have hsub_univ : (Set.univ : Set (Metric.ball c R)) ⊆
        (Subtype.val : Metric.ball c R → ℂ) ⁻¹' S :=
      IsPreconnected.subset_isClopen hconn hclop (by
        rcases hS_ne with ⟨w, hw⟩
        exact ⟨⟨w, hw.1⟩, Set.mem_univ _, hw⟩)
    intro z hz
    exact (hsub_univ (Set.mem_univ (⟨z, hz⟩ : Metric.ball c R))).2
  -- Contradict upper semicontinuity at the boundary point c + R ∈ sphere c R.
  set zb : ℂ := c + (R : ℂ)
  have hzb_sph : zb ∈ Metric.sphere c R := by
    simp [zb, abs_of_pos hR]
  have hzb_le : v zb ≤ B := hbdry zb hzb_sph
  set ε₀ : ℝ := (M - B) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hnhd := husc zb (hcb (Metric.sphere_subset_closedBall hzb_sph)) (M - ε₀)
    (by dsimp [ε₀]; linarith)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnhd
  rcases hnhd with ⟨δ, hδ, hδ_lt⟩
  set s : ℝ := max (R / 2) (R - δ / 2)
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hs_lt : s < R := max_lt (by linarith) (by linarith)
  set zs : ℂ := c + (s : ℂ)
  have hzs_ball : zs ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [zs, abs_of_pos hs_pos] using hs_lt
  have hdist : dist zs zb < δ := by
    have hsub : zs - zb = ((s - R : ℝ) : ℂ) := by simp [zs, zb]
    rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith [le_max_right (R / 2) (R - δ / 2)]
  have hlt := hδ_lt ⟨hdist, hcb (Metric.ball_subset_closedBall hzs_ball)⟩
  change v zs < M - ε₀ at hlt
  rw [hall zs hzs_ball] at hlt
  linarith

/-- Poisson integral extension of a continuous `2π`-periodic function `g : ℝ → ℝ` to the unit
disc: circle-mean property in `ball 0 1` and continuous boundary values `g θ` at `exp(i θ)`. -/
private noncomputable def poissonExt (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, (herglotz φ z).re * g φ
  else
    g (Complex.arg z)

private lemma poissonExt_polar {g : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    poissonExt g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ := by
  have hnw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_ray_of_nonneg hr0]; exact hr1
  have hrabs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  simp only [poissonExt, if_pos hnw]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [re_herglotz_polar φ r θ hrabs]

private lemma poissonExt_sphere {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi)) (θ : ℝ) :
    poissonExt g (Complex.exp ((θ : ℂ) * Complex.I)) = g θ := by
  have hn : ¬ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ < 1) := by rw [norm_exp_iθ]; norm_num
  simp only [poissonExt, if_neg hn]
  set α : ℝ := Complex.arg (Complex.exp ((θ : ℂ) * Complex.I))
  have heq : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
    simpa [norm_exp_iθ, α] using this
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have hmul : ((α : ℂ)) * Complex.I = ((θ + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination hk
  have hreal : α = θ + k * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
  rw [hreal]
  exact hper.int_mul k θ

private lemma poissonExt_circleAverage {g : ℝ → ℝ} (hg : Continuous g)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hcb : Metric.closedBall z r ⊆ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage (poissonExt g) z r = poissonExt g z := by
  have hzb : ‖z‖ < 1 := by simpa using hcb (Metric.mem_closedBall_self hr.le)
  have hsb : ∀ θ : ℝ, ‖circleMap z r θ‖ < 1 := fun θ => by
    simpa using hcb (Metric.sphere_subset_closedBall (by simp [abs_of_pos hr]))
  rw [Real.circleAverage_def, smul_eq_mul]
  have hrew : (∫ θ in (0 : ℝ)..2 * Real.pi, poissonExt g (circleMap z r θ)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ∫ φ in (0 : ℝ)..2 * Real.pi, (herglotz φ (circleMap z r θ)).re * g φ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [poissonExt, if_pos (hsb θ)]
  rw [hrew]
  have hcont2 : Continuous (fun p : ℝ × ℝ => (herglotz p.2 (circleMap z r p.1)).re * g p.2) := by
    have hcm : Continuous (circleMap z r) :=
      (continuous_circleMap z r)
    have hnum : Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((p.2 : ℂ) * Complex.I) + circleMap z r p.1) :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const)).add
        (hcm.comp continuous_fst)
    have hden : Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((p.2 : ℂ) * Complex.I) - circleMap z r p.1) :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const)).sub
        (hcm.comp continuous_fst)
    exact (Complex.continuous_re.comp
      (hnum.div hden (fun p => exp_sub_ne_zero (hsb p.1) p.2))).mul (hg.comp continuous_snd)
  have hswap : (∫ θ in (0 : ℝ)..2 * Real.pi,
        ∫ φ in (0 : ℝ)..2 * Real.pi, (herglotz φ (circleMap z r θ)).re * g φ) =
      ∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi, (herglotz φ (circleMap z r θ)).re * g φ := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp only [intervalIntegral.integral_of_le hpos]
    refine MeasureTheory.integral_integral_swap ?_
    have hint : MeasureTheory.IntegrableOn
        (Function.uncurry fun θ φ : ℝ => (herglotz φ (circleMap z r θ)).re * g φ)
        (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h1 := hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.Measure.prod_restrict]
    exact h1
  rw [hswap]
  have hinner : ∀ φ : ℝ,
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, (herglotz φ (circleMap z r θ)).re * g φ) =
        (herglotz φ z).re * g φ := by
    intro φ
    rw [intervalIntegral.integral_mul_const, ← mul_assoc]
    have hmv := circleAverage_re_of_differentiableOn (differentiableOn_herglotz φ) hr hcb
    rw [Real.circleAverage_def, smul_eq_mul] at hmv
    rw [hmv]
  simp only [poissonExt, if_pos hzb]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun φ _ => by
    have := hinner φ
    linarith

private lemma poissonExt_continuousOn {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ContinuousOn (poissonExt g) (Metric.closedBall (0 : ℂ) 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨θM, _, hθM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi) |>.exists_isMaxOn
    (Set.nonempty_Icc.2 h2pi.le) (continuous_abs.comp hg).continuousOn
  set M : ℝ := max 1 |g θM|
  have hM : ∀ φ : ℝ, |g φ| ≤ M := by
    intro φ
    obtain ⟨k, hk⟩ := exists_shifted_in_Icc_pi (φ - Real.pi)
    set φ' : ℝ := φ - k * (2 * Real.pi)
    have hmem : φ' ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hpeq : g φ' = g φ := by
      have := hper.int_mul (-k) φ
      simpa [φ', sub_eq_add_neg] using this
    rw [← hpeq]
    exact (hθM hmem).trans (le_max_right 1 _)
  intro z₀ hz₀
  rw [Metric.mem_closedBall, dist_zero_right] at hz₀
  rcases lt_or_eq_of_le hz₀ with hlt | heq
  · -- Interior continuity on ball 0 1.
    set r₁ : ℝ := (1 + ‖z₀‖) / 2
    have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
    have hz₀_r₁ : ‖z₀‖ < r₁ := by dsimp [r₁]; linarith
    have hcont_ball : ContinuousOn (fun z : ℂ =>
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, (herglotz φ z).re * g φ)
        (Metric.closedBall (0 : ℂ) r₁) := by
      rw [Metric.continuousOn_iff]
      intro z hz ε hε
      have hzr : ‖z‖ ≤ r₁ := by simpa using hz
      have huc : UniformContinuousOn
          (fun p : ℂ × ℝ => (herglotz p.2 p.1).re * g p.2)
          (Metric.closedBall (0 : ℂ) r₁ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
        refine ((isCompact_closedBall (0 : ℂ) r₁).prod
          isCompact_Icc).uniformContinuousOn_of_continuous ?_
        refine ContinuousOn.mul ?_ (hg.comp continuous_snd).continuousOn
        refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)
        · exact ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const)).add
            continuous_fst).continuousOn
        · exact ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const)).sub
            continuous_fst).continuousOn
        · intro p hp
          refine exp_sub_ne_zero ?_ p.2
          have : ‖p.1‖ ≤ r₁ := by simpa using hp.1
          linarith
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (by linarith)
      refine ⟨δ, hδ, fun w hw hdw => ?_⟩
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h2pi)]
      have hci : ∀ u ∈ Metric.closedBall (0 : ℂ) r₁,
          IntervalIntegrable (fun φ => (herglotz φ u).re * g φ) MeasureTheory.volume 0
            (2 * Real.pi) := fun u hu => by
        have hun : ‖u‖ < 1 := lt_of_le_of_lt (by simpa using hu) hr₁_lt
        refine (Continuous.mul ?_ hg).intervalIntegrable 0 (2 * Real.pi)
        exact Complex.continuous_re.comp (Continuous.div
          ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
          ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
          (fun φ => exp_sub_ne_zero hun φ))
      rw [← intervalIntegral.integral_sub (hci w hw) (hci z hz)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun φ => (herglotz φ w).re * g φ - (herglotz φ z).re * g φ) fun φ hφ => by
          rw [Set.uIoc_of_le h2pi.le] at hφ
          have hmem : φ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hφ.1.le, hφ.2⟩
          have hd' : dist (w, φ) (z, φ) < δ := by simpa [Prod.dist_eq, hδ] using hdw
          exact (hδ_uc (w, φ) ⟨hw, hmem⟩ (z, φ) ⟨hz, hmem⟩ hd').le
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos h2pi] at hnorm
      have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.2 h2pi.le)
      have hsimp : (2 * Real.pi)⁻¹ * (ε / 2 * (2 * Real.pi)) = ε / 2 := by
        field_simp [h2pi.ne']
      linarith
    have hca : ContinuousAt (poissonExt g) z₀ := by
      have h1 := hcont_ball.continuousAt (Metric.closedBall_mem_nhds_of_mem
        (by simpa [Metric.mem_ball] using hz₀_r₁))
      refine h1.congr ?_
      filter_upwards [Metric.ball_mem_nhds z₀ (sub_pos.2 hz₀_r₁)] with w hw
      have hwn : ‖w‖ < 1 := by
        have : ‖w‖ ≤ dist w z₀ + ‖z₀‖ := by simpa [dist_eq_norm] using norm_add_le (w - z₀) z₀
        rw [Metric.mem_ball] at hw
        linarith
      simp [poissonExt, if_pos hwn]
    exact hca.continuousWithinAt
  · -- Boundary continuity at z₀ with ‖z₀‖ = 1 (approximate identity of the Poisson kernel).
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set θ₀ : ℝ := Complex.arg z₀
    have hz₀_eq : z₀ = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z₀
      simpa [heq, θ₀] using this.symm
    have hval₀ : poissonExt g z₀ = g θ₀ := by
      rw [hz₀_eq, poissonExt_sphere hper]
    obtain ⟨η₁, hη₁, hη₁_g⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := θ₀))
      (ε / 2) (by linarith)
    set η : ℝ := min (min (η₁ / 2) (1 / 2)) (Real.pi / 2)
    have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
    set δ₁ : ℝ := min (η / 4) (ε * η ^ 2 / (64 * M))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by positivity)
    refine ⟨δ₁, hδ₁_pos, fun w hw hdw => ?_⟩
    rw [hval₀, Real.dist_eq]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rcases lt_or_eq_of_le hw with hw_lt | hw_eq
    · -- Interior point w with ‖w‖ < 1 and ‖w - z₀‖ < δ₁.
      set r : ℝ := ‖w‖
      have hr0 : 0 ≤ r := norm_nonneg w
      have hr1 : r < 1 := hw_lt
      have hrabs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
      set θ : ℝ := Complex.arg w
      have hw_eq' : w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      have hr_close : 1 - r < δ₁ := by
        have : ‖z₀‖ - ‖w‖ ≤ ‖w - z₀‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le z₀ w
        rw [heq] at this
        linarith [show ‖w - z₀‖ < δ₁ by rwa [← dist_eq_norm]]
      have hr_half : (1 / 2 : ℝ) ≤ r := by
        have : δ₁ ≤ 1 / 8 := (min_le_left _ _).trans (by
          have : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith)
        linarith
      rw [hw_eq', poissonExt_polar hr0 hr1 θ]
      have hones : g θ₀ =
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g θ₀ := by
        rw [intervalIntegral.integral_mul_const, integral_poissonDiskKernel_sub hrabs]
        have hsh := (poissonDiskKernel_periodic r).intervalIntegral_add_eq (θ - 2 * Real.pi) 0
        rw [show θ - 2 * Real.pi + 2 * Real.pi = θ by ring, zero_add] at hsh
        have hsh2 := (poissonDiskKernel_periodic r).intervalIntegral_add_eq 0 (θ - 2 * Real.pi)
        rw [zero_add, show θ - 2 * Real.pi + 2 * Real.pi = θ by ring] at hsh2
        rw [show θ - (0 : ℝ) = (θ - 2 * Real.pi) + 2 * Real.pi by ring,
          integral_poissonDiskKernel_add_two_pi hrabs]
        field_simp [h2pi.ne']
      have hdiff_eq :
          (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ) -
            g θ₀ =
          (2 * Real.pi)⁻¹ * ∫ ψ in (-Real.pi)..Real.pi,
            poissonDiskKernel r (θ - (θ₀ + ψ)) * (g (θ₀ + ψ) - g θ₀) := by
        conv_lhs => rw [hones]
        rw [← mul_sub]
        congr 1
        have hci1 : IntervalIntegrable (fun φ => poissonDiskKernel r (θ - φ) * g φ)
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (((poissonDiskKernel_continuous hrabs).comp
            (continuous_const.sub continuous_id)).mul hg).intervalIntegrable _ _
        have hci2 : IntervalIntegrable (fun φ => poissonDiskKernel r (θ - φ) * g θ₀)
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (((poissonDiskKernel_continuous hrabs).comp
            (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub hci1 hci2]
        have hsub_fn : (fun φ => poissonDiskKernel r (θ - φ) * g φ -
              poissonDiskKernel r (θ - φ) * g θ₀) =
            fun φ => poissonDiskKernel r (θ - φ) * (g φ - g θ₀) := by ext φ; ring
        rw [hsub_fn]
        have hper_int : Function.Periodic
            (fun φ => poissonDiskKernel r (θ - φ) * (g φ - g θ₀)) (2 * Real.pi) := fun φ => by
          simp only [hper φ]
          congr 1
          rw [show θ - (φ + 2 * Real.pi) = (θ - φ) - 2 * Real.pi by ring]
          exact (poissonDiskKernel_periodic r).sub_eq (θ - φ)
        have hsh := hper_int.intervalIntegral_add_eq 0 (θ₀ - Real.pi)
        rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hsh
        rw [hsh]
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun φ => poissonDiskKernel r (θ - φ) * (g φ - g θ₀)) θ₀
          (a := -Real.pi) (b := Real.pi)
        simpa [show θ₀ + -Real.pi = θ₀ - Real.pi by ring] using hcomp.symm
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 h2pi)]
      have hint_abs : |∫ ψ in (-Real.pi)..Real.pi,
            poissonDiskKernel r (θ - (θ₀ + ψ)) * (g (θ₀ + ψ) - g θ₀)| ≤
          ∫ ψ in (-Real.pi)..Real.pi,
            poissonDiskKernel r (θ - (θ₀ + ψ)) * |g (θ₀ + ψ) - g θ₀| := by
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
          (f := fun ψ => poissonDiskKernel r (θ - (θ₀ + ψ)) * (g (θ₀ + ψ) - g θ₀))
          (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        refine h1.trans_eq (intervalIntegral.integral_congr fun ψ _ => ?_)
        rw [abs_mul, abs_of_pos (poissonDiskKernel_pos hrabs _)]
      have hpt_bound : ∀ ψ ∈ Set.Icc (-Real.pi) Real.pi,
          poissonDiskKernel r (θ - (θ₀ + ψ)) * |g (θ₀ + ψ) - g θ₀| ≤
            (ε / 2) * poissonDiskKernel r (θ - (θ₀ + ψ)) + ε / 4 := by
        intro ψ hψ
        rcases le_or_gt |ψ| η with hnear | hfar
        · have hd_g : |g (θ₀ + ψ) - g θ₀| < ε / 2 := by
            have : dist (θ₀ + ψ) θ₀ < η₁ := by
              rw [Real.dist_eq, add_sub_cancel_left]
              have : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
              linarith
            simpa [Real.dist_eq] using hη₁_g this
          have hmul := mul_le_mul_of_nonneg_left hd_g.le
            (poissonDiskKernel_pos hrabs (θ - (θ₀ + ψ))).le
          linarith
        · have hne_g : |g (θ₀ + ψ) - g θ₀| ≤ 2 * M := by
            have := abs_sub (g (θ₀ + ψ)) (g θ₀)
            linarith [hM (θ₀ + ψ), hM θ₀]
          have hnorm_diff : η / 2 ≤ ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) - w‖ := by
            have hchord : (3 * η) / 4 ≤
                ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) - z₀‖ := by
              rw [hz₀_eq]
              have hfac : ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) -
                    Complex.exp ((θ₀ : ℂ) * Complex.I)‖ =
                  ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ := by
                have : Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) -
                    Complex.exp ((θ₀ : ℂ) * Complex.I) =
                    Complex.exp ((θ₀ : ℂ) * Complex.I) *
                      (Complex.exp ((ψ : ℂ) * Complex.I) - 1) := by
                  rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_add, add_mul]
                rw [this, norm_mul, norm_exp_iθ, one_mul]
              rw [hfac]
              have hsq : ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ ^ 2 =
                  2 * (1 - Real.cos ψ) := by
                rw [Complex.sq_norm, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
                  Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
                linarith [Real.sin_sq_add_cos_sq ψ]
              have hcos : η ^ 2 / 4 ≤ 1 - Real.cos ψ := by
                rw [← Real.cos_abs ψ]
                have hη1 : η ≤ 1 := by
                  have : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
                  linarith
                have hψabs : |ψ| ≤ Real.pi := abs_le.2 hψ
                exact one_sub_cos_ge_of_mem hη_pos hη1 hfar.le (by linarith)
              -- Lower bound on 1 - cos ψ for η ≤ ψ ≤ 2π - η.
              have hsin_strong : (3 / 4 : ℝ) * η ≤ 2 * Real.sin (|ψ| / 2) := by
                have h1 : η / 2 ≤ |ψ| / 2 := by linarith
                have h2 : |ψ| / 2 ≤ Real.pi / 2 := by linarith [abs_le.2 hψ]
                have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
                  (by linarith [Real.pi_pos]) h2 h1
                have htay := sin_ge_taylor3 (x := η / 2) (by linarith)
                have hη_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
                nlinarith [sq_nonneg η]
              have hcos2 : 2 * (1 - Real.cos ψ) = (2 * Real.sin (|ψ| / 2)) ^ 2 := by
                have hc2 : Real.cos |ψ| = Real.cos (|ψ| / 2) ^ 2 - Real.sin (|ψ| / 2) ^ 2 := by
                  conv_lhs => rw [show |ψ| = 2 * (|ψ| / 2) by ring]
                  exact Real.cos_two_mul' (|ψ| / 2)
                rw [← Real.cos_abs ψ, hc2]
                linear_combination -2 * Real.sin_sq_add_cos_sq (|ψ| / 2)
              have hsq_ge : ((3 * η) / 4) ^ 2 ≤ ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ ^ 2 := by
                rw [hsq, hcos2]
                have hsp : 0 ≤ 2 * Real.sin (|ψ| / 2) := by linarith
                nlinarith
              exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
            have htri : ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) - z₀‖ ≤
                ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) - w‖ + ‖w - z₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ w _
            have hdw' : ‖w - z₀‖ < η / 4 :=
              lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_left _ _)
            linarith
          have hP_small : poissonDiskKernel r (θ - (θ₀ + ψ)) ≤ ε / (8 * M) := by
            rw [← re_herglotz_polar (θ₀ + ψ) r θ hrabs, ← hw_eq',
              re_herglotz_eq_norm (θ₀ + ψ) hw_lt]
            have hnum : 1 - ‖w‖ ^ 2 ≤ 2 * δ₁ := by change 1 - r ^ 2 ≤ 2 * δ₁; nlinarith
            have hden : (η / 2) ^ 2 ≤
                ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) - w‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hnorm_diff 2
            have h1 : (1 - ‖w‖ ^ 2) /
                ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) - w‖ ^ 2 ≤
                (2 * δ₁) / (η / 2) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
            have h2 : (2 * δ₁) / (η / 2) ^ 2 ≤ ε / (8 * M) := by
              rw [div_le_iff₀ (by positivity)]
              have hδ_bd : δ₁ ≤ ε * η ^ 2 / (64 * M) := min_le_right _ _
              have : 2 * δ₁ ≤ ε * η ^ 2 / (32 * M) := by
                calc 2 * δ₁ ≤ 2 * (ε * η ^ 2 / (64 * M)) := by linarith
                  _ = ε * η ^ 2 / (32 * M) := by ring
              calc 2 * δ₁ ≤ ε * η ^ 2 / (32 * M) := this
                _ = ε / (8 * M) * (η / 2) ^ 2 := by field_simp [hM_pos.ne']; ring
            exact h1.trans h2
          have hmul : poissonDiskKernel r (θ - (θ₀ + ψ)) * |g (θ₀ + ψ) - g θ₀| ≤
              (ε / (8 * M)) * (2 * M) :=
            mul_le_mul hP_small hne_g (abs_nonneg _) (by positivity)
          have hsimp : (ε / (8 * M)) * (2 * M) = ε / 4 := by field_simp [hM_pos.ne']; ring
          have hnn : 0 ≤ (ε / 2) * poissonDiskKernel r (θ - (θ₀ + ψ)) :=
            mul_nonneg (by positivity) (poissonDiskKernel_pos hrabs _).le
          linarith
      have hci_l : IntervalIntegrable
          (fun ψ => poissonDiskKernel r (θ - (θ₀ + ψ)) * |g (θ₀ + ψ) - g θ₀|)
          MeasureTheory.volume (-Real.pi) Real.pi :=
        (((poissonDiskKernel_continuous hrabs).comp
          (continuous_const.sub (continuous_const.add continuous_id))).mul
          (continuous_abs.comp ((hg.comp (continuous_const.add continuous_id)).sub
            continuous_const))).intervalIntegrable _ _
      have hci_r : IntervalIntegrable
          (fun ψ => (ε / 2) * poissonDiskKernel r (θ - (θ₀ + ψ)) + ε / 4)
          MeasureTheory.volume (-Real.pi) Real.pi :=
        ((continuous_const.mul ((poissonDiskKernel_continuous hrabs).comp
          (continuous_const.sub (continuous_const.add continuous_id)))).add
          continuous_const).intervalIntegrable _ _
      have hmon := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hci_l hci_r
        (fun ψ hψ => hpt_bound ψ hψ)
      have hrhs_val : (∫ ψ in (-Real.pi)..Real.pi,
            ((ε / 2) * poissonDiskKernel r (θ - (θ₀ + ψ)) + ε / 4)) =
          (3 * ε / 4) * (2 * Real.pi) := by
        have hci_p : IntervalIntegrable
            (fun ψ => (ε / 2) * poissonDiskKernel r (θ - (θ₀ + ψ)))
            MeasureTheory.volume (-Real.pi) Real.pi :=
          (continuous_const.mul ((poissonDiskKernel_continuous hrabs).comp
            (by fun_prop))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hci_p intervalIntegrable_const,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        have hfull : (∫ ψ in (-Real.pi)..Real.pi, poissonDiskKernel r (θ - (θ₀ + ψ))) =
            2 * Real.pi := by
          have heq : (fun ψ => poissonDiskKernel r (θ - (θ₀ + ψ))) =
              fun ψ => poissonDiskKernel r ((θ - θ₀) - ψ) := by ext ψ; ring
          rw [heq, integral_poissonDiskKernel_sub hrabs]
          have hsh := (poissonDiskKernel_periodic r).intervalIntegral_add_eq
            (θ - θ₀ - Real.pi) 0
          rw [show θ - θ₀ - Real.pi + 2 * Real.pi = θ - θ₀ + Real.pi by ring, zero_add] at hsh
          rw [show θ - θ₀ - -Real.pi = (θ - θ₀ - Real.pi) + 2 * Real.pi by ring,
            integral_poissonDiskKernel_add_two_pi hrabs]
        rw [hfull]
        ring
      have htot : (2 * Real.pi)⁻¹ * |∫ ψ in (-Real.pi)..Real.pi,
            poissonDiskKernel r (θ - (θ₀ + ψ)) * (g (θ₀ + ψ) - g θ₀)| ≤ 3 * ε / 4 := by
        rw [inv_mul_le_iff₀ h2pi]
        linarith
      linarith
    · -- Boundary point w with ‖w‖ = 1 and ‖w - z₀‖ < δ₁.
      set θ : ℝ := Complex.arg w
      have hw_eq' : w = Complex.exp ((θ : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I w
        simpa [hw_eq, θ] using this.symm
      rw [hw_eq', poissonExt_sphere hper]
      obtain ⟨k, hk⟩ := exists_shifted_in_Icc_pi (θ - θ₀)
      set ψ : ℝ := (θ - θ₀) - k * (2 * Real.pi)
      have hge_g : g θ = g (θ₀ + ψ) := by
        have : θ₀ + ψ = θ + (-k) * (2 * Real.pi) := by dsimp [ψ]; ring
        rw [this, show -(k : ℝ) = ((-k : ℤ) : ℝ) by simp, hper.int_mul (-k) θ]
      rw [hge_g]
      have hnorm_ψ : ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ < δ₁ := by
        have h1 : Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [show θ₀ + ψ = θ - k * (2 * Real.pi) by dsimp [ψ]; ring]
          exact exp_sub_int_two_pi θ k
        have h2 : ‖Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) -
              Complex.exp ((θ₀ : ℂ) * Complex.I)‖ =
            ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ := by
          have hfac : Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * Complex.I) -
              Complex.exp ((θ₀ : ℂ) * Complex.I) =
              Complex.exp ((θ₀ : ℂ) * Complex.I) *
                (Complex.exp ((ψ : ℂ) * Complex.I) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_add, add_mul]
          rw [hfac, norm_mul, norm_exp_iθ, one_mul]
        rw [← h2, h1, ← hw_eq', ← hz₀_eq]
        simpa [dist_eq_norm] using hdw
      have hψ_lt : |ψ| < η₁ := by
        by_contra hge
        have hη_le : η ≤ |ψ| := by
          have : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hsin : (3 / 4 : ℝ) * η ≤ 2 * Real.sin (|ψ| / 2) := by
          have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [abs_le.2 hk]) (by linarith : η / 2 ≤ |ψ| / 2)
          have htay := sin_ge_taylor3 (x := η / 2) (by linarith)
          have hη_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
          nlinarith [sq_nonneg η]
        have hsq : ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ ^ 2 =
            (2 * Real.sin (|ψ| / 2)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
          have hsc := Real.sin_sq_add_cos_sq ψ
          have hc2 : Real.cos ψ = 1 - 2 * Real.sin (|ψ| / 2) ^ 2 := by
            have hc2 : Real.cos |ψ| = Real.cos (|ψ| / 2) ^ 2 - Real.sin (|ψ| / 2) ^ 2 := by
              conv_lhs => rw [show |ψ| = 2 * (|ψ| / 2) by ring]
              exact Real.cos_two_mul' (|ψ| / 2)
            rw [← Real.cos_abs ψ, hc2]
            have hsc := Real.sin_sq_add_cos_sq (|ψ| / 2)
            have h4 : (2 * Real.sin (|ψ| / 2)) ^ 2 = 4 * Real.sin (|ψ| / 2) ^ 2 := by ring
            linarith
          nlinarith
        have hge_n : (3 / 4 : ℝ) * η ≤ ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ :=
          le_of_sq_le_sq (by rw [hsq]; nlinarith) (norm_nonneg _)
        have : δ₁ ≤ η / 4 := min_le_left _ _
        linarith
      have : dist (θ₀ + ψ) θ₀ < η₁ := by simpa [Real.dist_eq] using hψ_lt
      exact (by simpa [Real.dist_eq] using hη₁_g this : |g (θ₀ + ψ) - g θ₀| < ε / 2).trans
        (by linarith)

/-- Baire monotone Lipschitz upper approximation of a bounded nonnegative upper-semicontinuous
function on the unit circle, together with Poisson majorization of any subharmonic function. -/
private lemma subharmonic_baire_poisson_approx {U : Set ℂ} {f : ℂ → ℝ}
    (hcb1 : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n : ℕ, Continuous (g n)) ∧
      (∀ n : ℕ, Function.Periodic (g n) (2 * Real.pi)) ∧
      (∀ (n : ℕ) (θ : ℝ), f (Complex.exp ((θ : ℂ) * Complex.I)) ≤ g n θ) ∧
      (∀ (n : ℕ) (θ : ℝ), 0 ≤ g n θ) ∧
      (∀ (n : ℕ) (r θ : ℝ), 0 ≤ r → r < 1 →
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g n φ) ∧
      Filter.Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * Real.pi, g n θ) Filter.atTop
        (nhds (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))) := by
  obtain ⟨⟨M, hM0, hM⟩, _, hci_f⟩ :=
    usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn zero_le_one hcb1
  -- Define h_n(z) := sSup {f w - n * ‖z - w‖ | w ∈ sphere 0 1} for n : ℕ.
  let h : ℕ → ℂ → ℝ := fun n z =>
    sSup ((fun w : ℂ => f w - (n : ℝ) * ‖z - w‖) '' Metric.sphere (0 : ℂ) 1)
  have hsne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hbdd : ∀ (n : ℕ) (z : ℂ), BddAbove
      ((fun w : ℂ => f w - (n : ℝ) * ‖z - w‖) '' Metric.sphere (0 : ℂ) 1) := by
    intro n z
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hfw : f w ≤ M := hM w (Metric.sphere_subset_closedBall hw)
    have hsub_nn : 0 ≤ (n : ℝ) * ‖z - w‖ := mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
    linarith
  have hh_le_M : ∀ n z, h n z ≤ M := fun n z =>
    csSup_le (hsne.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      linarith [hM w (Metric.sphere_subset_closedBall hw),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (z - w))])
  have hh_ge_f : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≤ h n z := fun n z hz =>
    le_csSup (hbdd n z) ⟨z, hz, by simp⟩
  have hh_lip : ∀ n z₁ z₂, |h n z₁ - h n z₂| ≤ (n : ℝ) * ‖z₁ - z₂‖ := by
    intro n z₁ z₂
    have hdir : ∀ a b : ℂ, h n a - h n b ≤ (n : ℝ) * ‖a - b‖ := by
      intro a b
      rw [sub_le_iff_le_add]
      refine csSup_le (hsne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hwb : f w - (n : ℝ) * ‖b - w‖ ≤ h n b := le_csSup (hbdd n b) ⟨w, hw, rfl⟩
      have htri : ‖b - w‖ ≤ ‖a - b‖ + ‖a - w‖ := by
        calc ‖b - w‖ = ‖(b - a) + (a - w)‖ := by congr 1; ring
          _ ≤ ‖b - a‖ + ‖a - w‖ := norm_add_le _ _
          _ = ‖a - b‖ + ‖a - w‖ := by rw [norm_sub_rev]
      have hmul : (n : ℝ) * ‖b - w‖ ≤ (n : ℝ) * (‖a - b‖ + ‖a - w‖) :=
        mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n)
      linarith
    rw [abs_le]
    refine ⟨?_, hdir z₁ z₂⟩
    have := hdir z₂ z₁
    rw [norm_sub_rev] at this
    linarith
  have hh_cont : ∀ n, Continuous (h n) := fun n => by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨ε / ((n : ℝ) + 1), by positivity, fun w hdw => ?_⟩
    rw [Real.dist_eq]
    have hl := hh_lip n w z
    have hn1 : (n : ℝ) * ‖w - z‖ ≤ ((n : ℝ) + 1) * dist w z := by
      rw [dist_eq_norm]; nlinarith [norm_nonneg (w - z)]
    have hlt : ((n : ℝ) + 1) * dist w z < ε := by
      have := mul_lt_mul_of_pos_left hdw (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
      rwa [mul_div_cancel₀ ε (by positivity)] at this
    linarith
  have hh_tendsto : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      Filter.Tendsto (fun n => h n z) Filter.atTop (nhds (f z)) := by
    intro z hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnhd := hsub.2.1 z (hcb1 (Metric.sphere_subset_closedBall hz)) (f z + ε / 2)
      (by linarith)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnhd
    rcases hnhd with ⟨δ, hδ, hδ_lt⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hh_ge_f n z hz))]
    have hle : h n z ≤ f z + ε / 2 := by
      refine csSup_le (hsne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      rcases lt_or_ge (dist w z) δ with hnear | hfar
      · have hlt := hδ_lt ⟨hnear, hcb1 (Metric.sphere_subset_closedBall hw)⟩
        have hnn_term : 0 ≤ (n : ℝ) * ‖z - w‖ := by positivity
        linarith
      · have hfw : f w ≤ M := hM w (Metric.sphere_subset_closedBall hw)
        have hfz : 0 ≤ f z := hnn z (hcb1 (Metric.sphere_subset_closedBall hz))
        have hn_gt : M / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.2 hn)
        have hM_lt : M < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hn_gt
        have hzw : δ ≤ ‖z - w‖ := by rwa [← dist_eq_norm, dist_comm]
        have hmul : (n : ℝ) * δ ≤ (n : ℝ) * ‖z - w‖ :=
          mul_le_mul_of_nonneg_left hzw (Nat.cast_nonneg n)
        linarith
    linarith
  let g : ℕ → ℝ → ℝ := fun n θ => h n (Complex.exp ((θ : ℂ) * Complex.I))
  have hg_cont : ∀ n, Continuous (g n) := fun n =>
    (hh_cont n).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hg_per : ∀ n, Function.Periodic (g n) (2 * Real.pi) := fun n θ => by
    dsimp only [g]
    have : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      simpa using exp_sub_int_two_pi θ (-1)
    rw [this]
  have hg_ge : ∀ (n : ℕ) (θ : ℝ), f (Complex.exp ((θ : ℂ) * Complex.I)) ≤ g n θ := fun n θ =>
    hh_ge_f n _ (by simp)
  have hg_nn : ∀ n θ, 0 ≤ g n θ := fun n θ =>
    (hnn _ (hcb1 (by simp))).trans (hg_ge n θ)
  -- Poisson majorization f(z) ≤ poissonExt (g n) z via subharmonic_max_principle on f - poissonExt.
  have hmaj : ∀ (n : ℕ) (r θ : ℝ), 0 ≤ r → r < 1 →
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g n φ := by
    intro n r θ hr0 hr1
    rw [← poissonExt_polar hr0 hr1 θ]
    set P : ℂ → ℝ := poissonExt (g n)
    have hP_cont : ContinuousOn P (Metric.closedBall (0 : ℂ) 1) :=
      poissonExt_continuousOn (hg_cont n) (hg_per n)
    -- Apply subharmonic_max_principle on closedBall 0 1 to v := f - P (on interior balls s → 1⁻).
    let v : ℂ → ℝ := fun z => f z - P z
    have hmax_s : ∀ s : ℝ, r < s → s < 1 →
        v ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          sSup (v '' Metric.sphere (0 : ℂ) s) := by
      intro s hrs hs1
      have hs0 : 0 < s := lt_of_le_of_lt hr0 hrs
      have hv_usc : UpperSemicontinuousOn v (Metric.ball (0 : ℂ) 1) := by
        intro z hz c hc
        -- Write c = a + b splitting f z < a and -P z < b.
        set ε : ℝ := (c - (f z - P z)) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hf_ev := hsub.2.1 z (hcb1 (Metric.ball_subset_closedBall hz)) (f z + ε) (by linarith)
        have hP_ev : ∀ᶠ w in nhdsWithin z (Metric.ball (0 : ℂ) 1), P z - ε < P w := by
          have hca := (hP_cont.mono Metric.ball_subset_closedBall) z hz
          have := hca.eventually (lt_mem_nhds (show P z - ε < P z by linarith))
          exact this
        have hf_ev' : ∀ᶠ w in nhdsWithin z (Metric.ball (0 : ℂ) 1), f w < f z + ε :=
          hf_ev.filter_mono (nhdsWithin_mono z (Metric.ball_subset_closedBall.trans hcb1))
        filter_upwards [hf_ev', hP_ev] with w hfw hPw
        dsimp only [v, ε] at hfw hPw ⊢
        linarith
      have hcb_s : Metric.closedBall (0 : ℂ) s ⊆ Metric.ball (0 : ℂ) 1 :=
        Metric.closedBall_subset_ball hs1
      have hv_bdd : BddAbove (v '' Metric.sphere (0 : ℂ) s) := by
        refine ⟨M, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hfw : f w ≤ M := hM w (Metric.ball_subset_closedBall (hcb_s
          (Metric.sphere_subset_closedBall hw)))
        have hPw : 0 ≤ P w := by
          have hwn : ‖w‖ < 1 := by simpa using hcb_s (Metric.sphere_subset_closedBall hw)
          simp only [P, poissonExt, if_pos hwn]
          refine mul_nonneg (inv_nonneg.2 (by positivity))
            (intervalIntegral.integral_nonneg (by positivity) fun φ _ =>
              mul_nonneg ?_ (hg_nn n φ))
          rw [re_herglotz_eq_norm φ hwn]
          exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
        dsimp [v]
        linarith
      refine subharmonic_max_principle Metric.isOpen_ball hv_usc (fun z hz ρ hρ hcbρ => ?_)
        hs0 hcb_s (fun w hw => le_csSup hv_bdd ⟨w, hw, rfl⟩) _
        (by rw [Metric.mem_closedBall, dist_zero_right, norm_ray_of_nonneg hr0]; exact hrs.le)
      have hci_fz : CircleIntegrable f z ρ :=
        (usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn hρ.le
          (hcbρ.trans (Metric.ball_subset_closedBall.trans hcb1))).2.2
      have hci_Pz : CircleIntegrable P z ρ :=
        (hP_cont.mono (Metric.sphere_subset_closedBall.trans
          (by simpa [abs_of_pos hρ] using
            hcbρ.trans Metric.ball_subset_closedBall))).circleIntegrable'
      refine ⟨hci_fz.sub hci_Pz, ?_⟩
      dsimp only [v]
      rw [Real.circleAverage_fun_sub hci_fz hci_Pz,
        poissonExt_circleAverage (hg_cont n) hρ hcbρ]
      exact sub_le_sub_right (hsub.2.2 z (hcb1 (Metric.ball_subset_closedBall hz)) ρ hρ
        (hcbρ.trans (Metric.ball_subset_closedBall.trans hcb1))) (P z)
    -- Show v ((r : ℂ) * e^{iθ}) ≤ ε for every ε > 0 by compactness of sphere 0 1 as s → 1⁻.
    suffices hle_eps : ∀ ε > (0 : ℝ), v ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ ε by
      have : v ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ 0 :=
        le_of_forall_pos_le_add fun ε hε => by simpa using hle_eps ε hε
      dsimp [v] at this
      linarith
    intro ε hε
    -- For every ζ ∈ sphere 0 1, v ζ ≤ 0, and v is USC, giving an open cover of sphere 0 1.
    have hopen_cover : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
        ∃ δ > (0 : ℝ), ∀ w ∈ Metric.closedBall (0 : ℂ) 1, dist w ζ < δ → v w < ε := by
      intro ζ hζ
      have hvζ : v ζ ≤ 0 := by
        have hζ_eq : ζ = Complex.exp (((Complex.arg ζ : ℝ) : ℂ) * Complex.I) := by
          have := Complex.norm_mul_exp_arg_mul_I ζ
          have hn : ‖ζ‖ = 1 := by simpa using hζ
          simpa [hn] using this.symm
        dsimp only [v, P]
        rw [hζ_eq, poissonExt_sphere (hg_per n)]
        linarith [hg_ge n (Complex.arg ζ)]
      have hf_ev := hsub.2.1 ζ (hcb1 (Metric.sphere_subset_closedBall hζ)) (f ζ + ε / 2)
        (by linarith)
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hf_ev
      rcases hf_ev with ⟨δ₁, hδ₁, hδ₁_f⟩
      have hP_ca := Metric.continuousWithinAt_iff.1
        (hP_cont ζ (Metric.sphere_subset_closedBall hζ)) (ε / 2) (by linarith)
      rcases hP_ca with ⟨δ₂, hδ₂, hδ₂_P⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hdw => ?_⟩
      have h1 := hδ₁_f ⟨lt_of_lt_of_le hdw (min_le_left _ _), hcb1 hw⟩
      have h2 := hδ₂_P hw (lt_of_lt_of_le hdw (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h2
      dsimp only [v] at hvζ ⊢
      linarith [h2.1]
    choose δf hδf_pos hδf using hopen_cover
    classical
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
      (fun ζ => Metric.ball ζ (if hζ : ζ ∈ Metric.sphere (0 : ℂ) 1 then δf ζ hζ else 1))
      (fun ζ hζ => by simp only [dif_pos hζ]; exact Metric.ball_mem_nhds ζ (hδf_pos ζ hζ))
    have ht_ne : t.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have := ht_cov (show (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 by simp)
      simp [hem] at this
    -- Take s close to 1 so each w ∈ sphere 0 s is within 1 - s < δ_min of w / s ∈ sphere 0 1.
    -- Better: by finite subcover of open set W = ⋃_{ζ ∈ t} ball ζ (δf ζ), dist(sphere 0 1, Wᶜ) > 0:
    let W : Set ℂ := ⋃ ζ ∈ (t : Set ℂ), Metric.ball ζ
      (if hζ : ζ ∈ Metric.sphere (0 : ℂ) 1 then δf ζ hζ else 1)
    have hW_open : IsOpen W := isOpen_biUnion fun ζ _ => Metric.isOpen_ball
    obtain ⟨η, hη_pos, hη_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
      hW_open ht_cov
    set s : ℝ := max ((1 + r) / 2) (1 - η / 2)
    have hrs : r < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs1 : s < 1 := max_lt (by linarith) (by linarith)
    have hs0 : 0 < s := lt_of_le_of_lt hr0 hrs
    refine (hmax_s s hrs hs1).trans ?_
    refine csSup_le ((show (Metric.sphere (0 : ℂ) s).Nonempty from ⟨(s : ℂ), by
      simp [abs_of_pos hs0]⟩).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = s := by simpa using hw
    have hws_sph : ((s⁻¹ : ℝ) : ℂ) * w ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [abs_of_pos hs0, hwn, inv_mul_cancel₀ hs0.ne']
    have hdw_lt : dist w (((s⁻¹ : ℝ) : ℂ) * w) < η := by
      rw [dist_eq_norm, show w - ((s⁻¹ : ℝ) : ℂ) * w = ((1 - s⁻¹ : ℝ) : ℂ) * w by push_cast; ring,
        norm_mul, Complex.norm_real, hwn,
        Real.norm_eq_abs, show |1 - s⁻¹| * s = 1 - s by
          have h1 : 1 - s⁻¹ < 0 := by
            have : 1 < s⁻¹ := (one_lt_inv₀ hs0).2 hs1
            linarith
          rw [abs_of_neg h1, neg_sub, sub_mul, inv_mul_cancel₀ hs0.ne', one_mul]]
      have : 1 - η / 2 ≤ s := le_max_right _ _
      linarith
    have hw_W : w ∈ W := hη_sub (Metric.mem_thickening_iff.2 ⟨_, hws_sph, hdw_lt⟩)
    simp only [W, Set.mem_iUnion] at hw_W
    rcases hw_W with ⟨ζ, hζt, hwζ⟩
    have hζs : ζ ∈ Metric.sphere (0 : ℂ) 1 := ht_sub ζ (Finset.mem_coe.1 hζt)
    simp only [dif_pos hζs] at hwζ
    exact (hδf ζ hζs w (by simp [hwn, hs1.le]) hwζ).le
  -- Dominated convergence ∫_0^{2π} g n → ∫_0^{2π} f(e^{iθ}).
  have hint_lim : Filter.Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * Real.pi, g n θ) Filter.atTop
      (nhds (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Filter.Eventually.of_forall fun n => (hg_cont n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun θ _ => ?_)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => hh_tendsto _ (by simp))
    rw [Real.norm_of_nonneg (hg_nn n θ)]
    exact hh_le_M n _
  have _ := hci_f
  exact ⟨g, hg_cont, hg_per, hg_ge, hg_nn, hmaj, hint_lim⟩

/-- Layer-cake domination: the circular Poisson convolution of any nonnegative continuous
`2π`-periodic `g` at radius `r ∈ [0, 1)` is bounded above by a centered arc average of `g`. -/
private lemma poisson_conv_le_centered_maximal {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (hnn : ∀ φ, 0 ≤ g φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) {lam : ℝ}
    (hgt : lam < (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ) :
    ∃ h ∈ Set.Ioc (0 : ℝ) Real.pi, lam * (2 * h) < ∫ φ in (θ - h)..(θ + h), g φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hrabs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  by_contra hall
  have hle_avg : ∀ h ∈ Set.Icc (0 : ℝ) Real.pi,
      (∫ u in (-h)..h, g (θ - u)) ≤ lam * (2 * h) := by
    intro h hh
    rcases eq_or_lt_of_le hh.1 with rfl | hhp
    · simp
    · have hnot : ∫ φ in (θ - h)..(θ + h), g φ ≤ lam * (2 * h) :=
        le_of_not_gt fun hlt => hall ⟨h, ⟨hhp, hh.2⟩, hlt⟩
      have hsub := intervalIntegral.integral_comp_sub_left g θ (a := -h) (b := h)
      rw [show θ - h = θ - h from rfl, show θ - -h = θ + h by ring] at hsub
      rwa [hsub]
  -- Rewrite the Poisson convolution on [-π, π] and fold to [0, π], then integrate by parts.
  have hconv_eq : (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ) =
      ∫ h in (0 : ℝ)..Real.pi, poissonDiskKernel r h * (g (θ - h) + g (θ + h)) := by
    have hp : Function.Periodic (fun φ => poissonDiskKernel r (θ - φ) * g φ) (2 * Real.pi) :=
      fun φ => by
        dsimp only
        rw [hper φ, show θ - (φ + 2 * Real.pi) = (θ - φ) - 2 * Real.pi by ring,
          (poissonDiskKernel_periodic r).sub_eq]
    have hsh := hp.intervalIntegral_add_eq 0 (θ - Real.pi)
    rw [zero_add, show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring] at hsh
    rw [hsh]
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u => poissonDiskKernel r u * g (θ - u)) θ (a := θ - Real.pi) (b := θ + Real.pi)
    rw [show θ - (θ + Real.pi) = -Real.pi by ring,
      show θ - (θ - Real.pi) = Real.pi by ring] at hc
    have hc' : (∫ φ in (θ - Real.pi)..(θ + Real.pi), poissonDiskKernel r (θ - φ) * g φ) =
        ∫ u in (-Real.pi)..Real.pi, poissonDiskKernel r u * g (θ - u) := by
      rw [← hc]
      exact intervalIntegral.integral_congr fun φ _ => by rw [sub_sub_cancel]
    rw [hc']
    have hci : ∀ a b, IntervalIntegrable (fun u => poissonDiskKernel r u * g (θ - u))
        MeasureTheory.volume a b := fun a b =>
      ((poissonDiskKernel_continuous hrabs).mul
        (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci (-Real.pi) 0) (hci 0 Real.pi)]
    have hneg := intervalIntegral.integral_comp_neg
      (fun u => poissonDiskKernel r u * g (θ - u)) (a := 0) (b := Real.pi)
    simp only [neg_zero, poissonDiskKernel_even, sub_neg_eq_add] at hneg
    have hci_pos : IntervalIntegrable (fun s => poissonDiskKernel r s * g (θ + s))
        MeasureTheory.volume 0 Real.pi :=
      ((poissonDiskKernel_continuous hrabs).mul (by fun_prop)).intervalIntegrable 0 Real.pi
    rw [← hneg, ← intervalIntegral.integral_add hci_pos (hci 0 Real.pi)]
    refine intervalIntegral.integral_congr fun h _ => ?_
    ring
  -- Integration by parts on [0, π]: ∫_0^π P_r(h) G'(h) dh = P_r(π) G(π) + ∫_0^π (-P_r'(h)) G(h) dh.
  let G : ℝ → ℝ := fun h => ∫ u in (-h)..h, g (θ - u)
  have hG_eq : ∀ h : ℝ, G h = ∫ s in (0 : ℝ)..h, (g (θ - s) + g (θ + s)) := by
    intro h
    dsimp only [G]
    have hci : ∀ a b, IntervalIntegrable (fun u => g (θ - u)) MeasureTheory.volume a b :=
      fun a b => (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci (-h) 0) (hci 0 h)]
    have hneg := intervalIntegral.integral_comp_neg (fun u => g (θ - u)) (a := 0) (b := h)
    simp only [neg_zero, sub_neg_eq_add] at hneg
    have hci_pos : IntervalIntegrable (fun s => g (θ + s)) MeasureTheory.volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) 0 h
    rw [← hneg, ← intervalIntegral.integral_add hci_pos (hci 0 h)]
    exact intervalIntegral.integral_congr fun s _ => add_comm _ _
  have hdG : ∀ h : ℝ, HasDerivAt G (g (θ - h) + g (θ + h)) h := fun h => by
    have hsw : G = fun t => ∫ s in (0 : ℝ)..t, (g (θ - s) + g (θ + s)) := funext hG_eq
    rw [hsw]
    have hcg : Continuous (fun s => g (θ - s) + g (θ + s)) :=
      (hg.comp (continuous_const.sub continuous_id)).add
        (hg.comp (continuous_const.add continuous_id))
    exact intervalIntegral.integral_hasDerivAt_right (hcg.intervalIntegrable 0 h)
      (hcg.stronglyMeasurableAtFilter _ _) hcg.continuousAt
  let p' : ℝ → ℝ := fun h =>
    -2 * r * (1 - r ^ 2) * Real.sin h / (1 + r ^ 2 - 2 * r * Real.cos h) ^ 2
  have hdp : ∀ h : ℝ, HasDerivAt (poissonDiskKernel r) (p' h) h :=
    fun h => hasDerivAt_poissonDiskKernel hrabs h
  have hcp' : Continuous p' :=
    (continuous_const.mul Real.continuous_sin).div
      (((continuous_const.add continuous_const).sub
        (continuous_const.mul Real.continuous_cos)).pow 2)
      (fun h => pow_ne_zero 2 (poissonDiskKernel_denom_pos hrabs h).ne')
  have hcG : Continuous G := continuous_iff_continuousAt.2 fun h => (hdG h).continuousAt
  have hibp : (∫ h in (0 : ℝ)..Real.pi, poissonDiskKernel r h * (g (θ - h) + g (θ + h))) =
      poissonDiskKernel r Real.pi * G Real.pi -
        ∫ h in (0 : ℝ)..Real.pi, p' h * G h := by
    have hd_prod : ∀ h ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => poissonDiskKernel r t * G t)
          (p' h * G h + poissonDiskKernel r h * (g (θ - h) + g (θ + h))) h :=
      fun h _ => (hdp h).mul (hdG h)
    have hci1 : IntervalIntegrable (fun h => p' h * G h) MeasureTheory.volume 0 Real.pi :=
      (hcp'.mul hcG).intervalIntegrable 0 Real.pi
    have hci2 : IntervalIntegrable
        (fun h => poissonDiskKernel r h * (g (θ - h) + g (θ + h)))
        MeasureTheory.volume 0 Real.pi :=
      ((poissonDiskKernel_continuous hrabs).mul
        ((hg.comp (continuous_const.sub continuous_id)).add
          (hg.comp (continuous_const.add continuous_id)))).intervalIntegrable 0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hci1.add hci2)
    rw [intervalIntegral.integral_add hci1 hci2] at hftc
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, mul_zero, sub_zero] at hftc
    linarith
  have hibp_const : 2 * Real.pi =
      poissonDiskKernel r Real.pi * (2 * Real.pi) -
        ∫ h in (0 : ℝ)..Real.pi, p' h * (2 * h) := by
    have hd_prod : ∀ h ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => poissonDiskKernel r t * (2 * t))
          (p' h * (2 * h) + poissonDiskKernel r h * 2) h :=
      fun h _ => ((hdp h).mul ((hasDerivAt_id' h).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hci1 : IntervalIntegrable (fun h => p' h * (2 * h)) MeasureTheory.volume 0 Real.pi :=
      (hcp'.mul (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    have hci2 : IntervalIntegrable (fun h => poissonDiskKernel r h * 2)
        MeasureTheory.volume 0 Real.pi :=
      ((poissonDiskKernel_continuous hrabs).mul continuous_const).intervalIntegrable 0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hci1.add hci2)
    rw [intervalIntegral.integral_add hci1 hci2, mul_zero, mul_zero, sub_zero] at hftc
    have hhalf : (∫ h in (0 : ℝ)..Real.pi, poissonDiskKernel r h * 2) = 2 * Real.pi := by
      rw [intervalIntegral.integral_mul_const]
      have hsh := (poissonDiskKernel_periodic r).intervalIntegral_add_eq 0 (-Real.pi)
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
      have hfull := integral_poissonDiskKernel_two_pi hrabs
      rw [hsh, ← intervalIntegral.integral_add_adjacent_intervals
        ((poissonDiskKernel_continuous hrabs).intervalIntegrable (-Real.pi) 0)
        ((poissonDiskKernel_continuous hrabs).intervalIntegrable 0 Real.pi)] at hfull
      have hneg := intervalIntegral.integral_comp_neg (poissonDiskKernel r) (a := 0) (b := Real.pi)
      simp only [neg_zero, poissonDiskKernel_even] at hneg
      linarith
    linarith
  have hneg_p' : ∀ h ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ -p' h := by
    intro h hh
    dsimp only [p']
    have hsin : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh.1 hh.2
    have hnum : 0 ≤ 2 * r * (1 - r ^ 2) * Real.sin h :=
      mul_nonneg (by nlinarith) hsin
    have hden : 0 < (1 + r ^ 2 - 2 * r * Real.cos h) ^ 2 :=
      sq_pos_of_pos (poissonDiskKernel_denom_pos hrabs h)
    rw [show -(-2 * r * (1 - r ^ 2) * Real.sin h / (1 + r ^ 2 - 2 * r * Real.cos h) ^ 2) =
      2 * r * (1 - r ^ 2) * Real.sin h / (1 + r ^ 2 - 2 * r * Real.cos h) ^ 2 by ring]
    exact div_nonneg hnum hden.le
  have hint_le : (∫ h in (0 : ℝ)..Real.pi, (-p' h) * G h) ≤
      lam * ∫ h in (0 : ℝ)..Real.pi, (-p' h) * (2 * h) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpi.le
      ((hcp'.neg.mul hcG).intervalIntegrable 0 Real.pi)
      ((continuous_const.mul (hcp'.neg.mul
        (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi) fun h hh => ?_
    have := mul_le_mul_of_nonneg_left (hle_avg h hh) (hneg_p' h hh)
    linarith
  have hterm1 : poissonDiskKernel r Real.pi * G Real.pi ≤
      lam * (poissonDiskKernel r Real.pi * (2 * Real.pi)) := by
    have := mul_le_mul_of_nonneg_left (hle_avg Real.pi ⟨hpi.le, le_rfl⟩)
      (poissonDiskKernel_pos hrabs Real.pi).le
    linarith
  have hneg_int1 : -(∫ h in (0 : ℝ)..Real.pi, p' h * G h) =
      ∫ h in (0 : ℝ)..Real.pi, (-p' h) * G h := by
    simp [neg_mul, intervalIntegral.integral_neg]
  have hneg_int2 : -(∫ h in (0 : ℝ)..Real.pi, p' h * (2 * h)) =
      ∫ h in (0 : ℝ)..Real.pi, (-p' h) * (2 * h) := by
    simp [neg_mul, intervalIntegral.integral_neg]
  have htot_le : (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ) ≤
      lam * (2 * Real.pi) := by
    calc (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ)
        ≤ poissonDiskKernel r Real.pi * (lam * (2 * Real.pi)) +
            lam * ∫ h in (0 : ℝ)..Real.pi, (-p' h) * (2 * h) := by
          rw [hconv_eq]; linarith
      _ = lam * (poissonDiskKernel r Real.pi * (2 * Real.pi) +
            ∫ h in (0 : ℝ)..Real.pi, (-p' h) * (2 * h)) := by ring
      _ = lam * (2 * Real.pi) := by rw [← hneg_int2, ← sub_eq_add_neg, ← hibp_const]
  have : (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ) ≤
      lam := by
    rw [inv_mul_le_iff₀ h2pi]
    linarith
  have _ := hnn
  linarith

/-- Cyclic projection of an open interval `(a, b)` onto `[0, 2π)`. -/
private def cyclicArc (a b : ℝ) : Set ℝ :=
  {φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ∃ k : ℤ, φ + k * (2 * Real.pi) ∈ Set.Ioo a b}

/-- Any cyclic-inclusion-minimal finite family of open intervals of lengths at most `2π` covers
every point of `[0, 2π)` at most twice. -/
private lemma cyclic_minimal_multiplicity_le_two {m : ℕ} (S : Finset (Fin m))
    (a b : Fin m → ℝ) (_hlen : ∀ j ∈ S, 0 < b j - a j ∧ b j - a j ≤ 2 * Real.pi)
    (hmin : ∀ i ∈ S, ¬ (cyclicArc (a i) (b i) ⊆ ⋃ j ∈ S.erase i, cyclicArc (a j) (b j)))
    (φ : ℝ) :
    ∀ [DecidablePred (fun j => φ ∈ cyclicArc (a j) (b j))],
      (S.filter (fun j => φ ∈ cyclicArc (a j) (b j))).card ≤ 2 := by
  intro _
  classical
  set F : Finset (Fin m) := S.filter (fun j => φ ∈ cyclicArc (a j) (b j))
  by_contra hgt
  have hcard : 2 < F.card := lt_of_not_ge hgt
  obtain ⟨T, hTF, hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ F.card by omega)
  have hT_ne : T.Nonempty := Finset.card_pos.1 (by omega)
  -- For each j ∈ T, pick k_j : ℤ with φ + k_j * 2π ∈ (a j, b j), so φ ∈ (a' j, b' j).
  have hex_k : ∀ j, ∃ k : ℤ, j ∈ T → φ + k * (2 * Real.pi) ∈ Set.Ioo (a j) (b j) := by
    intro j
    by_cases hj : j ∈ T
    · have hjF := (Finset.mem_filter.1 (hTF hj)).2
      rcases hjF.2 with ⟨k, hk⟩
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose kf hkf using hex_k
  let a' : Fin m → ℝ := fun j => a j - kf j * (2 * Real.pi)
  let b' : Fin m → ℝ := fun j => b j - kf j * (2 * Real.pi)
  have hφ_in : ∀ j ∈ T, a' j < φ ∧ φ < b' j := by
    intro j hj
    have h := hkf j hj
    exact ⟨by dsimp [a']; linarith [h.1], by dsimp [b']; linarith [h.2]⟩
  obtain ⟨jl, hjlT, hjl_min⟩ := T.exists_min_image a' hT_ne
  obtain ⟨jr, hjrT, hjr_max⟩ := T.exists_max_image b' hT_ne
  have hex_mid : ∃ jm ∈ T, jm ≠ jl ∧ jm ≠ jr := by
    have hsub : (T.erase jl).erase jr ⊆ T :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hpos : 0 < ((T.erase jl).erase jr).card := by
      have h1 : (T.erase jl).card = 2 := by rw [Finset.card_erase_of_mem hjlT, hT3]
      have h2 := Finset.card_erase_le (s := T.erase jl) (a := jr)
      by_cases hmem : jr ∈ T.erase jl
      · rw [Finset.card_erase_of_mem hmem, h1]; norm_num
      · rw [Finset.erase_eq_of_notMem hmem, h1]; norm_num
    obtain ⟨jm, hjm⟩ := Finset.card_pos.1 hpos
    have hjm1 : jm ≠ jr := Finset.ne_of_mem_erase hjm
    have hjm2 : jm ∈ T.erase jl := Finset.mem_of_mem_erase hjm
    exact ⟨jm, hsub hjm, Finset.ne_of_mem_erase hjm2, hjm1⟩
  rcases hex_mid with ⟨jm, hjmT, hne_l, hne_r⟩
  have hjmS : jm ∈ S := (Finset.mem_filter.1 (hTF hjmT)).1
  have hjlS : jl ∈ S := (Finset.mem_filter.1 (hTF hjlT)).1
  have hjrS : jr ∈ S := (Finset.mem_filter.1 (hTF hjrT)).1
  apply hmin jm hjmS
  intro ψ hψ
  rcases hψ with ⟨hψ_ico, km, hkm⟩
  set y : ℝ := ψ + (km - kf jm) * (2 * Real.pi)
  have hy_in : y ∈ Set.Ioo (a' jm) (b' jm) := by
    dsimp only [y, a', b']
    exact ⟨by linarith [hkm.1], by linarith [hkm.2]⟩
  rcases le_or_gt y φ with hyle | hygt
  · refine Set.mem_biUnion (Finset.mem_erase.2 ⟨hne_l.symm, hjlS⟩) ⟨hψ_ico, km - kf jm + kf jl, ?_⟩
    have hal : a' jl ≤ a' jm := hjl_min jm hjmT
    have hbl : φ < b' jl := (hφ_in jl hjlT).2
    have h1 : a' jl < y := lt_of_le_of_lt hal hy_in.1
    have h2 : y < b' jl := lt_of_le_of_lt hyle hbl
    dsimp only [y, a', b'] at h1 h2
    push_cast at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  · refine Set.mem_biUnion (Finset.mem_erase.2 ⟨hne_r.symm, hjrS⟩) ⟨hψ_ico, km - kf jm + kf jr, ?_⟩
    have har : a' jr < φ := (hφ_in jr hjrT).1
    have hbr : b' jm ≤ b' jr := hjr_max jm hjmT
    have h1 : a' jr < y := lt_trans har hygt
    have h2 : y < b' jr := lt_of_lt_of_le hy_in.2 hbr
    dsimp only [y, a', b'] at h1 h2
    push_cast at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩

private lemma integral_cyclicArc {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) {a b : ℝ}
    (hpos : 0 < b - a) (hlen : b - a ≤ 2 * Real.pi) :
    (∫ φ in a..b, g φ) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, Set.indicator (cyclicArc a b) g φ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- Shift (a, b) by an integer multiple of 2π so that a' ∈ [0, 2π).
  set k₀ : ℤ := ⌊a / (2 * Real.pi)⌋
  set a' : ℝ := a - k₀ * (2 * Real.pi)
  set b' : ℝ := b - k₀ * (2 * Real.pi)
  have ha'0 : 0 ≤ a' := by
    dsimp only [a']
    have := (le_div_iff₀ h2pi).1 (Int.floor_le (a / (2 * Real.pi)))
    linarith
  have ha'1 : a' < 2 * Real.pi := by
    dsimp only [a']
    have := (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one (a / (2 * Real.pi)))
    linarith
  have hb'a' : b' - a' = b - a := by dsimp [a', b']; ring
  have hshift_int : (∫ φ in a..b, g φ) = ∫ φ in a'..b', g φ := by
    have hc := intervalIntegral.integral_comp_add_right g (k₀ * (2 * Real.pi)) (a := a') (b := b')
    simp only [show a' + k₀ * (2 * Real.pi) = a by dsimp [a']; ring,
      show b' + k₀ * (2 * Real.pi) = b by dsimp [b']; ring] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun φ _ => hper.int_mul k₀ φ
  have hshift_arc : cyclicArc a b = cyclicArc a' b' := by
    ext φ
    simp only [cyclicArc, Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    refine ⟨fun ⟨k, hk⟩ => ⟨k - k₀, ?_⟩, fun ⟨k, hk⟩ => ⟨k + k₀, ?_⟩⟩
    · dsimp only [a', b']; push_cast; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · dsimp only [a', b'] at hk; push_cast; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  rw [hshift_int, hshift_arc]
  rcases le_or_gt b' (2 * Real.pi) with hno_wrap | hwrap
  · have harc_eq : cyclicArc a' b' = Set.Ioo a' b' := by
      ext φ
      simp only [cyclicArc, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo]
      refine ⟨fun ⟨hφ, k, hk⟩ => ?_, fun hφ =>
        ⟨⟨ha'0.trans hφ.1.le, hφ.2.trans_le hno_wrap⟩, 0, by simpa using hφ⟩⟩
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hposk
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          nlinarith [hφ.2, hk.1]
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hposk
          nlinarith [hφ.1, hk.2]
      subst hk0
      simpa using hk
    rw [harc_eq, intervalIntegral.integral_of_le h2pi.le,
      MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.Measure.restrict_restrict
      measurableSet_Ioo, (Set.inter_eq_self_of_subset_left (fun x (hx : x ∈ Set.Ioo a' b') =>
        show x ∈ Set.Ioc 0 (2 * Real.pi) from
          ⟨lt_of_le_of_lt ha'0 hx.1, hx.2.le.trans hno_wrap⟩)),
      intervalIntegral.integral_of_le (by linarith : a' ≤ b'),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  · have hb'_le : b' ≤ a' + 2 * Real.pi := by linarith
    have harc_eq : cyclicArc a' b' =
        Set.Ico 0 (b' - 2 * Real.pi) ∪ Set.Ioo a' (2 * Real.pi) := by
      ext φ
      simp only [cyclicArc, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union, Set.mem_Ioo]
      refine ⟨fun ⟨hφ, k, hk⟩ => ?_, fun h => ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk
          exact Or.inr ⟨hk.1, hφ.2⟩
        · by_cases hk1 : k = 1
          · subst hk1; simp only [Int.cast_one, one_mul] at hk
            exact Or.inl ⟨hφ.1, by linarith [hk.2]⟩
          · exfalso
            rcases lt_or_gt_of_ne hk0 with hneg | hposk
            · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
              nlinarith [hφ.2, hk.1]
            · have : (2 : ℝ) ≤ (k : ℝ) := by
                have hge2 : 2 ≤ k := by omega
                exact_mod_cast hge2
              nlinarith [hφ.1, hk.2]
      · rcases h with hl | hr
        · exact ⟨⟨hl.1, by linarith [hl.2]⟩, 1,
            by simp only [Int.cast_one, one_mul]; exact ⟨by linarith [hl.1], by linarith [hl.2]⟩⟩
        · exact ⟨⟨ha'0.trans hr.1.le, hr.2⟩, 0,
            by simp only [Int.cast_zero, zero_mul, add_zero]; exact ⟨hr.1, hr.2.trans hwrap⟩⟩
    have hdisj : Disjoint (Set.Ioo 0 (b' - 2 * Real.pi)) (Set.Ioo a' (2 * Real.pi)) :=
      Set.disjoint_left.2 fun φ h1 h2 => by linarith [h1.2, h2.1]
    have hmeas_arc : MeasurableSet (cyclicArc a' b') := by
      rw [harc_eq]; exact measurableSet_Ico.union measurableSet_Ioo
    rw [intervalIntegral.integral_of_le h2pi.le, MeasureTheory.integral_indicator hmeas_arc,
      MeasureTheory.Measure.restrict_restrict hmeas_arc]
    have hinter : cyclicArc a' b' ∩ Set.Ioc 0 (2 * Real.pi) =
        Set.Ioo 0 (b' - 2 * Real.pi) ∪ Set.Ioo a' (2 * Real.pi) := by
      rw [harc_eq]; ext φ
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico, Set.mem_Ioo, Set.mem_Ioc]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
      · rcases h1 with hl | hr
        · exact Or.inl ⟨h2.1, hl.2⟩
        · exact Or.inr hr
      · rcases h with hl | hr
        · exact ⟨Or.inl ⟨hl.1.le, hl.2⟩, hl.1, by linarith [hl.2]⟩
        · exact ⟨Or.inr hr, lt_of_le_of_lt ha'0 hr.1, hr.2.le⟩
    have hdisj' : Disjoint (Set.Ioo (0 : ℝ) (b' - 2 * Real.pi)) (Set.Ioo a' (2 * Real.pi)) :=
      Set.disjoint_left.2 fun φ h1 h2 => by linarith [h1.2, h2.1]
    rw [hinter, MeasureTheory.setIntegral_union hdisj' measurableSet_Ioo
      ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
      ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ b' - 2 * Real.pi),
      ← intervalIntegral.integral_of_le ha'1.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable a' (2 * Real.pi)) (hg.intervalIntegrable (2 * Real.pi) b')]
    have hwrap_int : (∫ φ in (2 * Real.pi)..b', g φ) =
        ∫ φ in (0 : ℝ)..(b' - 2 * Real.pi), g φ := by
      have hc := intervalIntegral.integral_comp_add_right g (2 * Real.pi)
        (a := 0) (b := b' - 2 * Real.pi)
      simp only [zero_add, sub_add_cancel] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun φ _ => hper φ
    rw [hwrap_int, add_comm]

/-- Weak-type `(1, 1)` inequality with constant `2` for the circular Poisson radial maximal
operator on nonnegative continuous `2π`-periodic functions. -/
private lemma poissonRadialMax_weak_l1 {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (hnn : ∀ φ, 0 ≤ g φ)
    {lam : ℝ} (hlam : 0 < lam) :
    MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ} ≤
      ENNReal.ofReal (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- First prove the strict-threshold bound for every μ > 0.
  have hstrict : ∀ μ : ℝ, 0 < μ →
      MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
          ∃ h ∈ Set.Ioc (0 : ℝ) Real.pi, μ * (2 * h) < ∫ φ in (θ - h)..(θ + h), g φ} ≤
        ENNReal.ofReal (2 * μ⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) := by
    intro μ hμ
    set Ω : Set ℝ :=
      {θ : ℝ | ∃ h ∈ Set.Ioc (0 : ℝ) Real.pi, μ * (2 * h) < ∫ φ in (θ - h)..(θ + h), g φ}
    have hΩ_open : IsOpen Ω := by
      have heq : Ω = ⋃ h ∈ Set.Ioc (0 : ℝ) Real.pi,
          {θ : ℝ | μ * (2 * h) < ∫ φ in (θ - h)..(θ + h), g φ} := by
        ext θ; simp [Ω]
      rw [heq]
      refine isOpen_biUnion fun h _ => ?_
      have hprim : Continuous (fun x : ℝ => ∫ φ in (0 : ℝ)..x, g φ) :=
        intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
      have hc : Continuous (fun θ : ℝ => ∫ φ in (θ - h)..(θ + h), g φ) := by
        have hrew : (fun θ : ℝ => ∫ φ in (θ - h)..(θ + h), g φ) =
            fun θ : ℝ => (∫ φ in (0 : ℝ)..(θ + h), g φ) - ∫ φ in (0 : ℝ)..(θ - h), g φ := by
          ext θ
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 (θ - h))
            (hg.intervalIntegrable (μ := MeasureTheory.volume) (θ - h) (θ + h))]
        rw [hrew]
        exact (hprim.comp (continuous_id.add continuous_const)).sub
          (hprim.comp (continuous_id.sub continuous_const))
      exact isOpen_lt continuous_const hc
    have hE_meas : MeasurableSet (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ Ω) :=
      measurableSet_Ico.inter hΩ_open.measurableSet
    -- Inner regularity by compact subsets K ⊆ Ico 0 (2π) ∩ Ω.
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨K, hK_sub, hK_comp, hcK⟩ := hE_meas.exists_lt_isCompact hc
    have hcov : ∀ θ : ℝ, ∃ h : ℝ,
        (θ ∈ K → h ∈ Set.Ioc (0 : ℝ) Real.pi) ∧
        (θ ∈ K → μ * (2 * h) < ∫ φ in (θ - h)..(θ + h), g φ) := fun θ => by
      by_cases hθ : θ ∈ K
      · rcases (hK_sub hθ).2 with ⟨h, hm, hgt⟩
        exact ⟨h, fun _ => hm, fun _ => hgt⟩
      · exact ⟨1, fun h' => absurd h' hθ, fun h' => absurd h' hθ⟩
    choose hf hhf_mem hhf_gt using hcov
    obtain ⟨t, ht_sub, ht_cov⟩ := hK_comp.elim_nhds_subcover
      (fun θ => Set.Ioo (θ - hf θ) (θ + hf θ))
      (fun θ hθ => Ioo_mem_nhds (by linarith [(hhf_mem θ hθ).1]) (by linarith [(hhf_mem θ hθ).1]))
    -- Index t by Fin m and extract a cyclic-inclusion-minimal subset S ⊆ Finset.univ.
    classical
    set m : ℕ := t.card
    let e : Fin m ≃ t := (t.equivFin).symm
    let a : Fin m → ℝ := fun j => (e j).1 - hf (e j).1
    let b : Fin m → ℝ := fun j => (e j).1 + hf (e j).1
    have hK_cyc : K ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin m)), cyclicArc (a j) (b j) := by
      intro θ hθ
      have h1 := ht_cov hθ
      simp only [Set.mem_iUnion] at h1
      rcases h1 with ⟨x, hxt, hθx⟩
      let j : Fin m := e.symm ⟨x, hxt⟩
      refine Set.mem_biUnion (Finset.mem_univ j) ⟨(hK_sub hθ).1, 0, ?_⟩
      simpa only [a, b, j, Equiv.apply_symm_apply, Int.cast_zero, zero_mul, add_zero] using hθx
    have hex_min : ∀ S₀ : Finset (Fin m),
        (K ⊆ ⋃ j ∈ S₀, cyclicArc (a j) (b j)) →
        ∃ S ⊆ S₀, (K ⊆ ⋃ j ∈ S, cyclicArc (a j) (b j)) ∧
          ∀ i ∈ S, ¬ (cyclicArc (a i) (b i) ⊆ ⋃ j ∈ S.erase i, cyclicArc (a j) (b j)) := by
      intro S₀
      induction S₀ using Finset.strongInduction with
      | H S₀ ih =>
        intro hcovS
        by_cases hok :
            ∀ i ∈ S₀, ¬ (cyclicArc (a i) (b i) ⊆ ⋃ j ∈ S₀.erase i, cyclicArc (a j) (b j))
        · exact ⟨S₀, Finset.Subset.refl _, hcovS, hok⟩
        · simp only [not_forall, Classical.not_not] at hok
          rcases hok with ⟨i, hiS, hisub⟩
          have hcov' : K ⊆ ⋃ j ∈ S₀.erase i, cyclicArc (a j) (b j) := by
            intro θ hθ
            have hm := hcovS hθ
            simp only [Set.mem_iUnion] at hm ⊢
            rcases hm with ⟨j, hjS, hθj⟩
            by_cases hji : j = i
            · subst hji
              have := hisub hθj
              simpa using this
            · exact ⟨j, Finset.mem_erase.2 ⟨hji, hjS⟩, hθj⟩
          obtain ⟨S, hSS, hSc, hSm⟩ := ih (S₀.erase i) (Finset.erase_ssubset hiS) hcov'
          exact ⟨S, hSS.trans (Finset.erase_subset i S₀), hSc, hSm⟩
    obtain ⟨S, _, hS_cov, hS_min⟩ := hex_min Finset.univ hK_cyc
    have hlen : ∀ j ∈ S, 0 < b j - a j ∧ b j - a j ≤ 2 * Real.pi := by
      intro j _
      have hh := hhf_mem (e j).1 (ht_sub (e j).1 (e j).2)
      dsimp only [a, b]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hvol_arc : ∀ j ∈ S, MeasureTheory.volume (cyclicArc (a j) (b j)) ≤
        ENNReal.ofReal (b j - a j) := by
      intro j hj
      have hsub_arc : cyclicArc (a j) (b j) ⊆
          Set.Ioo (a j) (b j) ∪
            (Set.Ioo (a j - 2 * Real.pi) (b j - 2 * Real.pi) ∪
              Set.Ioo (a j + 2 * Real.pi) (b j + 2 * Real.pi)) := by
        intro φ ⟨hφ, k, hk⟩
        have hx : (e j).1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
          (hK_sub (ht_sub (e j).1 (e j).2)).1
        have hh := hhf_mem (e j).1 (ht_sub (e j).1 (e j).2)
        have ha_gt : -Real.pi ≤ a j := by dsimp [a]; linarith [hx.1, hh.2]
        have hb_lt : b j ≤ 3 * Real.pi := by dsimp [b]; linarith [hx.2, hh.2]
        by_cases hk0 : k = 0
        · subst hk0; exact Or.inl (by simpa using hk)
        · by_cases hk1 : k = 1
          · subst hk1; simp only [Int.cast_one, one_mul] at hk
            exact Or.inr (Or.inl ⟨by linarith [hk.1], by linarith [hk.2]⟩)
          · by_cases hkm1 : k = -1
            · subst hkm1; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
              exact Or.inr (Or.inr ⟨by linarith [hk.1], by linarith [hk.2]⟩)
            · exfalso
              rcases lt_or_gt_of_ne hk0 with hneg | hposk
              · have hle2 : k ≤ -2 := by omega
                have : (k : ℝ) ≤ -2 := by exact_mod_cast hle2
                nlinarith [hφ.2, hk.1]
              · have hge2 : 2 ≤ k := by omega
                have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge2
                nlinarith [hφ.1, hk.2]
      -- Better: exact volume via integral_cyclicArc with constant 1!
      have hint1 := integral_cyclicArc continuous_const (fun _ => rfl : Function.Periodic
        (fun _ : ℝ => (1 : ℝ)) (2 * Real.pi)) (hlen j hj).1 (hlen j hj).2
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint1
      have hmeas : MeasurableSet (cyclicArc (a j) (b j)) := by
        have heq : cyclicArc (a j) (b j) = Set.Ico 0 (2 * Real.pi) ∩
            ⋃ k : ℤ, (fun φ : ℝ => φ + k * (2 * Real.pi)) ⁻¹' Set.Ioo (a j) (b j) := by
          ext φ; simp only [cyclicArc, Set.mem_ofPred_eq, Set.mem_inter_iff,
            Set.mem_iUnion, Set.mem_preimage]
        rw [heq]
        exact measurableSet_Ico.inter (MeasurableSet.iUnion fun k =>
          measurableSet_Ioo.preimage (continuous_id.add continuous_const).measurable)
      rw [intervalIntegral.integral_of_le h2pi.le, MeasureTheory.integral_indicator hmeas,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_restrict_apply hmeas] at hint1
      have hvol_eq : MeasureTheory.volume (cyclicArc (a j) (b j) ∩ Set.Ioc 0 (2 * Real.pi)) =
          MeasureTheory.volume (cyclicArc (a j) (b j)) := by
        have hsub0 : cyclicArc (a j) (b j) ⊆
            (cyclicArc (a j) (b j) ∩ Set.Ioc 0 (2 * Real.pi)) ∪ {0} := by
          intro φ hφ
          rcases eq_or_lt_of_le hφ.1.1 with rfl | hpos
          · exact Or.inr rfl
          · exact Or.inl ⟨hφ, hpos, hφ.1.2.le⟩
        refine le_antisymm (MeasureTheory.measure_mono Set.inter_subset_left) ?_
        calc MeasureTheory.volume (cyclicArc (a j) (b j))
            ≤ MeasureTheory.volume (cyclicArc (a j) (b j) ∩ Set.Ioc 0 (2 * Real.pi)) +
                MeasureTheory.volume ({(0 : ℝ)} : Set ℝ) :=
              (MeasureTheory.measure_mono hsub0).trans (MeasureTheory.measure_union_le _ _)
          _ = MeasureTheory.volume (cyclicArc (a j) (b j) ∩ Set.Ioc 0 (2 * Real.pi)) := by simp
      have hfin : MeasureTheory.volume (cyclicArc (a j) (b j)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono
          (fun φ hφ => hφ.1 : cyclicArc (a j) (b j) ⊆ Set.Ico 0 (2 * Real.pi)))
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
      rw [MeasureTheory.measureReal_def, hvol_eq] at hint1
      rw [hint1, ENNReal.ofReal_toReal hfin]
    have hsum_len : ∑ j ∈ S, (b j - a j) ≤
        2 * μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ := by
      have hterm : ∀ j ∈ S, b j - a j ≤
          μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, Set.indicator (cyclicArc (a j) (b j)) g φ := by
        intro j hj
        rw [← integral_cyclicArc hg hper (hlen j hj).1 (hlen j hj).2]
        have hgt := hhf_gt (e j).1 (ht_sub (e j).1 (e j).2)
        have hba : b j - a j = 2 * hf (e j).1 := by dsimp [a, b]; ring
        rw [hba, le_inv_mul_iff₀ hμ]
        exact hgt.le
      have hci_arc : ∀ j ∈ S, IntervalIntegrable
          (Set.indicator (cyclicArc (a j) (b j)) g) MeasureTheory.volume 0 (2 * Real.pi) := by
        intro j _
        have hmeas : MeasurableSet (cyclicArc (a j) (b j)) := by
          have heq : cyclicArc (a j) (b j) = Set.Ico 0 (2 * Real.pi) ∩
              ⋃ k : ℤ, (fun φ : ℝ => φ + k * (2 * Real.pi)) ⁻¹' Set.Ioo (a j) (b j) := by
            ext φ; simp only [cyclicArc, Set.mem_ofPred_eq, Set.mem_inter_iff,
            Set.mem_iUnion, Set.mem_preimage]
          rw [heq]
          exact measurableSet_Ico.inter (MeasurableSet.iUnion fun k =>
            measurableSet_Ioo.preimage (continuous_id.add continuous_const).measurable)
        refine ⟨(hg.intervalIntegrable 0 (2 * Real.pi)).1.indicator hmeas, ?_⟩
        rw [Set.Ioc_eq_empty (not_lt.2 h2pi.le)]
        exact MeasureTheory.integrableOn_empty
      calc ∑ j ∈ S, (b j - a j)
          ≤ ∑ j ∈ S, μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
              Set.indicator (cyclicArc (a j) (b j)) g φ := Finset.sum_le_sum hterm
        _ = μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
              ∑ j ∈ S, Set.indicator (cyclicArc (a j) (b j)) g φ := by
            rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum hci_arc]
        _ ≤ μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, 2 * g φ := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hμ.le)
            refine intervalIntegral.integral_mono_on h2pi.le
              (IntervalIntegrable.sum S hci_arc |> fun h =>
                h.congr fun φ _ => by simp only [Finset.sum_apply])
              ((continuous_const.mul hg).intervalIntegrable 0 (2 * Real.pi)) fun φ _ => ?_
            have hsum_eq : ∑ j ∈ S, Set.indicator (cyclicArc (a j) (b j)) g φ =
                ((S.filter (fun j => φ ∈ cyclicArc (a j) (b j))).card : ℝ) * g φ := by
              rw [Finset.sum_indicator_eq_sum_filter]
              simp
            rw [hsum_eq]
            have hmult : ((S.filter (fun j => φ ∈ cyclicArc (a j) (b j))).card : ℝ) ≤ 2 := by
              exact_mod_cast cyclic_minimal_multiplicity_le_two S a b hlen hS_min φ
            exact mul_le_mul_of_nonneg_right hmult (hnn φ)
        _ = 2 * μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ := by
            rw [intervalIntegral.integral_const_mul]; ring
    have hK_le : MeasureTheory.volume K ≤
        ENNReal.ofReal (2 * μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ) := by
      calc MeasureTheory.volume K
          ≤ MeasureTheory.volume (⋃ j ∈ S, cyclicArc (a j) (b j)) :=
            MeasureTheory.measure_mono hS_cov
        _ ≤ ∑ j ∈ S, MeasureTheory.volume (cyclicArc (a j) (b j)) :=
            MeasureTheory.measure_biUnion_finset_le S _
        _ ≤ ∑ j ∈ S, ENNReal.ofReal (b j - a j) := Finset.sum_le_sum hvol_arc
        _ = ENNReal.ofReal (∑ j ∈ S, (b j - a j)) :=
            (ENNReal.ofReal_sum_of_nonneg fun j hj => (hlen j hj).1.le).symm
        _ ≤ ENNReal.ofReal (2 * μ⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ) :=
            ENNReal.ofReal_le_ofReal hsum_len
    exact lt_of_lt_of_le hcK hK_le
  -- Pass from strict threshold μ = (1 - ε) * lam to non-strict lam ≤ poissonRadialMax g θ.
  have hle_all : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ} ≤
        ENNReal.ofReal (2 * ((1 - ε) * lam)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) := by
    intro ε hε
    set μ : ℝ := (1 - ε) * lam
    have hμ_pos : 0 < μ := mul_pos (by linarith [hε.2]) hlam
    have hμ_lt : μ < lam := by dsimp [μ]; nlinarith [hε.1]
    refine (MeasureTheory.measure_mono ?_).trans (hstrict μ hμ_pos)
    intro θ ⟨hθ_ico, hθ_ge⟩
    refine ⟨hθ_ico, ?_⟩
    have hlt_sup : μ < poissonRadialMax g θ := lt_of_lt_of_le hμ_lt hθ_ge
    have hne : {v : ℝ | ∃ r ∈ Set.Ico (0 : ℝ) 1,
        v = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
          poissonDiskKernel r (θ - φ) * g φ}.Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
    obtain ⟨v, ⟨r, hr, rfl⟩, hμv⟩ := exists_lt_of_lt_csSup hne hlt_sup
    exact poisson_conv_le_centered_maximal hg hper hnn hr.1 hr.2 θ hμv
  have hlim : Filter.Tendsto
      (fun ε : ℝ => ENNReal.ofReal (2 * ((1 - ε) * lam)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ))
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (ENNReal.ofReal (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ))) := by
    have hc : ContinuousAt
        (fun ε : ℝ => ENNReal.ofReal (2 * ((1 - ε) * lam)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ))
        0 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.mul
          (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).inv₀
            (by simp [hlam.ne']))).mul continuousAt_const)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnt : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle_all)

private lemma poissonRadialMax_bddAbove {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (_hnn : ∀ φ, 0 ≤ g φ) (θ : ℝ) :
    BddAbove {v : ℝ | ∃ r ∈ Set.Ico (0 : ℝ) 1,
      v = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ} := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨φM, _, hφM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi) |>.exists_isMaxOn
    (Set.nonempty_Icc.2 h2pi.le) hg.continuousOn
  set M : ℝ := g φM
  have hM : ∀ φ : ℝ, g φ ≤ M := by
    intro φ
    obtain ⟨k, hk⟩ := exists_shifted_in_Icc_pi (φ - Real.pi)
    have hmem : φ - k * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hpeq : g (φ - k * (2 * Real.pi)) = g φ := by
      simpa [sub_eq_add_neg] using hper.int_mul (-k) φ
    rw [← hpeq]
    exact hφM hmem
  refine ⟨M, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hrabs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  rw [inv_mul_le_iff₀ h2pi]
  calc (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ)
      ≤ ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * M :=
        intervalIntegral.integral_mono_on h2pi.le
          (((poissonDiskKernel_continuous hrabs).comp
            (continuous_const.sub continuous_id)).mul hg |>.intervalIntegrable _ _)
          (((poissonDiskKernel_continuous hrabs).comp
            (continuous_const.sub continuous_id)).mul continuous_const |>.intervalIntegrable _ _)
          (fun φ _ => mul_le_mul_of_nonneg_left (hM φ) (poissonDiskKernel_pos hrabs _).le)
    _ = 2 * Real.pi * M := by
        rw [intervalIntegral.integral_mul_const, integral_poissonDiskKernel_sub hrabs,
          show θ - (0 : ℝ) = (θ - 2 * Real.pi) + 2 * Real.pi by ring,
          integral_poissonDiskKernel_add_two_pi hrabs]

private lemma one_le_radialUpcrossings_iff {f : ℂ → ℝ} {lam θ : ℝ} :
    (1 : ENNReal) ≤ radialUpcrossings f lam θ ↔
      ∃ N : ℕ, 1 ≤ N ∧ HasRadialUpcrossings f lam θ N := by
  refine ⟨fun h => ?_, fun ⟨N, hN, hhas⟩ =>
    le_iSup₂_of_le N hhas (by exact_mod_cast hN)⟩
  by_contra hall
  have hle0 : radialUpcrossings f lam θ ≤ 0 := by
    refine iSup₂_le fun N hN => ?_
    have hN0 : N = 0 := by
      by_contra hne
      exact hall ⟨N, by omega, hN⟩
    simp [hN0]
  exact not_le_of_gt (zero_lt_one' ENNReal) (h.trans hle0)

private lemma hasRadialUpcrossings_one_of_ge {f : ℂ → ℝ} {lam θ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h : HasRadialUpcrossings f lam θ N) : HasRadialUpcrossings f lam θ 1 := by
  rcases h with ⟨x, y, hxy, _, hval⟩
  let i0 : Fin N := ⟨0, by omega⟩
  exact ⟨fun _ => x i0, fun _ => y i0, fun _ => hxy i0,
    fun i j hij => absurd hij (by omega), fun _ => hval i0⟩

/-- **Theorem 4 (Universal weak-type `(1, 1)` radial first-upcrossing inequality).**
For every open set `U ⊇ Metric.closedBall 0 1`, every nonnegative subharmonic function `f : ℂ → ℝ`
on `U`, and every threshold `lam > 0`, the Lebesgue measure of directions in `[0, 2π)` admitting at
least one radial `[0, lam]`-upcrossing satisfies
`volume {θ ∈ [0, 2π) | 1 ≤ U_lam(f, θ)} ≤ ENNReal.ofReal (2 * lam⁻¹ * ∫_0^{2π} f(exp(i θ)))`. -/
theorem first_upcrossing_measure_le (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ)
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z) (hlam : 0 < lam) :
    MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ} ≤
      ENNReal.ofReal (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I))) := by
  obtain ⟨g, hg_cont, hg_per, _, hg_nn, hmaj, hint_lim⟩ :=
    subharmonic_baire_poisson_approx hU hsub hnn
  have hle_n : ∀ n : ℕ,
      MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ} ≤
        ENNReal.ofReal (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g n θ) := by
    intro n
    refine (MeasureTheory.measure_mono ?_).trans
      (poissonRadialMax_weak_l1 (hg_cont n) (hg_per n) (hg_nn n) hlam)
    intro θ ⟨hθ, h1⟩
    refine ⟨hθ, ?_⟩
    obtain ⟨N, hN, hhas⟩ := one_le_radialUpcrossings_iff.1 h1
    rcases hasRadialUpcrossings_one_of_ge hN hhas with ⟨x, y, hxy, _, hval⟩
    have hy0 : 0 ≤ y 0 := le_trans (hxy 0).1 (hxy 0).2.1.le
    have hy1 : y 0 < 1 := (hxy 0).2.2
    have hconv := (hval 0).2.trans (hmaj n (y 0) θ hy0 hy1)
    exact hconv.trans (le_csSup (poissonRadialMax_bddAbove (hg_cont n) (hg_per n) (hg_nn n) θ)
      ⟨y 0, ⟨hy0, hy1⟩, rfl⟩)
  have hlim : Filter.Tendsto
      (fun n => ENNReal.ofReal (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g n θ)) Filter.atTop
      (nhds (ENNReal.ofReal (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hint_lim.const_mul (2 * lam⁻¹))
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hle_n)

private lemma poisson_eps_ratio_le_smooth {g : ℝ → ℝ} {lam ε Csm : ℝ}
    (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi))
    (hnn : ∀ θ, 0 ≤ g θ) (hlam : 0 < lam)
    (hint_pos : 0 < ∫ θ in (0 : ℝ)..2 * Real.pi, g θ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (lam / 2))
    (hsm_le : ∀ c : ℝ, (∃ (U : Set ℂ) (f : ℂ → ℝ) (μ : ℝ),
        Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
        SubharmonicOn f U ∧
        (∀ z ∈ U, 0 ≤ f z) ∧
        (0 < ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∧
        0 < μ ∧
        c = μ * (MeasureTheory.volume
              {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
                (1 : ENNReal) ≤ radialUpcrossings f μ θ}).toReal /
            (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))) →
      c ≤ Csm) :
    (lam - ε) * (MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ}).toReal /
      ((∫ θ in (0 : ℝ)..2 * Real.pi, g θ) + 2 * Real.pi * ε) ≤ Csm := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set Eg : Set ℝ :=
    {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ}
  set Ig : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, g θ
  let B : ℕ → Set ℝ := fun m =>
    {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ∃ r ∈ Set.Icc (1 / ((m : ℝ) + 3)) (1 - 1 / ((m : ℝ) + 3)),
        lam - ε / 2 ≤ (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r (θ - φ) * g φ}
  have hB_mono : Monotone B := fun m₁ m₂ hm θ ⟨hθ, r, hr, hge⟩ => by
    have hinv : 1 / ((m₂ : ℝ) + 3) ≤ 1 / ((m₁ : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 3)
    exact ⟨hθ, r, ⟨hinv.trans hr.1, hr.2.trans (by linarith)⟩, hge⟩
  have hEg_sub : Eg ⊆ ⋃ m : ℕ, B m := by
    intro θ ⟨hθ, hge⟩
    have hne : {v : ℝ | ∃ r ∈ Set.Ico (0 : ℝ) 1,
        v = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
          poissonDiskKernel r (θ - φ) * g φ}.Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne
      (show lam - ε / 2 < poissonRadialMax g θ by linarith [hε.1])
    -- Ensure r > 0 by continuity of r ↦ poissonExt g (r e^{iθ}) at r = 0.
    have hex_pos : ∃ r' ∈ Set.Ioo (0 : ℝ) 1,
        lam - ε / 2 ≤ (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel r' (θ - φ) * g φ := by
      rcases eq_or_lt_of_le hr.1 with rfl | hrp
      · have hc : ContinuousOn (fun s : ℝ => poissonExt g
            ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Ico 0 1) :=
          (poissonExt_continuousOn hg hper).comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
            (fun s hs => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_ray_of_nonneg hs.1]
              exact hs.2.le)
        have h0 : lam - ε / 2 < poissonExt g ((0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          have h0p := poissonExt_polar (g := g) (r := 0) le_rfl zero_lt_one θ
          rw [Complex.ofReal_zero] at h0p
          rwa [h0p]
        have hev := (hc 0 ⟨le_rfl, zero_lt_one⟩).eventually (lt_mem_nhds h0)
        rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
        rcases hev with ⟨δ, hδ, hδ_gt⟩
        set r' : ℝ := min (δ / 2) (1 / 2)
        have hr'0 : 0 < r' := lt_min (by linarith) (by norm_num)
        have hr'1 : r' < 1 := (min_le_right _ _).trans_lt (by norm_num)
        refine ⟨r', ⟨hr'0, hr'1⟩, ?_⟩
        rw [← poissonExt_polar hr'0.le hr'1 θ]
        have hmem_b : r' ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr'0]
          exact (min_le_left _ _).trans_lt (by linarith)
        exact (hδ_gt ⟨hmem_b, ⟨hr'0.le, hr'1⟩⟩).le
      · exact ⟨r, ⟨hrp, hr.2⟩, hgt.le⟩
    rcases hex_pos with ⟨r', hr', hge'⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / r') (1 / (1 - r')))
    refine Set.mem_iUnion.2 ⟨m, hθ, r', ⟨?_, ?_⟩, hge'⟩
    · rw [one_div_le (by positivity) hr'.1]
      have : 1 / r' < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      have := (div_lt_iff₀ hr'.1).1 this
      have : 1 / r' ≤ (m : ℝ) + 3 := by linarith
      exact this
    · have h1r : 0 < 1 - r' := sub_pos.2 hr'.2
      have : 1 / (1 - r') < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      have : 1 / ((m : ℝ) + 3) ≤ 1 - r' :=
        (one_div_le (by positivity) h1r).2 (by linarith)
      linarith
  -- Approximate g + ε/2 uniformly within ε/2 by a finite step/Riemann sum of Herglotz kernels!
  have huc : UniformContinuousOn g (Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δu, hδu, hδu_g⟩ := huc (ε / 4) (by linarith [hε.1])
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / δu)
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 => by
    subst h0; simp at hK; linarith [div_pos h2pi hδu]
  set hstep : ℝ := 2 * Real.pi / (K : ℝ)
  have hhstep_pos : 0 < hstep := div_pos h2pi (Nat.cast_pos.2 hK_pos)
  have hhstep_lt : hstep < δu := by
    dsimp only [hstep]
    rw [div_lt_iff₀ (Nat.cast_pos.2 hK_pos)]
    have := (div_lt_iff₀ hδu).1 hK
    linarith
  let aK : Fin K → ℝ := fun j => (j.1 : ℝ) * hstep
  let bK : Fin K → ℝ := fun j => ((j.1 : ℝ) + 1) * hstep
  let cK : Fin K → ℝ := fun j => g (aK j) + ε / 2
  have hcK_ge : ∀ j : Fin K, ∀ φ ∈ Set.Icc (aK j) (bK j), g φ + ε / 4 ≤ cK j := by
    intro j φ hφ
    have ha_mem : aK j ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      dsimp only [aK, hstep]
      have hj : (j.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2.le
      calc (j.1 : ℝ) * (2 * Real.pi / (K : ℝ))
          ≤ (K : ℝ) * (2 * Real.pi / (K : ℝ)) := mul_le_mul_of_nonneg_right hj (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_pos.2 hK_pos).ne'
    have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨le_trans ha_mem.1 hφ.1, hφ.2.trans ?_⟩
      dsimp only [bK, hstep]
      have hj : (j.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.2
      calc ((j.1 : ℝ) + 1) * (2 * Real.pi / (K : ℝ))
          ≤ (K : ℝ) * (2 * Real.pi / (K : ℝ)) := mul_le_mul_of_nonneg_right hj (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_pos.2 hK_pos).ne'
    have hd : dist φ (aK j) < δu := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hφ.1)]
      have : bK j - aK j = hstep := by dsimp [aK, bK]; ring
      linarith [hφ.2]
    have hlt := hδu_g φ hφ_mem (aK j) ha_mem hd
    rw [Real.dist_eq, abs_lt] at hlt
    dsimp only [cK]
    linarith [hlt.2]
  have hcK_le : ∀ j : Fin K, ∀ φ ∈ Set.Icc (aK j) (bK j), cK j ≤ g φ + ε := by
    intro j φ hφ
    have ha_mem : aK j ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      dsimp only [aK, hstep]
      have hj : (j.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2.le
      calc (j.1 : ℝ) * (2 * Real.pi / (K : ℝ))
          ≤ (K : ℝ) * (2 * Real.pi / (K : ℝ)) := mul_le_mul_of_nonneg_right hj (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_pos.2 hK_pos).ne'
    have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨le_trans ha_mem.1 hφ.1, hφ.2.trans ?_⟩
      dsimp only [bK, hstep]
      have hj : (j.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.2
      calc ((j.1 : ℝ) + 1) * (2 * Real.pi / (K : ℝ))
          ≤ (K : ℝ) * (2 * Real.pi / (K : ℝ)) := mul_le_mul_of_nonneg_right hj (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_pos.2 hK_pos).ne'
    have hd : dist φ (aK j) < δu := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hφ.1)]
      have : bK j - aK j = hstep := by dsimp [aK, bK]; ring
      linarith [hφ.2]
    have hlt := hδu_g φ hφ_mem (aK j) ha_mem hd
    rw [Real.dist_eq, abs_lt] at hlt
    dsimp only [cK]
    linarith [hlt.1, hε.1]
  have hsum_int : ∀ n : ℕ, (n ≤ K) →
      (∑ j ∈ Finset.range n, if hj : j < K then
        (cK ⟨j, hj⟩) * hstep else 0) ≤
      (∫ φ in (0 : ℝ)..((n : ℝ) * hstep), (g φ + ε)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hci_ge : ∀ a b, IntervalIntegrable (fun φ => g φ + ε) MeasureTheory.volume a b :=
        fun a b => Continuous.intervalIntegrable (by fun_prop) a b
      rw [Finset.sum_range_succ, dif_pos (by omega : n < K),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hci_ge 0 ((n : ℝ) * hstep)) (hci_ge ((n : ℝ) * hstep) (((n + 1 : ℕ) : ℝ) * hstep))]
      refine add_le_add (ih (by omega)) ?_
      have h1 : cK ⟨n, by omega⟩ * hstep =
          ∫ _ in (aK ⟨n, by omega⟩)..(bK ⟨n, by omega⟩), cK ⟨n, by omega⟩ := by
        simp [aK, bK]; ring
      rw [h1]
      simpa [aK, bK, Nat.cast_add, Nat.cast_one] using
        intervalIntegral.integral_mono_on
          (show aK ⟨n, by omega⟩ ≤ bK ⟨n, by omega⟩ by
            dsimp only [aK, bK]; linarith [hhstep_pos.le])
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          ((hg.add continuous_const).intervalIntegrable _ _)
          (fun φ hφ => hcK_le ⟨n, by omega⟩ φ hφ)
  have htot_step_le : (∑ j : Fin K, cK j * hstep) ≤ Ig + 2 * Real.pi * ε := by
    have h1 := hsum_int K le_rfl
    have h2 : (∑ j ∈ Finset.range K, if hj : j < K then cK ⟨j, hj⟩ * hstep else 0) =
        ∑ j : Fin K, cK j * hstep := by
      rw [Finset.sum_fin_eq_sum_range]
    have h3 : (K : ℝ) * hstep = 2 * Real.pi :=
      mul_div_cancel₀ _ (Nat.cast_pos.2 hK_pos).ne'
    have hge_int : (∫ φ in (0 : ℝ)..2 * Real.pi, g φ + ε) = Ig + 2 * Real.pi * ε := by
      rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm (2 * Real.pi) ε]
    rw [h2, h3, hge_int] at h1
    exact h1
  -- For each shell B m, construct a single smooth subharmonic witness f_m covering B m.
  have hBm_le : ∀ m : ℕ,
      (lam - ε) * (MeasureTheory.volume (B m)).toReal / (Ig + 2 * Real.pi * ε) ≤ Csm := by
    intro m
    set ρm : ℝ := 1 - 1 / (2 * ((m : ℝ) + 3))
    have hρm_pos : 0 < ρm := by
      have : 1 / (2 * ((m : ℝ) + 3)) ≤ (1 / 6 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      dsimp [ρm]; linarith
    have hρm_lt : ρm < 1 := by
      have : 0 < 1 / (2 * ((m : ℝ) + 3)) := by positivity
      dsimp [ρm]; linarith
    set R₀ : ℝ := ρm⁻¹
    have hR₀_gt : 1 < R₀ := (one_lt_inv₀ hρm_pos).2 hρm_lt
    let Fm : ℂ → ℂ := fun z =>
      ∑ j : Fin K, ((cK j : ℝ) : ℂ) * holomorphicArc (aK j) (bK j) ((ρm : ℂ) * z)
    have hmap : Set.MapsTo (fun z : ℂ => (ρm : ℂ) * z) (Metric.ball (0 : ℂ) R₀)
        (Metric.ball (0 : ℂ) 1) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_of_nonneg hρm_pos.le]
      exact (mul_lt_mul_of_pos_left hz hρm_pos).trans_eq (mul_inv_cancel₀ hρm_pos.ne')
    have hFmd : DifferentiableOn ℂ Fm (Metric.ball (0 : ℂ) R₀) :=
      DifferentiableOn.fun_sum fun j _ z hz =>
        (differentiableWithinAt_const _).mul
          (((differentiableOn_holomorphicArc (aK j) (bK j)).comp
            ((differentiableOn_const _).mul differentiableOn_id) hmap) z hz)
    have hFmc : ContDiffOn ℝ (⊤ : ℕ∞) Fm (Metric.ball (0 : ℂ) R₀) :=
      ContDiffOn.sum fun j _ => contDiffOn_const.mul
        ((contDiffOn_holomorphicArc (aK j) (bK j)).comp
          (contDiffOn_const.mul contDiffOn_id) hmap)
    set ηs : ℝ := min (ε / (4 * (lam + 1))) (1 / 4)
    have hηs_pos : 0 < ηs := lt_min (div_pos hε.1 (by linarith)) (by norm_num)
    set δm : ℝ := ηs ^ 2
    have hδm_pos : 0 < δm := sq_pos_of_pos hηs_pos
    set ηm : ℝ := ε / (8 * ((m : ℝ) + 3))
    have hηm_pos : 0 < ηm := div_pos hε.1 (by positivity)
    obtain ⟨hR1, hsm, hsub, hnn_f, hf0⟩ :=
      smoothPos_add_log_subharmonic hR₀_gt hδm_pos hηm_pos hFmd hFmc
    set Rm : ℝ := (1 + R₀) / 2
    let fm : ℂ → ℝ := fun z =>
      if z = 0 then 0 else smoothPos δm ((Fm z).re + ηm * Real.log ‖z‖)
    have hFm_ge : ∀ r θ : ℝ, 0 ≤ r → r ≤ 1 →
        (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi,
          poissonDiskKernel (ρm * r) (θ - φ) * g φ) + ε / 4 ≤
        (Fm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
      intro r θ hr0 hr1
      have hρr0 : 0 ≤ ρm * r := mul_nonneg hρm_pos.le hr0
      have hρr1 : ρm * r < 1 := by nlinarith
      have hρrabs : |ρm * r| < 1 := by rw [abs_of_nonneg hρr0]; exact hρr1
      have hmz : (ρm : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          ((ρm * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
      have hnw : ‖((ρm * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_ray_of_nonneg hρr0]; exact hρr1
      have hre_sum : (Fm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
          (2 * Real.pi)⁻¹ * ∑ j : Fin K,
            ∫ φ in (aK j)..(bK j), poissonDiskKernel (ρm * r) (θ - φ) * cK j := by
        simp only [Fm, Complex.re_sum, hmz, Complex.re_ofReal_mul,
          re_holomorphicArc_eq_integral _ _ hnw]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (cK j) (2 * Real.pi)⁻¹, mul_assoc,
          mul_comm (cK j), ← intervalIntegral.integral_mul_const]
        congr 1
        exact intervalIntegral.integral_congr fun φ _ => by
          rw [re_herglotz_polar φ (ρm * r) θ hρrabs]
      rw [hre_sum]
      have hpart : ∀ n : ℕ, (hn : n ≤ K) →
          (∫ φ in (0 : ℝ)..((n : ℝ) * hstep),
            poissonDiskKernel (ρm * r) (θ - φ) * (g φ + ε / 4)) ≤
          ∑ j ∈ Finset.range n, if hj : j < K then
            ∫ φ in (aK ⟨j, hj⟩)..(bK ⟨j, hj⟩),
              poissonDiskKernel (ρm * r) (θ - φ) * cK ⟨j, hj⟩ else 0 := by
        intro n hn
        have hci : ∀ a b, IntervalIntegrable
            (fun φ => poissonDiskKernel (ρm * r) (θ - φ) * (g φ + ε / 4))
            MeasureTheory.volume a b := fun a b =>
          (((poissonDiskKernel_continuous hρrabs).comp
            (continuous_const.sub continuous_id)).mul
            (hg.add continuous_const)).intervalIntegrable a b
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, dif_pos (by omega : n < K),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hci 0 ((n : ℝ) * hstep))
              (hci ((n : ℝ) * hstep) (((n + 1 : ℕ) : ℝ) * hstep))]
          refine add_le_add (ih (by omega)) ?_
          simpa [aK, bK, Nat.cast_add, Nat.cast_one] using
            intervalIntegral.integral_mono_on
              (show aK ⟨n, by omega⟩ ≤ bK ⟨n, by omega⟩ by
                dsimp only [aK, bK]; linarith [hhstep_pos.le])
              (hci _ _)
              (((poissonDiskKernel_continuous hρrabs).comp
                (continuous_const.sub continuous_id)).mul continuous_const
                |>.intervalIntegrable _ _)
              (fun φ hφ => mul_le_mul_of_nonneg_left (hcK_ge ⟨n, by omega⟩ φ hφ)
                (poissonDiskKernel_pos hρrabs _).le)
      have hpK := hpart K le_rfl
      have hfin_eq : (∑ j ∈ Finset.range K, if hj : j < K then
            ∫ φ in (aK ⟨j, hj⟩)..(bK ⟨j, hj⟩),
              poissonDiskKernel (ρm * r) (θ - φ) * cK ⟨j, hj⟩ else 0) =
          ∑ j : Fin K, ∫ φ in (aK j)..(bK j),
            poissonDiskKernel (ρm * r) (θ - φ) * cK j := by
        rw [Finset.sum_fin_eq_sum_range]
      have hKh : (K : ℝ) * hstep = 2 * Real.pi :=
        mul_div_cancel₀ _ (Nat.cast_pos.2 hK_pos).ne'
      rw [hfin_eq, hKh] at hpK
      have hadd : (∫ φ in (0 : ℝ)..2 * Real.pi,
            poissonDiskKernel (ρm * r) (θ - φ) * (g φ + ε / 4)) =
          (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel (ρm * r) (θ - φ) * g φ) +
            (ε / 4) * (2 * Real.pi) := by
        have heq : (fun φ => poissonDiskKernel (ρm * r) (θ - φ) * (g φ + ε / 4)) =
            fun φ => poissonDiskKernel (ρm * r) (θ - φ) * g φ +
              poissonDiskKernel (ρm * r) (θ - φ) * (ε / 4) := by ext φ; ring
        have hci1 : IntervalIntegrable (fun φ => poissonDiskKernel (ρm * r) (θ - φ) * g φ)
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (((poissonDiskKernel_continuous hρrabs).comp (by fun_prop)).mul hg).intervalIntegrable
            _ _
        have hci2 : IntervalIntegrable (fun φ => poissonDiskKernel (ρm * r) (θ - φ) * (ε / 4))
            MeasureTheory.volume 0 (2 * Real.pi) :=
          (((poissonDiskKernel_continuous hρrabs).comp (by fun_prop)).mul
            continuous_const).intervalIntegrable _ _
        rw [heq, intervalIntegral.integral_add hci1 hci2,
          intervalIntegral.integral_mul_const, integral_poissonDiskKernel_sub hρrabs]
        have hsh := (poissonDiskKernel_periodic (ρm * r)).intervalIntegral_add_eq
          0 (θ - 2 * Real.pi)
        rw [zero_add, show θ - 2 * Real.pi + 2 * Real.pi = θ by ring] at hsh
        rw [show θ - (0 : ℝ) = (θ - 2 * Real.pi) + 2 * Real.pi by ring,
          integral_poissonDiskKernel_add_two_pi hρrabs, mul_comm (2 * Real.pi)]
      rw [hadd] at hpK
      have := mul_le_mul_of_nonneg_left hpK (inv_nonneg.2 h2pi.le)
      have hsimp : (2 * Real.pi)⁻¹ *
          ((∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel (ρm * r) (θ - φ) * g φ) +
            ε / 4 * (2 * Real.pi)) =
          (2 * Real.pi)⁻¹ *
            (∫ φ in (0 : ℝ)..2 * Real.pi, poissonDiskKernel (ρm * r) (θ - φ) * g φ) +
            ε / 4 := by field_simp [h2pi.ne']
      linarith
    -- Every θ ∈ B m satisfies 1 ≤ radialUpcrossings fm (lam - ε) θ.
    set Em : Set ℝ :=
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        (1 : ENNReal) ≤ radialUpcrossings fm (lam - ε) θ}
    have hB_sub_E : B m ⊆ Em := by
      intro θ ⟨hθ, r, hr, hge⟩
      refine ⟨hθ, le_iSup₂_of_le (1 : ℕ) ?_ (by simp)⟩
      set y : ℝ := r / ρm
      have hy0 : 0 < y := div_pos (lt_of_lt_of_le (by positivity) hr.1) hρm_pos
      have hy1 : y < 1 := by
        rw [div_lt_one hρm_pos]
        have : 1 - 1 / ((m : ℝ) + 3) < ρm := by
          have hpos_m : 0 < ((m : ℝ) + 3)⁻¹ := inv_pos.2 (by positivity)
          have hdif : ρm - (1 - 1 / ((m : ℝ) + 3)) = ((m : ℝ) + 3)⁻¹ / 2 := by
            have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
            dsimp only [ρm]; field_simp [hm3]; ring
          linarith
        exact lt_of_le_of_lt hr.2 this
      refine ⟨fun _ => 0, fun _ => y, fun _ => ⟨le_rfl, hy0, hy1⟩,
        fun i j hij => absurd hij (by omega),
        fun _ => ⟨by rw [Complex.ofReal_zero, zero_mul]; exact if_pos rfl, ?_⟩⟩
      have hne : (y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hy0.ne') (Complex.exp_ne_zero _)
      simp only [fm, if_neg hne]
      have hρy : ρm * y = r := mul_div_cancel₀ r hρm_pos.ne'
      have hu_ge := hFm_ge y θ hy0.le hy1.le
      rw [hρy] at hu_ge
      have hlog_ge : -((m : ℝ) + 3) ≤
          Real.log ‖(y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        rw [norm_ray_of_nonneg hy0.le]
        have hy_ge : 1 / ((m : ℝ) + 3) ≤ y := by
          have : r ≤ y := (le_div_iff₀ hρm_pos).2
            (mul_le_of_le_one_right ((by positivity : (0 : ℝ) ≤ _).trans hr.1) hρm_lt.le)
          exact hr.1.trans this
        have h1 : -Real.log ((m : ℝ) + 3) ≤ Real.log y := by
          rw [← Real.log_inv, ← one_div]
          exact Real.log_le_log (by positivity) hy_ge
        have h2 : Real.log ((m : ℝ) + 3) ≤ (m : ℝ) + 3 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        linarith
      have hη_log : -(ε / 8) ≤ ηm * Real.log ‖(y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        have := mul_le_mul_of_nonneg_left hlog_ge hηm_pos.le
        have heq : ηm * -((m : ℝ) + 3) = -(ε / 8) := by
          dsimp [ηm]; field_simp [show ((m : ℝ) + 3) ≠ 0 by positivity]
        linarith
      set t : ℝ := (Fm ((y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
        ηm * Real.log ‖(y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      have ht_ge : lam - 3 * ε / 8 ≤ t := by dsimp [t]; linarith
      have ht_nn : 0 ≤ t := by linarith [hε.2]
      rcases le_or_gt t (lam + 1) with ht_cap | ht_big
      · have hsp := smoothPos_ge_sub (t := t) hηs_pos ((min_le_right _ _).trans (by norm_num))
        have hηs_le : ηs ≤ ε / (4 * (lam + 1)) := min_le_left _ _
        have hηs_1 : ηs ≤ 1 := (min_le_right _ _).trans (by norm_num)
        have hprod : ηs * (t - ηs) ≤ ε / 4 := by
          have h1 : t - ηs ≤ lam + 1 := by linarith
          rcases le_or_gt (t - ηs) 0 with hnp | hp
          · have : ηs * (t - ηs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hηs_pos.le hnp
            linarith [hε.1]
          · calc ηs * (t - ηs) ≤ (ε / (4 * (lam + 1))) * (lam + 1) :=
                mul_le_mul hηs_le h1 hp.le (div_nonneg hε.1.le (by linarith))
              _ = ε / 4 := by field_simp [show lam + 1 ≠ 0 by linarith]
        have hηs_le2 : ηs ≤ ε / 4 := by
          calc ηs ≤ ε / (4 * (lam + 1)) := hηs_le
            _ ≤ ε / 4 := div_le_div_of_nonneg_left hε.1.le (by norm_num) (by linarith)
        dsimp [δm] at hsp ⊢
        nlinarith
      · have hmon : smoothPos δm (lam + 1) ≤ smoothPos δm t := smoothPos_mono hδm_pos ht_big.le
        have hsp := smoothPos_ge_sub hηs_pos ((min_le_right _ _).trans (by norm_num))
          (t := lam + 1)
        have hηs_1 : ηs ≤ 1 / 4 := min_le_right _ _
        have hηs_le : ηs ≤ ε / (4 * (lam + 1)) := min_le_left _ _
        have h1 : lam + 1 - ηs * (lam + 1) - ηs ≤ (1 - ηs) * (lam + 1 - ηs) := by nlinarith
        have h2 : ηs * (lam + 1) ≤ ε / 4 := by
          calc ηs * (lam + 1) ≤ (ε / (4 * (lam + 1))) * (lam + 1) :=
                mul_le_mul_of_nonneg_right hηs_le (by linarith)
            _ = ε / 4 := by field_simp [show lam + 1 ≠ 0 by linarith]
        dsimp only [δm] at hmon ⊢
        linarith [hε.1]
    -- Boundary integral of fm is positive and ≤ Ig + 2π ε.
    have hfm_int_pos :
        0 < ∫ θ in (0 : ℝ)..2 * Real.pi, fm (Complex.exp ((θ : ℂ) * Complex.I)) := by
      have hcb1 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) Rm :=
        Metric.closedBall_subset_ball hR1
      have hcf : Continuous (fun θ : ℝ => fm (Complex.exp ((θ : ℂ) * Complex.I))) :=
        (hsm.continuousOn.mono hcb1).comp_continuous
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          (fun θ => by simp)
      refine intervalIntegral.integral_pos h2pi hcf.continuousOn
        (fun θ _ => hnn_f _ (hcb1 (by simp))) ⟨0, ⟨le_rfl, h2pi.le⟩, ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, fm, if_neg one_ne_zero,
        norm_one, Real.log_one, mul_zero, add_zero]
      refine smoothPos_pos_of_pos hδm_pos ?_
      have h1 := hFm_ge 1 0 zero_le_one le_rfl
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero] at h1
      have hρabs : |ρm| < 1 := by rw [abs_of_nonneg hρm_pos.le]; exact hρm_lt
      have hnn_int : 0 ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
          poissonDiskKernel (ρm * 1) (0 - φ) * g φ :=
        mul_nonneg (inv_nonneg.2 h2pi.le) (intervalIntegral.integral_nonneg h2pi.le fun φ _ =>
          mul_nonneg (poissonDiskKernel_pos (by simpa using hρabs) _).le (hnn φ))
      linarith [hε.1]
    have hfm_int_le :
        (∫ θ in (0 : ℝ)..2 * Real.pi, fm (Complex.exp ((θ : ℂ) * Complex.I))) ≤
          Ig + 2 * Real.pi * ε := by
      have hcb1 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) Rm :=
        Metric.closedBall_subset_ball hR1
      have hcb0 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R₀ :=
        Metric.closedBall_subset_ball hR₀_gt
      have hpt : ∀ θ : ℝ, fm (Complex.exp ((θ : ℂ) * Complex.I)) ≤
          (Fm (Complex.exp ((θ : ℂ) * Complex.I))).re := by
        intro θ
        simp only [fm, if_neg (Complex.exp_ne_zero _), norm_exp_iθ, Real.log_one, mul_zero,
          add_zero]
        have h1 := hFm_ge 1 θ zero_le_one le_rfl
        simp only [Complex.ofReal_one, one_mul, mul_one] at h1
        have hρabs : |ρm| < 1 := by rw [abs_of_nonneg hρm_pos.le]; exact hρm_lt
        have hup : 0 ≤ (Fm (Complex.exp ((θ : ℂ) * Complex.I))).re := by
          have hnn_i : 0 ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
              poissonDiskKernel ρm (θ - φ) * g φ :=
            mul_nonneg (inv_nonneg.2 h2pi.le) (intervalIntegral.integral_nonneg h2pi.le
              fun φ _ => mul_nonneg (poissonDiskKernel_pos hρabs _).le (hnn φ))
          linarith [hε.1, h1, hnn_i]
        exact (smoothPos_le_max hδm_pos _).trans (max_eq_right hup).le
      have hle : (∫ θ in (0 : ℝ)..2 * Real.pi, fm (Complex.exp ((θ : ℂ) * Complex.I))) ≤
          ∫ θ in (0 : ℝ)..2 * Real.pi, (Fm (Complex.exp ((θ : ℂ) * Complex.I))).re :=
        intervalIntegral.integral_mono_on h2pi.le
          (((hsm.continuousOn.mono hcb1).comp_continuous
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
            (fun θ => by simp)).intervalIntegrable 0 (2 * Real.pi))
          ((((Complex.continuous_re.comp_continuousOn hFmc.continuousOn).mono
            hcb0).comp_continuous
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
            (fun θ => by simp)).intervalIntegrable 0 (2 * Real.pi))
          (fun θ _ => hpt θ)
      have hmv := circleAverage_re_of_differentiableOn hFmd zero_lt_one hcb0
      rw [Real.circleAverage_def, smul_eq_mul] at hmv
      have heq_i : (∫ θ in (0 : ℝ)..2 * Real.pi,
            (Fm (Complex.exp ((θ : ℂ) * Complex.I))).re) = 2 * Real.pi * (Fm 0).re := by
        have h1 : (∫ θ in (0 : ℝ)..2 * Real.pi,
              (Fm (Complex.exp ((θ : ℂ) * Complex.I))).re) =
            ∫ θ in (0 : ℝ)..2 * Real.pi, (Fm (circleMap 0 1 θ)).re := by simp [circleMap]
        rw [h1]
        exact (inv_mul_eq_iff_eq_mul₀ h2pi.ne').1 hmv
      have hFm0 : 2 * Real.pi * (Fm 0).re = ∑ j : Fin K, cK j * hstep := by
        simp only [Fm, mul_zero, Complex.re_sum, Complex.re_ofReal_mul,
          re_holomorphicArc_eq_integral _ _ (by simp : ‖(0 : ℂ)‖ < 1), herglotz, add_zero,
          sub_zero]
        have hone : ∀ φ : ℝ,
            (Complex.exp ((φ : ℂ) * Complex.I) / Complex.exp ((φ : ℂ) * Complex.I)).re = 1 :=
          fun φ => by rw [div_self (Complex.exp_ne_zero _), Complex.one_re]
        simp only [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one,
          show ∀ j : Fin K, bK j - aK j = hstep by intro j; dsimp [aK, bK]; ring]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [h2pi.ne']
      linarith
    have hlam' : 0 < lam - ε := by linarith [hε.2]
    have hmem_le : (lam - ε) * (MeasureTheory.volume Em).toReal /
        (∫ θ in (0 : ℝ)..2 * Real.pi, fm (Complex.exp ((θ : ℂ) * Complex.I))) ≤ Csm :=
      hsm_le _ ⟨Metric.ball (0 : ℂ) Rm, fm, lam - ε, Metric.closedBall_subset_ball hR1,
        hsm, hsub, hnn_f, hfm_int_pos, hlam', rfl⟩
    have hfin : MeasureTheory.volume Em ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono fun _ h => h.1)
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
    have htr : (MeasureTheory.volume (B m)).toReal ≤ (MeasureTheory.volume Em).toReal :=
      ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hB_sub_E)
    have h1 : (lam - ε) * (MeasureTheory.volume (B m)).toReal / (Ig + 2 * Real.pi * ε) ≤
        (lam - ε) * (MeasureTheory.volume Em).toReal /
          (∫ θ in (0 : ℝ)..2 * Real.pi, fm (Complex.exp ((θ : ℂ) * Complex.I))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left htr hlam'.le)
        hfm_int_pos hfm_int_le
    exact h1.trans hmem_le
  have hvol_tend : Filter.Tendsto (fun m => MeasureTheory.volume (B m)) Filter.atTop
      (nhds (MeasureTheory.volume (⋃ m : ℕ, B m))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hB_mono
  have hvol_le : MeasureTheory.volume Eg ≤ MeasureTheory.volume (⋃ m : ℕ, B m) :=
    MeasureTheory.measure_mono hEg_sub
  have hfin_U : MeasureTheory.volume (⋃ m : ℕ, B m) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono
      (Set.iUnion_subset fun m _ h => h.1))
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
  have htr_lim : Filter.Tendsto (fun m => (MeasureTheory.volume (B m)).toReal) Filter.atTop
      (nhds (MeasureTheory.volume (⋃ m : ℕ, B m)).toReal) :=
    (ENNReal.tendsto_toReal hfin_U).comp hvol_tend
  have hU_le : (lam - ε) * (MeasureTheory.volume (⋃ m : ℕ, B m)).toReal /
      (Ig + 2 * Real.pi * ε) ≤ Csm :=
    le_of_tendsto ((htr_lim.const_mul (lam - ε)).div_const (Ig + 2 * Real.pi * ε))
      (Filter.Eventually.of_forall hBm_le)
  have htr_Eg : (MeasureTheory.volume Eg).toReal ≤
      (MeasureTheory.volume (⋃ m : ℕ, B m)).toReal :=
    ENNReal.toReal_mono hfin_U hvol_le
  have hlam' : 0 < lam - ε := by linarith [hε.2]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr_Eg hlam'.le)
    (by dsimp only [Ig]; linarith [hint_pos, mul_pos h2pi hε.1])).trans hU_le

/-- **Theorem 5 (Exact duality and two-sided bounds for the first radial upcrossing constant).**
The sharp weak-type `(1, 1)` constant for the first radial `[0, lam]`-upcrossing set is identical
across `C^∞`-smooth nonnegative subharmonic functions and general upper-semicontinuous nonnegative
subharmonic functions on open neighborhoods of `closedBall 0 1`, coincides with the weak-type
`(1, 1)` operator norm of the circular Poisson radial maximal operator `poissonRadialMax`, and
satisfies `1 < 2π / (2π - 1 / 50) ≤ smoothFirstUpcrossingConst = firstUpcrossingConst =
poissonWeakConst ≤ 2`. -/
theorem first_upcrossing_const_duality :
    smoothFirstUpcrossingConst = firstUpcrossingConst ∧
      firstUpcrossingConst = poissonWeakConst ∧
      2 * Real.pi / (2 * Real.pi - 1 / 50) ≤ firstUpcrossingConst ∧
      firstUpcrossingConst ≤ 2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := pi_gt_3141592
  set S_sm : Set ℝ := {c : ℝ | ∃ (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ),
    Metric.closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
    SubharmonicOn f U ∧ (∀ z ∈ U, 0 ≤ f z) ∧
    0 < (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∧ 0 < lam ∧
    c = lam * (MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ}).toReal /
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))}
  set S_all : Set ℝ := {c : ℝ | ∃ (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ),
    Metric.closedBall (0 : ℂ) 1 ⊆ U ∧ SubharmonicOn f U ∧ (∀ z ∈ U, 0 ≤ f z) ∧
    0 < (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∧ 0 < lam ∧
    c = lam * (MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ}).toReal /
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))}
  set S_P : Set ℝ := {c : ℝ | ∃ (g : ℝ → ℝ) (lam : ℝ),
    Continuous g ∧ Function.Periodic g (2 * Real.pi) ∧ (∀ θ, 0 ≤ g θ) ∧
    0 < (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) ∧ 0 < lam ∧
    c = lam * (MeasureTheory.volume
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ}).toReal /
      (∫ θ in (0 : ℝ)..2 * Real.pi, g θ)}
  -- Upper bound 2 on S_P.
  have hP_ub2 : ∀ c ∈ S_P, c ≤ 2 := by
    rintro _ ⟨g, lam, hg, hper, hnn, hint_pos, hlam, rfl⟩
    have hvol := poissonRadialMax_weak_l1 hg hper hnn hlam
    have hfin : MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono fun _ h => h.1)
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
    have hnn_rhs : 0 ≤ 2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by positivity
    have htr : (MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ}).toReal ≤
        2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hvol
      rwa [ENNReal.toReal_ofReal hnn_rhs] at this
    rw [div_le_iff₀ hint_pos]
    have := mul_le_mul_of_nonneg_left htr hlam.le
    have hsimp : lam * (2 * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
        2 * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by field_simp [hlam.ne']
    linarith
  have hP_bdd : BddAbove S_P := ⟨2, hP_ub2⟩
  have hP_ne : S_P.Nonempty := by
    refine ⟨_, 1, 1, continuous_const, fun _ => rfl, fun _ => zero_le_one,
      by simp [h2pi], zero_lt_one, rfl⟩
  -- Upper bound 2 on S_all and S_sm.
  have hall_le_P : ∀ c ∈ S_all, c ≤ sSup S_P := by
    rintro _ ⟨U, f, lam, hU, hsub, hnn, hint_pos, hlam, rfl⟩
    obtain ⟨g, hg_cont, hg_per, _, hg_nn, hmaj, hint_lim⟩ :=
      subharmonic_baire_poisson_approx hU hsub hnn
    set Ef : Set ℝ :=
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f lam θ}
    have hle_ev : ∀ᶠ n in Filter.atTop,
        lam * (MeasureTheory.volume Ef).toReal /
          (∫ θ in (0 : ℝ)..2 * Real.pi, g n θ) ≤ sSup S_P := by
      filter_upwards [hint_lim.eventually (lt_mem_nhds hint_pos)] with n hn_pos
      set Eg : Set ℝ :=
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax (g n) θ}
      have hsub_E : Ef ⊆ Eg := fun θ ⟨hθ, h1⟩ => by
        obtain ⟨N, hN, hhas⟩ := one_le_radialUpcrossings_iff.1 h1
        rcases hasRadialUpcrossings_one_of_ge hN hhas with ⟨_, y, hxy, _, hval⟩
        have hy0 : 0 ≤ y 0 := le_trans (hxy 0).1 (hxy 0).2.1.le
        exact ⟨hθ, ((hval 0).2.trans (hmaj n (y 0) θ hy0 (hxy 0).2.2)).trans
          (le_csSup (poissonRadialMax_bddAbove (hg_cont n) (hg_per n) (hg_nn n) θ)
            ⟨y 0, ⟨hy0, (hxy 0).2.2⟩, rfl⟩)⟩
      have hfin : MeasureTheory.volume Eg ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono fun _ h => h.1)
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
      have htr : (MeasureTheory.volume Ef).toReal ≤ (MeasureTheory.volume Eg).toReal :=
        ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub_E)
      have hmem : lam * (MeasureTheory.volume Eg).toReal /
          (∫ θ in (0 : ℝ)..2 * Real.pi, g n θ) ∈ S_P :=
        ⟨g n, lam, hg_cont n, hg_per n, hg_nn n, hn_pos, hlam, rfl⟩
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr hlam.le) hn_pos.le).trans
        (le_csSup hP_bdd hmem)
    have hlim : Filter.Tendsto
        (fun n => lam * (MeasureTheory.volume Ef).toReal /
          (∫ θ in (0 : ℝ)..2 * Real.pi, g n θ)) Filter.atTop
        (nhds (lam * (MeasureTheory.volume Ef).toReal /
          (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))))) :=
      tendsto_const_nhds.div hint_lim hint_pos.ne'
    exact le_of_tendsto hlim hle_ev
  have hP_le_2 : sSup S_P ≤ 2 := csSup_le hP_ne hP_ub2
  have hall_bdd : BddAbove S_all := ⟨sSup S_P, hall_le_P⟩
  have hsm_sub_all : S_sm ⊆ S_all := by
    rintro _ ⟨U, f, lam, hU, _, hsub, hnn, hint, hlam, rfl⟩
    exact ⟨U, f, lam, hU, hsub, hnn, hint, hlam, rfl⟩
  have hsm_bdd : BddAbove S_sm := hall_bdd.mono hsm_sub_all
  -- Lower bound 2π / (2π - 1 / 50) ≤ sSup S_sm from Theorem 1 as τ → 0⁺.
  have hlb_tau : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 1000),
      (1 - τ) * (2 * Real.pi) / (2 * Real.pi - 1 / 50) ≤ sSup S_sm := by
    intro τ hτ
    obtain ⟨R, f, hR1, hsm, hsub, hnn, _, _, hU1, hint_pos, hbd⟩ :=
      smooth_counterexample_all_lambda 1 τ zero_lt_one hτ.1 hτ.2.le
    have hmem : (1 : ℝ) * (MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (1 : ENNReal) ≤ radialUpcrossings f 1 θ}).toReal /
        (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) ∈ S_sm :=
      ⟨Metric.ball (0 : ℂ) R, f, 1, Metric.closedBall_subset_ball hR1, hsm, hsub, hnn,
        hint_pos, zero_lt_one, rfl⟩
    refine le_trans ?_ (le_csSup hsm_bdd hmem)
    have hvol : (MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
          (1 : ENNReal) ≤ radialUpcrossings f 1 θ}).toReal = 2 * Real.pi := by
      simp only [hU1, le_refl, Set.sep_true, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal h2pi.le]
    rw [hvol, one_mul]
    simp only [inv_one, one_mul] at hbd
    have hden_pos : 0 < 2 * Real.pi - 1 / 50 := by linarith
    have h1τ : 0 < 1 - τ := by linarith [hτ.2]
    rw [div_le_div_iff₀ hden_pos hint_pos]
    have := (le_div_iff₀ h1τ).1 hbd
    have hbd' := mul_le_mul_of_nonneg_left hbd h1τ.le
    rw [mul_div_cancel₀ _ h1τ.ne'] at hbd'
    nlinarith
  have hsm_ne : S_sm.Nonempty := by
    obtain ⟨R, f, hR1, hsm, hsub, hnn, _, _, _, hint_pos, _⟩ :=
      smooth_counterexample_all_lambda 1 (1 / 1000) zero_lt_one (by norm_num) le_rfl
    exact ⟨_, Metric.ball (0 : ℂ) R, f, 1, Metric.closedBall_subset_ball hR1, hsm, hsub, hnn,
      hint_pos, zero_lt_one, rfl⟩
  have hall_ne : S_all.Nonempty := hsm_ne.mono hsm_sub_all
  have hsm_lb : 2 * Real.pi / (2 * Real.pi - 1 / 50) ≤ sSup S_sm := by
    have hlim : Filter.Tendsto
        (fun τ : ℝ => (1 - τ) * (2 * Real.pi) / (2 * Real.pi - 1 / 50))
        (nhdsWithin 0 (Set.Ioo 0 (1 / 1000)))
        (nhds (2 * Real.pi / (2 * Real.pi - 1 / 50))) := by
      have hc : ContinuousAt
          (fun τ : ℝ => (1 - τ) * (2 * Real.pi) / (2 * Real.pi - 1 / 50)) 0 :=
        (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div_const _)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hnt : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 / 1000))).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
    exact le_of_tendsto hlim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ => hlb_tau τ hτ)
  -- Reverse inequality sSup S_P ≤ sSup S_sm by smooth logarithmic-truncated Poisson approximation.
  have hP_le_sm : sSup S_P ≤ sSup S_sm := by
    refine csSup_le hP_ne ?_
    rintro _ ⟨g, lam, hg, hper, hnn, hint_pos, hlam, rfl⟩
    set Eg : Set ℝ :=
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | lam ≤ poissonRadialMax g θ}
    set Ig : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, g θ
    -- For every ε ∈ (0, lam / 2), approximate Eg from inside by monotone radial shells B_m.
    suffices hfor_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (lam / 2),
        (lam - ε) * (MeasureTheory.volume Eg).toReal / (Ig + 2 * Real.pi * ε) ≤ sSup S_sm by
      have hlim : Filter.Tendsto
          (fun ε : ℝ => (lam - ε) * (MeasureTheory.volume Eg).toReal / (Ig + 2 * Real.pi * ε))
          (nhdsWithin 0 (Set.Ioo 0 (lam / 2)))
          (nhds (lam * (MeasureTheory.volume Eg).toReal / Ig)) := by
        have hc : ContinuousAt
            (fun ε : ℝ => (lam - ε) * (MeasureTheory.volume Eg).toReal / (Ig + 2 * Real.pi * ε))
            0 :=
          ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
            (by simp [hint_pos.ne'])
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hnt : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (lam / 2))).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by linarith : (0 : ℝ) ≠ lam / 2)]
        exact ⟨le_rfl, by linarith⟩
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hfor_eps)
    exact fun ε hε => poisson_eps_ratio_le_smooth hg hper hnn hlam hint_pos hε
      (fun _ hc => le_csSup hsm_bdd hc)
  have h1 : sSup S_sm ≤ sSup S_all := csSup_le_csSup hall_bdd hsm_ne hsm_sub_all
  have h2 : sSup S_all ≤ sSup S_P := csSup_le hall_ne hall_le_P
  have heq1 : sSup S_sm = sSup S_all := le_antisymm h1 (h2.trans hP_le_sm)
  have heq2 : sSup S_all = sSup S_P := le_antisymm h2 (hP_le_sm.trans h1)
  change sSup S_sm = sSup S_all ∧ sSup S_all = sSup S_P ∧
    2 * Real.pi / (2 * Real.pi - 1 / 50) ≤ sSup S_all ∧ sSup S_all ≤ 2
  exact ⟨heq1, heq2, heq1 ▸ hsm_lb, heq2 ▸ hP_le_2⟩

/-! ## Section 8: Three Sharp Constant-`1` Positive Replacements and Optimality -/

private lemma lintegral_upcrossings_le_of_pointwise {U : Set ℂ} {f : ℂ → ℝ} {lam : ℝ}
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z) (hlam : 0 < lam)
    (h1 : ∀ θ : ℝ, radialUpcrossings f lam θ ≤ 1)
    (himp : ∀ θ : ℝ, HasRadialUpcrossings f lam θ 1 →
      lam ≤ f (Complex.exp ((θ : ℂ) * Complex.I))) :
    (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ) ≤
      ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I))) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨_, _, hci⟩ := usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn zero_le_one hU
  have hpt : ∀ θ : ℝ, radialUpcrossings f lam θ ≤
      ENNReal.ofReal (lam⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro θ
    refine iSup₂_le fun N hN => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · have hN1 : N = 1 := by
        have hle : (N : ENNReal) ≤ 1 := (le_iSup₂_of_le N hN le_rfl).trans (h1 θ)
        have hle' : N ≤ 1 := by exact_mod_cast hle
        omega
      subst hN1
      have hge := himp θ hN
      have h1le : (1 : ℝ) ≤ lam⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I)) :=
        (le_inv_mul_iff₀ hlam).2 (by linarith)
      simpa using ENNReal.ofReal_le_ofReal h1le
  have hint_on : MeasureTheory.IntegrableOn
      (fun θ : ℝ => lam⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Ico 0 (2 * Real.pi)) MeasureTheory.volume := by
    have h1' : MeasureTheory.IntegrableOn
        (fun θ : ℝ => lam⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Ioc 0 (2 * Real.pi)) MeasureTheory.volume := by
      have hci' : IntervalIntegrable (fun θ : ℝ => f (Complex.exp ((θ : ℂ) * Complex.I)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        hci.congr fun θ _ => by simp [circleMap]
      exact (hci'.const_mul lam⁻¹).1
    exact h1'.congr_set_ae MeasureTheory.Ico_ae_eq_Ioc
  calc (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ)
      ≤ ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (lam⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I))) :=
        MeasureTheory.lintegral_mono hpt
    _ = ENNReal.ofReal (∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          lam⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I))) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
          (Filter.Eventually.of_forall fun θ =>
            mul_nonneg (inv_nonneg.2 hlam.le) (hnn _ (hU (by simp))))).symm
    _ = ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          f (Complex.exp ((θ : ℂ) * Complex.I))) := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi.le,
          intervalIntegral.integral_const_mul]

/-- **Theorem 6 (Sharp constant-`1` radial upcrossing bound for radial subharmonic functions).**
Every nonnegative subharmonic function `f` on an open neighborhood `U ⊇ closedBall 0 1` that is
radially symmetric on `closedBall 0 1` is radially nondecreasing on `[0, 1]`, admits at most one
radial `[0, lam]`-upcrossing in every direction, and satisfies the exact constant-`1` radial
upcrossing inequality for every `lam > 0`. -/
theorem radial_subharmonic_upcrossing_le (U : Set ℂ) (f : ℂ → ℝ)
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z)
    (hrad : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ‖z‖ = ‖w‖ → f z = f w) :
    (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 → f (r₁ : ℂ) ≤ f (r₂ : ℂ)) ∧
      (∀ lam : ℝ, 0 < lam → ∀ θ : ℝ, radialUpcrossings f lam θ ≤ 1) ∧
      (∀ lam : ℝ, 0 < lam →
        (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ) ≤
          ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            f (Complex.exp ((θ : ℂ) * Complex.I)))) := by
  have hmono : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 → f (r₁ : ℂ) ≤ f (r₂ : ℂ) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
    · exact le_rfl
    · have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
      have hcb_r₂ : Metric.closedBall (0 : ℂ) r₂ ⊆ Metric.closedBall (0 : ℂ) 1 :=
        Metric.closedBall_subset_closedBall hr₂
      refine subharmonic_max_principle hsub.1 hsub.2.1 (fun z hz ρ hρ hcbρ =>
        ⟨(usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn hρ.le hcbρ).2.2,
          hsub.2.2 z hz ρ hρ hcbρ⟩) hr₂_pos (hcb_r₂.trans hU)
        (fun w hw => (hrad w (hcb_r₂ (Metric.sphere_subset_closedBall hw)) (r₂ : ℂ)
          (by simp [abs_of_pos hr₂_pos, hr₂])
          (by simp [show ‖w‖ = r₂ by simpa using hw, abs_of_pos hr₂_pos])).le)
        (r₁ : ℂ) (by simp [abs_of_nonneg hr₁, hr₁₂])
  have hfray : ∀ r θ : ℝ, 0 ≤ r → r ≤ 1 →
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = f (r : ℂ) := fun r θ hr0 hr1 =>
    hrad _ (by rw [Metric.mem_closedBall, dist_zero_right, norm_ray_of_nonneg hr0]; exact hr1) _
      (by simp [abs_of_nonneg hr0, hr1])
      (by simp [abs_of_nonneg hr0])
  have hU_le1 : ∀ lam : ℝ, 0 < lam → ∀ θ : ℝ, radialUpcrossings f lam θ ≤ 1 := by
    intro lam hlam θ
    refine iSup₂_le fun N hN => ?_
    by_contra hgt
    have hle : ¬ (N ≤ 1) := fun h => hgt (by exact_mod_cast h)
    rcases hN with ⟨x, y, hxy, hord, hval⟩
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have hy0_le : y i0 < x i1 := hord i0 i1 (by change (0 : ℕ) < 1; omega)
    have h1 := (hval i0).2
    have h2 := (hval i1).1
    rw [hfray (y i0) θ (le_trans (hxy i0).1 (hxy i0).2.1.le) (hxy i0).2.2.le] at h1
    rw [hfray (x i1) θ (hxy i1).1 (lt_trans (hxy i1).2.1 (hxy i1).2.2).le] at h2
    have hm := hmono (y i0) (x i1) (le_trans (hxy i0).1 (hxy i0).2.1.le) hy0_le.le
      (lt_trans (hxy i1).2.1 (hxy i1).2.2).le
    linarith
  refine ⟨hmono, hU_le1, fun lam hlam =>
    lintegral_upcrossings_le_of_pointwise hU hsub hnn hlam (hU_le1 lam hlam) fun θ h1 => ?_⟩
  rcases h1 with ⟨x, y, hxy, _, hval⟩
  have hy := (hval 0).2
  rw [hfray (y 0) θ (le_trans (hxy 0).1 (hxy 0).2.1.le) (hxy 0).2.2.le] at hy
  have hfe := hfray 1 θ zero_le_one le_rfl
  simp only [Complex.ofReal_one, one_mul] at hfe
  rw [hfe]
  exact hy.trans (hmono (y 0) 1 (le_trans (hxy 0).1 (hxy 0).2.1.le) (hxy 0).2.2.le le_rfl)

/-- **Theorem 7 (Sharp constant-`1` radial upcrossing inequality for convex functions).**
Every nonnegative continuous convex function `f : ℂ → ℝ` on an open convex set `U ⊇ closedBall 0 1`
is subharmonic on `U`, admits at most one radial `[0, lam]`-upcrossing in every direction, and
satisfies the exact constant-`1` radial upcrossing inequality for every `lam > 0`. -/
theorem convex_subharmonic_upcrossing_le (U : Set ℂ) (f : ℂ → ℝ)
    (hopen : IsOpen U) (hconvU : Convex ℝ U) (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U)
    (hcont : ContinuousOn f U) (hconv : ConvexOn ℝ U f) (hnn : ∀ z ∈ U, 0 ≤ f z) :
    SubharmonicOn f U ∧
      (∀ lam : ℝ, 0 < lam → ∀ θ : ℝ, radialUpcrossings f lam θ ≤ 1) ∧
      (∀ lam : ℝ, 0 < lam →
        (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ) ≤
          ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            f (Complex.exp ((θ : ℂ) * Complex.I)))) := by
  have _ := hconvU
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- Subharmonicity by symmetric midpoint Jensen: f z ≤ (f(z + r e^{iθ}) + f(z - r e^{iθ})) / 2.
  have hsub : SubharmonicOn f U := by
    refine ⟨hopen, hcont.upperSemicontinuousOn, fun z hz r hr hcb => ?_⟩
    have _ := hz
    have hmid : ∀ θ : ℝ, f z ≤
        (1 / 2 : ℝ) * f (circleMap z r θ) + (1 / 2 : ℝ) * f (circleMap z r (θ + Real.pi)) := by
      intro θ
      have hm1 : circleMap z r θ ∈ U :=
        hcb (Metric.sphere_subset_closedBall (by simp [abs_of_pos hr]))
      have hm2 : circleMap z r (θ + Real.pi) ∈ U :=
        hcb (Metric.sphere_subset_closedBall (by simp [abs_of_pos hr]))
      have havg :
          (1 / 2 : ℝ) • circleMap z r θ + (1 / 2 : ℝ) • circleMap z r (θ + Real.pi) = z := by
        simp only [circleMap, Complex.real_smul, Complex.ofReal_add, add_mul, Complex.exp_add,
          Complex.exp_pi_mul_I]
        push_cast
        ring
      have h := hconv.2 hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      rwa [havg, smul_eq_mul, smul_eq_mul] at h
    have hc_θ : Continuous (fun θ : ℝ => f (circleMap z r θ)) :=
      (hcont.mono hcb).comp_continuous
        (continuous_circleMap z r)
        (fun θ => Metric.sphere_subset_closedBall (by simp [abs_of_pos hr]))
    have hci_a : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * f (circleMap z r θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul hc_θ).intervalIntegrable _ _
    have hci_b : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * f (circleMap z r (θ + Real.pi)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hc_θ.comp (by fun_prop))).intervalIntegrable _ _
    have hle : (∫ _ in (0 : ℝ)..2 * Real.pi, f z) ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((1 / 2 : ℝ) * f (circleMap z r θ) + (1 / 2 : ℝ) * f (circleMap z r (θ + Real.pi))) :=
      intervalIntegral.integral_mono_on h2pi.le
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hci_a.add hci_b) (fun θ _ => hmid θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hci_a hci_b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    have hper : Function.Periodic (fun θ : ℝ => f (circleMap z r θ)) (2 * Real.pi) :=
      fun θ => congrArg f (periodic_circleMap z r θ)
    have hshift : (∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap z r (θ + Real.pi))) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap z r θ) := by
      have hc := intervalIntegral.integral_comp_add_right (fun θ => f (circleMap z r θ)) Real.pi
        (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at hc
      have hp := hper.intervalIntegral_add_eq Real.pi 0
      rw [zero_add] at hp
      exact hc.trans hp
    rw [hshift] at hle
    rw [Real.circleAverage_def, smul_eq_mul, le_inv_mul_iff₀ h2pi]
    linarith
  -- Along each ray θ, convexity with f(x e^{iθ}) = 0 and f(y e^{iθ}) ≥ lam gives f(s e^{iθ}) ≥ lam.
  have hray_mono : ∀ lam θ x y s : ℝ, 0 ≤ x → x < y → y ≤ s → s ≤ 1 →
      f ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 →
      lam ≤ f ((y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) →
      lam ≤ f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro lam θ x y s hx hxy hys hs1 hfx hfy
    set t : ℝ := (y - x) / (s - x)
    have hsx : 0 < s - x := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hsx
    have ht1 : t ≤ 1 := (div_le_one hsx).2 (by linarith)
    have hcomb : (1 - t) • ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
        t • ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [Complex.real_smul]
      have hy_eq : (1 - t) * x + t * s = y := by dsimp [t]; field_simp [hsx.ne']; ring
      calc ((1 - t : ℝ) : ℂ) * ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (t : ℂ) * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          = (((1 - t) * x + t * s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
            push_cast; ring
        _ = (y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rw [hy_eq]
    have hmx : (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
      hU (by rw [Metric.mem_closedBall, dist_zero_right, norm_ray_of_nonneg hx]; linarith)
    have hms : (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
      hU (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_ray_of_nonneg (by linarith)]
        exact hs1)
    have hcv' := hconv.2 hmx hms (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul, hfx, mul_zero, zero_add] at hcv'
    have hfs_nn : 0 ≤ f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := hnn _ hms
    calc lam ≤ f ((y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := hfy
      _ ≤ t * f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := hcv'
      _ ≤ 1 * f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          mul_le_mul_of_nonneg_right ht1 hfs_nn
      _ = f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := one_mul _
  have hU_le1 : ∀ lam : ℝ, 0 < lam → ∀ θ : ℝ, radialUpcrossings f lam θ ≤ 1 := by
    intro lam hlam θ
    refine iSup₂_le fun N hN => ?_
    by_contra hgt
    have hle : ¬ (N ≤ 1) := fun h => hgt (by exact_mod_cast h)
    rcases hN with ⟨x, y, hxy, hord, hval⟩
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have hge := hray_mono lam θ (x i0) (y i0) (x i1) (hxy i0).1 (hxy i0).2.1
      (hord i0 i1 (by change (0 : ℕ) < 1; omega)).le
      (lt_trans (hxy i1).2.1 (hxy i1).2.2).le (hval i0).1 (hval i0).2
    linarith [(hval i1).1]
  refine ⟨hsub, hU_le1, fun lam hlam =>
    lintegral_upcrossings_le_of_pointwise hU hsub hnn hlam (hU_le1 lam hlam) fun θ h1 => ?_⟩
  rcases h1 with ⟨x, y, hxy, _, hval⟩
  have := hray_mono lam θ (x 0) (y 0) 1 (hxy 0).1 (hxy 0).2.1 (hxy 0).2.2.le le_rfl
    (hval 0).1 (hval 0).2
  simpa using this

/-- **Theorem 8 (Optimality of constant `1` in the radial and convex subharmonic classes).**
For every `c < 1` and every `lam > 0`, no bound with constant `c` holds even for the elementary
radial convex nonnegative subharmonic functions `z ↦ a * ‖z‖` on `ℂ`. -/
theorem constant_one_sharp (c lam : ℝ) (hc : c < 1) (hlam : 0 < lam) :
    ∃ f : ℂ → ℝ,
      Continuous f ∧
      ConvexOn ℝ Set.univ f ∧
      SubharmonicOn f Set.univ ∧
      (∀ z : ℂ, 0 ≤ f z) ∧
      (∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w) ∧
      ENNReal.ofReal (c * lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I))) <
        ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ := by
  set c' : ℝ := max c (1 / 2)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc'_lt : c' < 1 := max_lt hc (by norm_num)
  set α : ℝ := (2 / (1 + c')) * lam
  have hα_gt : lam < α := by
    dsimp only [α]
    have : 1 < 2 / (1 + c') := (one_lt_div (by linarith)).2 (by linarith)
    nlinarith
  have hα_pos : 0 < α := lt_trans hlam hα_gt
  let f : ℂ → ℝ := fun z => α * ‖z‖
  have hcont : Continuous f := continuous_const.mul continuous_norm
  have hconv : ConvexOn ℝ Set.univ f :=
    (convexOn_univ_norm (E := ℂ)).smul hα_pos.le
  obtain ⟨hsub, hle1, _⟩ := convex_subharmonic_upcrossing_le Set.univ f isOpen_univ convex_univ
    (Set.subset_univ _) hcont.continuousOn hconv (fun z _ => mul_nonneg hα_pos.le (norm_nonneg z))
  have hU1 : ∀ θ : ℝ, radialUpcrossings f lam θ = 1 := fun θ => by
    apply le_antisymm (hle1 lam hlam θ)
    refine le_iSup₂_of_le (1 : ℕ) ?_ (by simp)
    refine ⟨fun _ => 0, fun _ => lam / α,
      fun _ => ⟨le_rfl, div_pos hlam hα_pos, (div_lt_one hα_pos).2 hα_gt⟩,
      fun i j hij => absurd hij (by omega), fun _ => ⟨by simp [f], ?_⟩⟩
    dsimp only [f]
    rw [norm_ray_of_nonneg (div_nonneg hlam.le hα_pos.le), mul_div_cancel₀ lam hα_pos.ne']
  refine ⟨f, hcont, hconv, hsub, fun z => by dsimp [f]; positivity,
    fun z w h => by simp [f, h], ?_⟩
  have hlhs : (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ) =
      ENNReal.ofReal (2 * Real.pi) := by simp [hU1, Real.volume_Ico]
  have hint : (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * Real.pi * α := by
    simp [f, mul_comm]
  rw [hlhs, hint]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  have hcc' : c ≤ c' := le_max_left _ _
  have h1 : c * lam⁻¹ * (2 * Real.pi * α) ≤ c' * lam⁻¹ * (2 * Real.pi * α) := by
    have : 0 ≤ lam⁻¹ * (2 * Real.pi * α) := by positivity
    nlinarith
  have h2 : c' * lam⁻¹ * (2 * Real.pi * α) < 2 * Real.pi := by
    have heq : c' * lam⁻¹ * (2 * Real.pi * α) = (2 * c' / (1 + c')) * (2 * Real.pi) := by
      dsimp only [α]
      field_simp [hlam.ne', show (1 + c') ≠ 0 by linarith]
    rw [heq]
    have hfrac : 2 * c' / (1 + c') < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith [Real.pi_pos]
  linarith

/-! ## Section 9: Sharp Constant-`1` Kakutani-Doob Isotropic Circle-Walk Inequality -/

/-- Predictable `{0, 1}` Doob betting state after observing `v 0, ..., v k`: equals `true` once `0`
has been visited since the last visit to `[lam, ∞)`. -/
private noncomputable def doobHold (lam : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) : ℕ → Bool
  | 0 => by classical exact if v 0 = 0 then true else false
  | k + 1 => by
      classical
      exact if hk : k + 1 < n + 1 then
        if doobHold lam v k then
          if lam ≤ v ⟨k + 1, hk⟩ then false else true
        else
          if v ⟨k + 1, hk⟩ = 0 then true else false
      else false

/-- Completed greedy Doob `[0, lam]`-upcrossings up to index `k`. -/
private noncomputable def doobCount (lam : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => by
      classical
      exact if hk : k + 1 < n + 1 then
        if doobHold lam v k then
          if lam ≤ v ⟨k + 1, hk⟩ then doobCount lam v k + 1 else doobCount lam v k
        else
          doobCount lam v k
      else doobCount lam v k

private lemma doob_telescoping_le {n : ℕ} (lam : ℝ) (_hlam : 0 < lam) (v : Fin (n + 1) → ℝ)
    (_hnn : ∀ j, 0 ≤ v j) :
    ∀ k : ℕ, (hk : k ≤ n) →
      lam * (doobCount lam v k : ℝ) +
        (if doobHold lam v k then v ⟨k, Nat.lt_succ_of_le hk⟩ else 0) ≤
      ∑ j : Fin n,
        if j.1 < k then
          (if doobHold lam v j.1 then (1 : ℝ) else 0) * (v j.succ - v j.castSucc)
        else 0 := by
  classical
  intro k hk
  induction k with
  | zero =>
    simp only [doobCount, Nat.cast_zero, mul_zero, zero_add, Nat.not_lt_zero, ↓reduceIte,
      Finset.sum_const_zero, doobHold]
    by_cases h0 : v 0 = 0 <;> simp [h0]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hkn
    have hsum_split : (∑ j : Fin n,
          if j.1 < k + 1 then
            (if doobHold lam v j.1 then (1 : ℝ) else 0) * (v j.succ - v j.castSucc)
          else 0) =
        (∑ j : Fin n,
          if j.1 < k then
            (if doobHold lam v j.1 then (1 : ℝ) else 0) * (v j.succ - v j.castSucc)
          else 0) +
        (if doobHold lam v k then (1 : ℝ) else 0) *
          (v ⟨k + 1, hk1⟩ - v ⟨k, Nat.lt_succ_of_lt hkn⟩) := by
      let jk : Fin n := ⟨k, hkn⟩
      have hterm : ∀ j : Fin n,
          (if j.1 < k + 1 then
            (if doobHold lam v j.1 then (1 : ℝ) else 0) * (v j.succ - v j.castSucc)
          else 0) =
          (if j.1 < k then
            (if doobHold lam v j.1 then (1 : ℝ) else 0) * (v j.succ - v j.castSucc)
          else 0) +
          (if j = jk then
            (if doobHold lam v k then (1 : ℝ) else 0) *
              (v ⟨k + 1, hk1⟩ - v ⟨k, Nat.lt_succ_of_lt hkn⟩)
          else 0) := by
        intro j
        by_cases hlt : j.1 < k
        · have hne : j ≠ jk := fun h => by rw [h] at hlt; exact Nat.lt_irrefl k hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : j = jk
          · subst heq; simp [jk]
          · have hne' : j.1 ≠ k := fun h => heq (Fin.ext h)
            have hnot : ¬ (j.1 < k + 1) := by omega
            simp [hlt, hnot, heq]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ jk, if_pos (Finset.mem_univ jk)]
    rw [hsum_split]
    have hprev := ih hkn.le
    simp only [doobCount, doobHold, dif_pos hk1]
    cases hhold : doobHold lam v k
    · rw [hhold] at hprev
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hprev ⊢
      by_cases hz : v ⟨k + 1, hk1⟩ = 0
      · simp only [hz, ↓reduceIte, add_zero]; exact hprev
      · simp only [if_neg hz, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hprev
    · rw [hhold] at hprev
      simp only [↓reduceIte, one_mul] at hprev ⊢
      by_cases hge : lam ≤ v ⟨k + 1, hk1⟩
      · simp only [if_pos hge, Nat.cast_add, Nat.cast_one, Bool.false_eq_true, ↓reduceIte,
          add_zero]
        have hvk : v ⟨k, Nat.lt_succ_of_le hkn.le⟩ = v (⟨k, hkn⟩ : Fin n).castSucc := rfl
        have hvk1 : v ⟨k + 1, hk1⟩ = v (⟨k, hkn⟩ : Fin n).succ := rfl
        linarith
      · simp only [if_neg hge, ↓reduceIte]
        have hvk : v ⟨k, Nat.lt_succ_of_le hkn.le⟩ = v (⟨k, hkn⟩ : Fin n).castSucc := rfl
        have hvk1 : v ⟨k + 1, hk1⟩ = v (⟨k, hkn⟩ : Fin n).succ := rfl
        linarith

private lemma seqUpcrossings_le_doobCount_of_pos {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (v : Fin (n + 1) → ℝ) : seqUpcrossings lam v ≤ doobCount lam v n := by
  classical
  have hmono_cnt : ∀ a b : ℕ, a ≤ b → doobCount lam v a ≤ doobCount lam v b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      simp only [doobCount]
      split_ifs <;> omega
  have hzero_step : ∀ a : ℕ, (ha : a < n + 1) → v ⟨a, ha⟩ = 0 → doobHold lam v a = true := by
    intro a ha hva
    cases a with
    | zero => exact if_pos hva
    | succ m =>
      simp only [doobHold, dif_pos ha, hva, ↓reduceIte]
      cases doobHold lam v m
      · rfl
      · simp [not_le.2 hlam]
  have hstep_up : ∀ a b : ℕ, (ha : a < n + 1) → (hb : b < n + 1) → a < b →
      v ⟨a, ha⟩ = 0 → lam ≤ v ⟨b, hb⟩ → doobCount lam v a + 1 ≤ doobCount lam v b := by
    intro a b ha hb hab hva hvb
    have hprop : ∀ m : ℕ, (hm : m < n + 1) → a ≤ m →
        doobCount lam v a + 1 ≤ doobCount lam v m ∨ doobHold lam v m = true := by
      intro m hm ham
      induction ham with
      | refl => exact Or.inr (hzero_step a ha hva)
      | @step j haj ih =>
        rcases ih (Nat.lt_of_succ_lt hm) with hge | hhold
        · exact Or.inl (hge.trans (hmono_cnt j (j + 1) (Nat.le_succ j)))
        · by_cases hge : lam ≤ v ⟨j + 1, hm⟩
          · left
            have hc : doobCount lam v (j + 1) = doobCount lam v j + 1 := by
              simp [doobCount, hm, hhold, hge]
            rw [hc]; exact Nat.succ_le_succ (hmono_cnt a j haj)
          · right
            simp [doobHold, hm, hhold, hge]
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rcases hprop b' (Nat.lt_of_succ_lt hb) (by omega) with hge | hhold
    · exact hge.trans (hmono_cnt b' (b' + 1) (Nat.le_succ b'))
    · have hc : doobCount lam v (b' + 1) = doobCount lam v b' + 1 := by
        simp [doobCount, hb, hhold, hvb]
      rw [hc]; exact Nat.succ_le_succ (hmono_cnt a b' (by omega))
  refine csSup_le ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    fun N ⟨s, t, hst, hord, hval⟩ => ?_
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact Nat.zero_le _
  · have hind : ∀ m : ℕ, (hm : m < N) → m + 1 ≤ doobCount lam v (t ⟨m, hm⟩).1 := by
      intro m hm
      induction m with
      | zero =>
        have := hstep_up (s ⟨0, hm⟩).1 (t ⟨0, hm⟩).1 (s ⟨0, hm⟩).2 (t ⟨0, hm⟩).2
          (hst ⟨0, hm⟩) (hval ⟨0, hm⟩).1 (hval ⟨0, hm⟩).2
        omega
      | succ m ih =>
        have hm' : m < N := Nat.lt_of_succ_lt hm
        have hprev := ih hm'
        have hts : (t ⟨m, hm'⟩).1 < (s ⟨m + 1, hm⟩).1 :=
          hord ⟨m, hm'⟩ ⟨m + 1, hm⟩ (by change m < m + 1; omega)
        have hmon := hmono_cnt (t ⟨m, hm'⟩).1 (s ⟨m + 1, hm⟩).1 hts.le
        have hup := hstep_up (s ⟨m + 1, hm⟩).1 (t ⟨m + 1, hm⟩).1
          (s ⟨m + 1, hm⟩).2 (t ⟨m + 1, hm⟩).2 (hst ⟨m + 1, hm⟩)
          (hval ⟨m + 1, hm⟩).1 (hval ⟨m + 1, hm⟩).2
        omega
    have := hind (N - 1) (by omega)
    have := hmono_cnt (t ⟨N - 1, by omega⟩).1 n (by omega)
    omega

/-- Predictability: `doobHold lam (v ω) k` depends only on `v ω 0, ..., v ω k`. -/
private noncomputable def doobHoldInd (lam : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if doobHold lam v k then 1 else 0

private lemma doobHold_congr {n₁ n₂ : ℕ} (lam : ℝ) (v₁ : Fin (n₁ + 1) → ℝ)
    (v₂ : Fin (n₂ + 1) → ℝ) {k : ℕ} (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂)
    (heq : ∀ j : ℕ, (hj : j ≤ k) →
      v₁ ⟨j, Nat.lt_succ_of_le (hj.trans hk₁)⟩ = v₂ ⟨j, Nat.lt_succ_of_le (hj.trans hk₂)⟩) :
    doobHold lam v₁ k = doobHold lam v₂ k := by
  induction k with
  | zero =>
    have h0 := heq 0 le_rfl
    simp only [doobHold]
    change (if v₁ ⟨0, Nat.zero_lt_succ n₁⟩ = 0 then true else false) =
      (if v₂ ⟨0, Nat.zero_lt_succ n₂⟩ = 0 then true else false)
    rw [h0]
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hk₁) (Nat.le_of_succ_le hk₂)
      (fun j hj => heq j (Nat.le_succ_of_le hj))
    have hlast := heq (k + 1) le_rfl
    simp only [doobHold, dif_pos (Nat.succ_lt_succ_iff.2 hk₁),
      dif_pos (Nat.succ_lt_succ_iff.2 hk₂), hih, hlast]

private lemma doobHoldInd_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ)
    (v : Ω → Fin (n + 1) → ℝ) (hm : ∀ j, Measurable fun ω => v ω j) :
    ∀ k : ℕ, k ≤ n → Measurable fun ω => doobHoldInd lam (v ω) k := by
  intro k hk
  suffices hs : MeasurableSet {ω : Ω | doobHold lam (v ω) k = true} by
    have heq : (fun ω => doobHoldInd lam (v ω) k) =
        Set.indicator {ω : Ω | doobHold lam (v ω) k = true} (fun _ => (1 : ℝ)) := by
      ext ω; simp [doobHoldInd, Set.indicator]
    rw [heq]
    exact measurable_const.indicator hs
  induction k with
  | zero =>
    have heq : {ω : Ω | doobHold lam (v ω) 0 = true} = {ω : Ω | v ω 0 = 0} := by
      ext ω; simp [doobHold]
    rw [heq]
    exact (measurableSet_singleton (0 : ℝ)).preimage (hm 0)
  | succ k ih =>
    have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ_iff.2 hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hge : MeasurableSet {ω : Ω | lam ≤ v ω ⟨k + 1, hk1⟩} :=
      measurableSet_Ici.preimage (hm ⟨k + 1, hk1⟩)
    have hzr : MeasurableSet {ω : Ω | v ω ⟨k + 1, hk1⟩ = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (hm ⟨k + 1, hk1⟩)
    have heq : {ω : Ω | doobHold lam (v ω) (k + 1) = true} =
        ({ω : Ω | doobHold lam (v ω) k = true} ∩ {ω : Ω | lam ≤ v ω ⟨k + 1, hk1⟩}ᶜ) ∪
        ({ω : Ω | doobHold lam (v ω) k = true}ᶜ ∩ {ω : Ω | v ω ⟨k + 1, hk1⟩ = 0}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, doobHold, dif_pos hk1, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff]
      cases doobHold lam (v ω) k <;> by_cases h1 : lam ≤ v ω ⟨k + 1, hk1⟩ <;>
        by_cases h2 : v ω ⟨k + 1, hk1⟩ = 0 <;> simp [h1, h2]
    rw [heq]
    exact (hprev.inter hge.compl).union (hprev.compl.inter hzr)

private lemma isProbabilityMeasure_unitAngle :
    MeasureTheory.IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi)⁻¹) •
        MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
  refine ⟨?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 h2pi.le),
    inv_mul_cancel₀ h2pi.ne', ENNReal.ofReal_one]

private lemma isProbabilityMeasure_angleProduct (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (angleProductMeasure n) := by
  let _ := isProbabilityMeasure_unitAngle
  unfold angleProductMeasure
  infer_instance

private lemma integral_unitAngle_eq_circleAverage_step {f : ℂ → ℝ} (z : ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hci : CircleIntegrable f z r) :
    (∫ φ, f (z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      ∂((ENNReal.ofReal (2 * Real.pi)⁻¹) •
        MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) =
      if r = 0 then f z else Real.circleAverage f z r := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 h2pi.le),
    smul_eq_mul, ← intervalIntegral.integral_of_le h2pi.le]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, ↓reduceIte]
    field_simp [h2pi.ne']
  ·     simp only [if_neg hr0, Real.circleAverage_def, smul_eq_mul, circleMap]

private lemma kakutaniWalk_mem_closedBall :
    ∀ {n : ℕ} (stepRad : Fin n → ℂ → ℝ) (z₀ : ℂ) (ω : Fin n → ℝ),
      (∀ k z, z ∈ Metric.closedBall (0 : ℂ) 1 →
        0 ≤ stepRad k z ∧ stepRad k z ≤ 1 - ‖z‖) →
      z₀ ∈ Metric.closedBall (0 : ℂ) 1 →
      ∀ j : Fin (n + 1), kakutaniWalk stepRad z₀ ω j ∈ Metric.closedBall (0 : ℂ) 1
  | 0, _, z₀, _, _, hz₀, _ => hz₀
  | _ + 1, stepRad, z₀, ω, hrad, hz₀, j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [kakutaniWalk, Fin.lastCases_last]
        have hprev := kakutaniWalk_mem_closedBall (fun m => stepRad m.castSucc) z₀
          (fun m => ω m.castSucc) (fun m z hz => hrad m.castSucc z hz) hz₀ (Fin.last _)
        have hs := hrad (Fin.last _) _ hprev
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖_ + (stepRad (Fin.last _) _ : ℂ) * Complex.exp ((ω (Fin.last _) : ℂ) * Complex.I)‖
            ≤ ‖kakutaniWalk (fun m => stepRad m.castSucc) z₀
                (fun m => ω m.castSucc) (Fin.last _)‖ +
              ‖(stepRad (Fin.last _) _ : ℂ) * Complex.exp ((ω (Fin.last _) : ℂ) * Complex.I)‖ :=
              norm_add_le _ _
          _ = ‖kakutaniWalk (fun m => stepRad m.castSucc) z₀
                (fun m => ω m.castSucc) (Fin.last _)‖ +
              stepRad (Fin.last _) _ := by rw [norm_ray_of_nonneg hs.1]
          _ ≤ 1 := by linarith [hs.2]
      · simp only [kakutaniWalk, Fin.lastCases_castSucc]
        exact kakutaniWalk_mem_closedBall (fun m => stepRad m.castSucc) z₀
          (fun m => ω m.castSucc) (fun m z hz => hrad m.castSucc z hz) hz₀ i

private lemma kakutaniWalk_continuous :
    ∀ {n : ℕ} (stepRad : Fin n → ℂ → ℝ) (z₀ : ℂ),
      (∀ k, Continuous (stepRad k)) →
      ∀ j : Fin (n + 1), Continuous (fun ω : Fin n → ℝ => kakutaniWalk stepRad z₀ ω j)
  | 0, _, _, _, _ => continuous_const
  | _ + 1, stepRad, z₀, hcont, j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [kakutaniWalk, Fin.lastCases_last]
        have hprev : Continuous (fun ω : Fin (_ + 1) → ℝ =>
            kakutaniWalk (fun m => stepRad m.castSucc) z₀
              (fun m => ω m.castSucc) (Fin.last _)) :=
          (kakutaniWalk_continuous (fun m => stepRad m.castSucc) z₀
            (fun m => hcont m.castSucc) (Fin.last _)).comp
            (continuous_pi fun m => continuous_apply m.castSucc)
        exact hprev.add
          ((Complex.continuous_ofReal.comp ((hcont (Fin.last _)).comp hprev)).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_apply (Fin.last _))).mul
                continuous_const)))
      · simp only [kakutaniWalk, Fin.lastCases_castSucc]
        exact (kakutaniWalk_continuous (fun m => stepRad m.castSucc) z₀
          (fun m => hcont m.castSucc) i).comp
          (continuous_pi fun m => continuous_apply m.castSucc)

/-- Inductive submartingale expectation inequality for predictable `[0, 1]`-bounded increments
along a Kakutani circle-step walk. -/
private lemma kakutani_predictable_sum_le {U : Set ℂ} {f : ℂ → ℝ}
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z) (lam : ℝ) :
    ∀ {n : ℕ} (stepRad : Fin n → ℂ → ℝ) (z₀ : ℂ),
      (∀ k, Continuous (stepRad k)) →
      (∀ k z, z ∈ Metric.closedBall (0 : ℂ) 1 →
        0 ≤ stepRad k z ∧ stepRad k z ≤ 1 - ‖z‖) →
      z₀ ∈ Metric.closedBall (0 : ℂ) 1 →
      (∫ ω, (∑ j : Fin n,
          doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) j.1 *
            (f (kakutaniWalk stepRad z₀ ω j.succ) -
              f (kakutaniWalk stepRad z₀ ω j.castSucc)))
        ∂angleProductMeasure n) ≤
      (∫ ω, f (kakutaniWalk stepRad z₀ ω (Fin.last n)) ∂angleProductMeasure n) - f z₀ := by
  obtain ⟨⟨M, hM0, hM⟩, hf_meas, _⟩ :=
    usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn zero_le_one hU
  have _ := hM0
  have hfZ_meas : ∀ {m : ℕ} (sr : Fin m → ℂ → ℝ) (z₀ : ℂ),
      (∀ k, Continuous (sr k)) →
      (∀ k z, z ∈ Metric.closedBall (0 : ℂ) 1 → 0 ≤ sr k z ∧ sr k z ≤ 1 - ‖z‖) →
      z₀ ∈ Metric.closedBall (0 : ℂ) 1 →
      ∀ j : Fin (m + 1), Measurable (fun ω : Fin m → ℝ => f (kakutaniWalk sr z₀ ω j)) :=
    fun sr z₀ hc hr hz₀ j =>
      hf_meas.comp ((kakutaniWalk_continuous sr z₀ hc j).subtype_mk
        (fun ω => kakutaniWalk_mem_closedBall sr z₀ ω hr hz₀ j)).measurable
  have hbdd_int : ∀ {m : ℕ} (G : (Fin m → ℝ) → ℝ) (C : ℝ),
      Measurable G → (∀ ω, ‖G ω‖ ≤ C) →
      MeasureTheory.Integrable G (angleProductMeasure m) := fun {m} G C hmG hC => by
    let _ := isProbabilityMeasure_angleProduct m
    exact (MeasureTheory.integrable_const C).mono' hmG.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  intro n
  induction n with
  | zero =>
    intro stepRad z₀ _ _ _
    let _ := isProbabilityMeasure_angleProduct 0
    simp [kakutaniWalk]
  | succ n ih =>
    intro stepRad z₀ hc hr hz₀
    let sr' : Fin n → ℂ → ℝ := fun m => stepRad m.castSucc
    have hc' : ∀ m, Continuous (sr' m) := fun m => hc m.castSucc
    have hr' : ∀ m z, z ∈ Metric.closedBall (0 : ℂ) 1 → 0 ≤ sr' m z ∧ sr' m z ≤ 1 - ‖z‖ :=
      fun m z hz => hr m.castSucc z hz
    have hprev := ih sr' z₀ hc' hr' hz₀
    set μ₁ : MeasureTheory.Measure ℝ :=
      (ENNReal.ofReal (2 * Real.pi)⁻¹) •
        MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let _ : MeasureTheory.IsProbabilityMeasure μ₁ := isProbabilityMeasure_unitAngle
    let _ : MeasureTheory.IsProbabilityMeasure (angleProductMeasure n) :=
      isProbabilityMeasure_angleProduct n
    let _ : MeasureTheory.IsProbabilityMeasure (angleProductMeasure (n + 1)) :=
      isProbabilityMeasure_angleProduct (n + 1)
    -- Measure-preserving equivalence splitting Fin (n + 1) → ℝ into (ℝ × (Fin n → ℝ)) at last.
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ₁) (Fin.last n)
    have hinit_eq : ∀ (ω : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
        kakutaniWalk stepRad z₀ ω i.castSucc =
          kakutaniWalk sr' z₀ (fun m => ω m.castSucc) i := fun _ _ => by
      simp [kakutaniWalk, sr']
    have hhold_eq : ∀ (ω : Fin (n + 1) → ℝ) (k : ℕ), k ≤ n →
        doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) k =
          doobHoldInd lam (fun i => f (kakutaniWalk sr' z₀ (fun m => ω m.castSucc) i)) k := by
      intro ω k hk
      dsimp only [doobHoldInd]
      rw [doobHold_congr lam (fun i => f (kakutaniWalk stepRad z₀ ω i))
        (fun i => f (kakutaniWalk sr' z₀ (fun m => ω m.castSucc) i))
        (Nat.le_succ_of_le hk) hk fun j hj => hinit_eq ω ⟨j, Nat.lt_succ_of_le (hj.trans hk)⟩
        |> congrArg f]
    have hterm_int : ∀ j : Fin (n + 1), MeasureTheory.Integrable
        (fun ω : Fin (n + 1) → ℝ =>
          doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) j.1 *
            (f (kakutaniWalk stepRad z₀ ω j.succ) -
              f (kakutaniWalk stepRad z₀ ω j.castSucc)))
        (angleProductMeasure (n + 1)) := by
      intro j
      refine hbdd_int _ (2 * M)
        ((doobHoldInd_measurable lam _ (hfZ_meas stepRad z₀ hc hr hz₀) j.1 j.2.le).mul
          ((hfZ_meas stepRad z₀ hc hr hz₀ j.succ).sub
            (hfZ_meas stepRad z₀ hc hr hz₀ j.castSucc))) fun ω => ?_
      have hb : |doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) j.1| ≤ 1 := by
        dsimp [doobHoldInd]; split_ifs <;> norm_num
      have h1 := kakutaniWalk_mem_closedBall stepRad z₀ ω hr hz₀ j.succ
      have h2 := kakutaniWalk_mem_closedBall stepRad z₀ ω hr hz₀ j.castSucc
      have hd : |f (kakutaniWalk stepRad z₀ ω j.succ) -
          f (kakutaniWalk stepRad z₀ ω j.castSucc)| ≤ 2 * M := by
        rw [abs_le]
        exact ⟨by linarith [hnn _ (hU h1), hM _ h2], by linarith [hM _ h1, hnn _ (hU h2)]⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * (2 * M) := mul_le_mul hb hd (abs_nonneg _) zero_le_one
        _ = 2 * M := one_mul _
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hterm_int j),
      Fin.sum_univ_castSucc]
    -- First sum equals the n-step integral by projection measure preservation.
    have hmp_proj : MeasureTheory.MeasurePreserving
        (fun ω : Fin (n + 1) → ℝ => fun m : Fin n => ω m.castSucc)
        (angleProductMeasure (n + 1)) (angleProductMeasure n) := by
      have h1 : (fun ω : Fin (n + 1) → ℝ => fun m : Fin n => ω m.castSucc) =
          Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)) := by
        ext ω m
        simp [MeasurableEquiv.piFinSuccAbove, Fin.init_def]
      rw [h1]
      exact (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := angleProductMeasure n)).comp hmp
    have hfirst_eq : (∑ j : Fin n, ∫ ω,
          doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) j.castSucc.1 *
            (f (kakutaniWalk stepRad z₀ ω j.castSucc.succ) -
              f (kakutaniWalk stepRad z₀ ω j.castSucc.castSucc))
          ∂angleProductMeasure (n + 1)) =
        ∫ u, (∑ j : Fin n,
          doobHoldInd lam (fun i => f (kakutaniWalk sr' z₀ u i)) j.1 *
            (f (kakutaniWalk sr' z₀ u j.succ) - f (kakutaniWalk sr' z₀ u j.castSucc)))
          ∂angleProductMeasure n := by
      have hterm_int' : ∀ j : Fin n, MeasureTheory.Integrable
          (fun u : Fin n → ℝ =>
            doobHoldInd lam (fun i => f (kakutaniWalk sr' z₀ u i)) j.1 *
              (f (kakutaniWalk sr' z₀ u j.succ) - f (kakutaniWalk sr' z₀ u j.castSucc)))
          (angleProductMeasure n) := fun j =>
        hbdd_int _ (2 * M)
          ((doobHoldInd_measurable lam _ (hfZ_meas sr' z₀ hc' hr' hz₀) j.1 j.2.le).mul
            ((hfZ_meas sr' z₀ hc' hr' hz₀ j.succ).sub
              (hfZ_meas sr' z₀ hc' hr' hz₀ j.castSucc))) fun u => by
          have hb : |doobHoldInd lam (fun i => f (kakutaniWalk sr' z₀ u i)) j.1| ≤ 1 := by
            dsimp [doobHoldInd]; split_ifs <;> norm_num
          have h1 := kakutaniWalk_mem_closedBall sr' z₀ u hr' hz₀ j.succ
          have h2 := kakutaniWalk_mem_closedBall sr' z₀ u hr' hz₀ j.castSucc
          rw [Real.norm_eq_abs, abs_mul]
          have hd : |f (kakutaniWalk sr' z₀ u j.succ) -
              f (kakutaniWalk sr' z₀ u j.castSucc)| ≤ 2 * M :=
            abs_le.2 ⟨by linarith [hnn _ (hU h1), hM _ h2], by linarith [hM _ h1, hnn _ (hU h2)]⟩
          linarith [mul_le_mul hb hd (abs_nonneg _) zero_le_one]
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hterm_int' j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmp_eq : (∫ u, doobHoldInd lam (fun m => f (kakutaniWalk sr' z₀ u m)) j.1 *
            (f (kakutaniWalk sr' z₀ u j.succ) - f (kakutaniWalk sr' z₀ u j.castSucc))
            ∂angleProductMeasure n) =
          ∫ ω, doobHoldInd lam (fun m => f (kakutaniWalk sr' z₀ (fun i => ω i.castSucc) m)) j.1 *
            (f (kakutaniWalk sr' z₀ (fun i => ω i.castSucc) j.succ) -
              f (kakutaniWalk sr' z₀ (fun i => ω i.castSucc) j.castSucc))
            ∂angleProductMeasure (n + 1) := by
        rw [← hmp_proj.map_eq, MeasureTheory.integral_map hmp_proj.measurable.aemeasurable
          (by rw [hmp_proj.map_eq]; exact (hterm_int' j).aestronglyMeasurable)]
      rw [hmp_eq]
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        have hh := hhold_eq ω j.1 j.2.le
        have hs1 := hinit_eq ω j.succ
        have hs2 := hinit_eq ω j.castSucc
        simp only [Fin.val_castSucc, Fin.castSucc_succ] at hh hs1 hs2 ⊢
        rw [hh, hs1, hs2]
    -- Bound the last step using Fubini + subharmonic circle average + doobHoldInd ∈ [0, 1].
    have hlast_le : (∫ ω,
          doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) (Fin.last n).1 *
            (f (kakutaniWalk stepRad z₀ ω (Fin.last n).succ) -
              f (kakutaniWalk stepRad z₀ ω (Fin.last n).castSucc))
          ∂angleProductMeasure (n + 1)) ≤
        (∫ ω, f (kakutaniWalk stepRad z₀ ω (Fin.last (n + 1)))
          ∂angleProductMeasure (n + 1)) -
        (∫ u, f (kakutaniWalk sr' z₀ u (Fin.last n)) ∂angleProductMeasure n) := by
      let bfn : (Fin n → ℝ) → ℝ := fun u =>
        doobHoldInd lam (fun i => f (kakutaniWalk sr' z₀ u i)) n
      let zfn : (Fin n → ℝ) → ℂ := fun u => kakutaniWalk sr' z₀ u (Fin.last n)
      let stepFn : ℝ × (Fin n → ℝ) → ℝ := fun p =>
        f (zfn p.2 + (stepRad (Fin.last n) (zfn p.2) : ℂ) *
          Complex.exp ((p.1 : ℂ) * Complex.I)) - f (zfn p.2)
      have hstep_meas : Measurable stepFn := by
        have hzc : Continuous (fun p : ℝ × (Fin n → ℝ) =>
            zfn p.2 + (stepRad (Fin.last n) (zfn p.2) : ℂ) *
              Complex.exp ((p.1 : ℂ) * Complex.I)) := by
          have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) => zfn p.2) :=
            (kakutaniWalk_continuous sr' z₀ hc' (Fin.last n)).comp continuous_snd
          exact h1.add ((Complex.continuous_ofReal.comp ((hc (Fin.last n)).comp h1)).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))
        have hzmem : ∀ p : ℝ × (Fin n → ℝ),
            zfn p.2 + (stepRad (Fin.last n) (zfn p.2) : ℂ) *
              Complex.exp ((p.1 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
          intro p
          have hzp := kakutaniWalk_mem_closedBall sr' z₀ p.2 hr' hz₀ (Fin.last n)
          have hsp := hr (Fin.last n) (zfn p.2) hzp
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖zfn p.2 + (stepRad (Fin.last n) (zfn p.2) : ℂ) *
                Complex.exp ((p.1 : ℂ) * Complex.I)‖
              ≤ ‖zfn p.2‖ + stepRad (Fin.last n) (zfn p.2) := by
                exact (norm_add_le _ _).trans_eq (by rw [norm_ray_of_nonneg hsp.1])
            _ ≤ 1 := by linarith [hsp.2]
        exact (hf_meas.comp (hzc.subtype_mk hzmem).measurable).sub
          ((hfZ_meas sr' z₀ hc' hr' hz₀ (Fin.last n)).comp measurable_snd)
      have hb_meas : Measurable bfn :=
        doobHoldInd_measurable lam _ (hfZ_meas sr' z₀ hc' hr' hz₀) n le_rfl
      have hcond_nonneg : ∀ u : Fin n → ℝ, 0 ≤ ∫ φ, stepFn (φ, u) ∂μ₁ := by
        intro u
        set z : ℂ := zfn u
        have hzm : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          kakutaniWalk_mem_closedBall sr' z₀ u hr' hz₀ (Fin.last n)
        set r : ℝ := stepRad (Fin.last n) z
        have hrs : 0 ≤ r ∧ r ≤ 1 - ‖z‖ := hr (Fin.last n) z hzm
        have hcb_zr : Metric.closedBall z r ⊆ U := fun w hw => hU (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : dist w z ≤ r := Metric.mem_closedBall.1 hw
          have htri : ‖w‖ ≤ dist w z + ‖z‖ := by simpa [dist_eq_norm] using norm_add_le (w - z) z
          linarith [hrs.2])
        have hci : CircleIntegrable f z r :=
          (usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn hrs.1 hcb_zr).2.2
        have hint1 : MeasureTheory.Integrable
            (fun φ : ℝ => f (z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) μ₁ := by
          refine (MeasureTheory.integrable_const M).mono' ?_
            (Filter.Eventually.of_forall fun φ => ?_)
          · have hcm : Continuous (fun φ : ℝ =>
                z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :=
              continuous_const.add (continuous_const.mul
                (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
            have hmem : ∀ φ : ℝ, z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈
                Metric.closedBall (0 : ℂ) 1 := fun φ => by
              rw [Metric.mem_closedBall, dist_zero_right]
              calc ‖z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖
                  ≤ ‖z‖ + r := (norm_add_le _ _).trans_eq (by simp [abs_of_nonneg hrs.1])
                _ ≤ 1 := by linarith [hrs.2]
            exact (hf_meas.comp (Continuous.subtype_mk hcm hmem).measurable).aestronglyMeasurable
          · have hmem : z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈
                Metric.closedBall (0 : ℂ) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right]
              calc ‖z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖
                  ≤ ‖z‖ + r := (norm_add_le _ _).trans_eq (by simp [abs_of_nonneg hrs.1])
                _ ≤ 1 := by linarith [hrs.2]
            rw [Real.norm_of_nonneg (hnn _ (hU hmem))]
            exact hM _ hmem
        dsimp only [stepFn]
        rw [MeasureTheory.integral_sub hint1 (MeasureTheory.integrable_const _),
          MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
          integral_unitAngle_eq_circleAverage_step z hrs.1 hci]
        rcases eq_or_lt_of_le hrs.1 with hr0 | hrp
        · simp [← hr0, z]
        · rw [if_neg hrp.ne']
          linarith [hsub.2.2 z (hU hzm) r hrp hcb_zr]
      -- Push integral along hmp to μ₁.prod (angleProductMeasure n) and swap order.
      have hprod_int1 : MeasureTheory.Integrable (fun p : ℝ × (Fin n → ℝ) => bfn p.2 * stepFn p)
          (μ₁.prod (angleProductMeasure n)) := by
        refine (MeasureTheory.integrable_const (2 * M)).mono'
          ((hb_meas.comp measurable_snd).mul hstep_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        have hb : |bfn p.2| ≤ 1 := by dsimp [bfn, doobHoldInd]; split_ifs <;> norm_num
        have hzp := kakutaniWalk_mem_closedBall sr' z₀ p.2 hr' hz₀ (Fin.last n)
        have hsp := hr (Fin.last n) (zfn p.2) hzp
        have hnext : zfn p.2 + (stepRad (Fin.last n) (zfn p.2) : ℂ) *
            Complex.exp ((p.1 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc _ ≤ ‖zfn p.2‖ + stepRad (Fin.last n) (zfn p.2) := by
                exact (norm_add_le _ _).trans_eq (by rw [norm_ray_of_nonneg hsp.1])
            _ ≤ 1 := by linarith [hsp.2]
        have hd : |stepFn p| ≤ 2 * M :=
          abs_le.2 ⟨by dsimp [stepFn]; linarith [hnn _ (hU hnext), hM _ hzp],
            by dsimp [stepFn]; linarith [hM _ hnext, hnn _ (hU hzp)]⟩
        rw [Real.norm_eq_abs, abs_mul]
        linarith [mul_le_mul hb hd (abs_nonneg _) zero_le_one]
      have hprod_int2 : MeasureTheory.Integrable stepFn (μ₁.prod (angleProductMeasure n)) := by
        refine (MeasureTheory.integrable_const (2 * M)).mono' hstep_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        have hzp := kakutaniWalk_mem_closedBall sr' z₀ p.2 hr' hz₀ (Fin.last n)
        have hsp := hr (Fin.last n) (zfn p.2) hzp
        have hnext : zfn p.2 + (stepRad (Fin.last n) (zfn p.2) : ℂ) *
            Complex.exp ((p.1 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc _ ≤ ‖zfn p.2‖ + stepRad (Fin.last n) (zfn p.2) := by
                exact (norm_add_le _ _).trans_eq (by rw [norm_ray_of_nonneg hsp.1])
            _ ≤ 1 := by linarith [hsp.2]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by dsimp [stepFn]; linarith [hnn _ (hU hnext), hM _ hzp],
          by dsimp [stepFn]; linarith [hM _ hnext, hnn _ (hU hzp)]⟩
      have hprod_le : (∫ p, bfn p.2 * stepFn p ∂μ₁.prod (angleProductMeasure n)) ≤
          ∫ p, stepFn p ∂μ₁.prod (angleProductMeasure n) := by
        rw [MeasureTheory.integral_prod_symm _ hprod_int1,
          MeasureTheory.integral_prod_symm _ hprod_int2]
        refine MeasureTheory.integral_mono hprod_int1.integral_prod_right
          hprod_int2.integral_prod_right fun u => ?_
        change (∫ x : ℝ, bfn u * stepFn (x, u) ∂μ₁) ≤ ∫ x : ℝ, stepFn (x, u) ∂μ₁
        rw [MeasureTheory.integral_const_mul]
        have hbu : bfn u ≤ 1 := by dsimp [bfn, doobHoldInd]; split_ifs <;> norm_num
        calc bfn u * (∫ φ, stepFn (φ, u) ∂μ₁)
            ≤ 1 * (∫ φ, stepFn (φ, u) ∂μ₁) :=
              mul_le_mul_of_nonneg_right hbu (hcond_nonneg u)
          _ = ∫ φ, stepFn (φ, u) ∂μ₁ := one_mul _
      have hlhs_eq : (∫ ω,
            doobHoldInd lam (fun i => f (kakutaniWalk stepRad z₀ ω i)) (Fin.last n).1 *
              (f (kakutaniWalk stepRad z₀ ω (Fin.last n).succ) -
                f (kakutaniWalk stepRad z₀ ω (Fin.last n).castSucc))
            ∂angleProductMeasure (n + 1)) =
          ∫ p, bfn p.2 * stepFn p ∂μ₁.prod (angleProductMeasure n) := by
        change _ = ∫ p, (fun q : ℝ × (Fin n → ℝ) => bfn q.2 * stepFn q) p
          ∂μ₁.prod (MeasureTheory.Measure.pi fun _ : Fin n => μ₁)
        rw [← hmp.integral_comp' (fun q : ℝ × (Fin n → ℝ) => bfn q.2 * stepFn q)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        have hh := hhold_eq ω n le_rfl
        have hrem : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
            (Fin.last n) ω).2 = fun m : Fin n => ω m.castSucc := by
          ext m; simp [MeasurableEquiv.piFinSuccAbove, Fin.init_def]
        have hfst : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
            (Fin.last n) ω).1 = ω (Fin.last n) := rfl
        have hsucc : kakutaniWalk stepRad z₀ ω (Fin.last n).succ =
            zfn (fun m => ω m.castSucc) +
              (stepRad (Fin.last n) (zfn (fun m => ω m.castSucc)) : ℂ) *
                Complex.exp ((ω (Fin.last n) : ℂ) * Complex.I) := by
          rw [Fin.succ_last]
          simp [kakutaniWalk, zfn, sr']
        have hcast := hinit_eq ω (Fin.last n)
        simp only [Fin.val_last, hh, hrem, hfst, bfn, stepFn, hsucc, hcast, zfn]
      have hrhs_eq : (∫ p, stepFn p ∂μ₁.prod (angleProductMeasure n)) =
          (∫ ω, f (kakutaniWalk stepRad z₀ ω (Fin.last (n + 1)))
            ∂angleProductMeasure (n + 1)) -
          (∫ u, f (kakutaniWalk sr' z₀ u (Fin.last n)) ∂angleProductMeasure n) := by
        change (∫ p, stepFn p ∂μ₁.prod (MeasureTheory.Measure.pi fun _ : Fin n => μ₁)) = _
        rw [← hmp.integral_comp' stepFn]
        have h1 : MeasureTheory.Integrable
            (fun ω => f (kakutaniWalk stepRad z₀ ω (Fin.last (n + 1))))
            (angleProductMeasure (n + 1)) :=
          hbdd_int _ M (hfZ_meas stepRad z₀ hc hr hz₀ (Fin.last (n + 1))) fun ω => by
            have hm := kakutaniWalk_mem_closedBall stepRad z₀ ω hr hz₀ (Fin.last (n + 1))
            rw [Real.norm_of_nonneg (hnn _ (hU hm))]; exact hM _ hm
        have h2 : MeasureTheory.Integrable
            (fun ω => f (kakutaniWalk stepRad z₀ ω (Fin.last n).castSucc))
            (angleProductMeasure (n + 1)) :=
          hbdd_int _ M (hfZ_meas stepRad z₀ hc hr hz₀ (Fin.last n).castSucc) fun ω => by
            have hm := kakutaniWalk_mem_closedBall stepRad z₀ ω hr hz₀ (Fin.last n).castSucc
            rw [Real.norm_of_nonneg (hnn _ (hU hm))]; exact hM _ hm
        have hcongr : (∫ ω, stepFn (MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (n + 1) => ℝ) (Fin.last n) ω) ∂angleProductMeasure (n + 1)) =
            ∫ ω, (f (kakutaniWalk stepRad z₀ ω (Fin.last (n + 1))) -
              f (kakutaniWalk stepRad z₀ ω (Fin.last n).castSucc))
            ∂angleProductMeasure (n + 1) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp [stepFn, zfn, sr', kakutaniWalk, Fin.init_def]
        refine (hcongr.trans (MeasureTheory.integral_sub h1 h2)).trans ?_
        congr 1
        have hmp_eq2 : (∫ u, f (kakutaniWalk sr' z₀ u (Fin.last n)) ∂angleProductMeasure n) =
            ∫ ω, f (kakutaniWalk sr' z₀ (fun i => ω i.castSucc) (Fin.last n))
              ∂angleProductMeasure (n + 1) := by
          have hint_u : MeasureTheory.Integrable
              (fun u => f (kakutaniWalk sr' z₀ u (Fin.last n))) (angleProductMeasure n) :=
            hbdd_int _ M (hfZ_meas sr' z₀ (fun i => hc i.castSucc) (fun i => hr i.castSucc)
              hz₀ (Fin.last n)) fun u => by
              have hm := kakutaniWalk_mem_closedBall sr' z₀ u (fun i => hr i.castSucc) hz₀
                (Fin.last n)
              rw [Real.norm_of_nonneg (hnn _ (hU hm))]; exact hM _ hm
          rw [← hmp_proj.map_eq, MeasureTheory.integral_map hmp_proj.measurable.aemeasurable
            (by rw [hmp_proj.map_eq]; exact hint_u.aestronglyMeasurable)]
        rw [hmp_eq2]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω =>
          congrArg f (hinit_eq ω (Fin.last n)))
      linarith
    linarith

/-- Terminal subharmonic expectation is bounded by the normalized boundary integral
`(2π)⁻¹ * ∫_0^{2π} f(exp(i θ)) dθ` for every Kakutani circle-step walk started at `0`. -/
private lemma kakutani_terminal_expect_le {U : Set ℂ} {f : ℂ → ℝ}
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z) {n : ℕ} (stepRad : Fin n → ℂ → ℝ)
    (hc : ∀ k, Continuous (stepRad k))
    (hr : ∀ k z, z ∈ Metric.closedBall (0 : ℂ) 1 → 0 ≤ stepRad k z ∧ stepRad k z ≤ 1 - ‖z‖) :
    (∫ ω, f (kakutaniWalk stepRad 0 ω (Fin.last n)) ∂angleProductMeasure n) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨⟨M, _, hM⟩, hf_meas, _⟩ :=
    usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn zero_le_one hU
  obtain ⟨g, hg_cont, hg_per, _, hg_nn, hmaj, hint_lim⟩ :=
    subharmonic_baire_poisson_approx hU hsub hnn
  have hz₀ : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  -- For each m, P_m := poissonExt (g m) is a martingale along the walk and majorizes f on Dbar.
  obtain ⟨g', hg'_cont, hg'_per, hg'_ge, hg'_nn, hmaj', hint'_lim⟩ :=
    subharmonic_baire_poisson_approx hU hsub hnn
  have hmaj_all : ∀ m : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≤ poissonExt (g' m) z := by
    intro m z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · have hzeq : z = (‖z‖ : ℂ) * Complex.exp (((Complex.arg z : ℝ) : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hzeq, poissonExt_polar (norm_nonneg z) hlt]
      exact hmaj' m ‖z‖ (Complex.arg z) (norm_nonneg z) hlt
    · have hzeq : z = Complex.exp (((Complex.arg z : ℝ) : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I z
        simpa [heq] using this.symm
      rw [hzeq, poissonExt_sphere (hg'_per m)]
      exact hg'_ge m (Complex.arg z)
  -- Martingale identity for poissonExt (g' m) via dilation s ∈ (0, 1), s → 1⁻.
  have hmart : ∀ (m : ℕ) (s : ℝ), 0 < s → s < 1 →
      ∀ {k : ℕ} (sr : Fin k → ℂ → ℝ),
        (∀ i, Continuous (sr i)) →
        (∀ i z, z ∈ Metric.closedBall (0 : ℂ) 1 → 0 ≤ sr i z ∧ sr i z ≤ 1 - ‖z‖) →
        (∫ ω, poissonExt (g' m) ((s : ℂ) * kakutaniWalk sr 0 ω (Fin.last k))
          ∂angleProductMeasure k) = poissonExt (g' m) 0 := by
    intro m s hs0 hs1 k
    have hPc := poissonExt_continuousOn (hg'_cont m) (hg'_per m)
    obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.2 zero_le_one) (continuous_abs.comp_continuousOn hPc)
    set MP : ℝ := |poissonExt (g' m) wM|
    induction k with
    | zero =>
      intro sr _ _
      let _ := isProbabilityMeasure_angleProduct 0
      simp [kakutaniWalk]
    | succ k ih =>
      intro sr hcs hrs
      let sr' : Fin k → ℂ → ℝ := fun i => sr i.castSucc
      set μ₁ : MeasureTheory.Measure ℝ :=
        (ENNReal.ofReal (2 * Real.pi)⁻¹) •
          MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
      let _ : MeasureTheory.IsProbabilityMeasure μ₁ := isProbabilityMeasure_unitAngle
      let _ : MeasureTheory.IsProbabilityMeasure (angleProductMeasure k) :=
        isProbabilityMeasure_angleProduct k
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => μ₁) (Fin.last k)
      let fn : ℝ × (Fin k → ℝ) → ℝ := fun p =>
        let z := kakutaniWalk sr' 0 p.2 (Fin.last k)
        poissonExt (g' m) ((s : ℂ) * (z + (sr (Fin.last k) z : ℂ) *
          Complex.exp ((p.1 : ℂ) * Complex.I)))
      have hfn_cont : Continuous fn := by
        have hzc : Continuous (fun p : ℝ × (Fin k → ℝ) =>
            kakutaniWalk sr' 0 p.2 (Fin.last k)) :=
          (kakutaniWalk_continuous sr' 0 (fun i => hcs i.castSucc) (Fin.last k)).comp
            continuous_snd
        have hwc : Continuous (fun p : ℝ × (Fin k → ℝ) =>
            (s : ℂ) * (kakutaniWalk sr' 0 p.2 (Fin.last k) +
              (sr (Fin.last k) (kakutaniWalk sr' 0 p.2 (Fin.last k)) : ℂ) *
                Complex.exp ((p.1 : ℂ) * Complex.I))) :=
          continuous_const.mul (hzc.add
            ((Complex.continuous_ofReal.comp ((hcs (Fin.last k)).comp hzc)).mul
              (Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))))
        exact hPc.comp_continuous hwc fun p => by
          have hzp := kakutaniWalk_mem_closedBall sr' 0 p.2
            (fun i z hz => hrs i.castSucc z hz) hz₀ (Fin.last k)
          have hsp := hrs (Fin.last k) _ hzp
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg hs0.le]
          have h1 : ‖kakutaniWalk sr' 0 p.2 (Fin.last k) +
              (sr (Fin.last k) _ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)‖ ≤ 1 :=
            (norm_add_le _ _).trans (by rw [norm_ray_of_nonneg hsp.1]; linarith [hsp.2])
          nlinarith
      have hfn_int : MeasureTheory.Integrable fn (μ₁.prod (angleProductMeasure k)) :=
        (MeasureTheory.integrable_const MP).mono' hfn_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            have hzp := kakutaniWalk_mem_closedBall sr' 0 p.2
              (fun i z hz => hrs i.castSucc z hz) hz₀ (Fin.last k)
            have hsp := hrs (Fin.last k) _ hzp
            have hmem : (s : ℂ) * (kakutaniWalk sr' 0 p.2 (Fin.last k) +
                (sr (Fin.last k) (kakutaniWalk sr' 0 p.2 (Fin.last k)) : ℂ) *
                Complex.exp ((p.1 : ℂ) * Complex.I)) ∈
                Metric.closedBall (0 : ℂ) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg hs0.le]
              have h1 : ‖kakutaniWalk sr' 0 p.2 (Fin.last k) +
                  (sr (Fin.last k) _ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)‖ ≤ 1 :=
                (norm_add_le _ _).trans (by rw [norm_ray_of_nonneg hsp.1]; linarith [hsp.2])
              nlinarith
            exact hwM hmem)
      have heq_p : (∫ ω, poissonExt (g' m)
            ((s : ℂ) * kakutaniWalk sr 0 ω (Fin.last (k + 1)))
            ∂angleProductMeasure (k + 1)) =
          ∫ p, fn p ∂μ₁.prod (angleProductMeasure k) := by
        change _ = ∫ p, fn p ∂μ₁.prod (MeasureTheory.Measure.pi fun _ : Fin k => μ₁)
        rw [← hmp.integral_comp' fn]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp [fn, sr', kakutaniWalk, Fin.init_def]
      rw [heq_p, MeasureTheory.integral_prod_symm _ hfn_int]
      have hinner : ∀ u : Fin k → ℝ, (∫ φ, fn (φ, u) ∂μ₁) =
          poissonExt (g' m) ((s : ℂ) * kakutaniWalk sr' 0 u (Fin.last k)) := by
        intro u
        set z := kakutaniWalk sr' 0 u (Fin.last k)
        have hzm := kakutaniWalk_mem_closedBall sr' 0 u
          (fun i w hw => hrs i.castSucc w hw) hz₀ (Fin.last k)
        set r := sr (Fin.last k) z
        have hrz := hrs (Fin.last k) z hzm
        have hcb_s : Metric.closedBall ((s : ℂ) * z) (s * r) ⊆ Metric.ball (0 : ℂ) 1 := by
          intro w hw
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : dist w ((s : ℂ) * z) ≤ s * r := Metric.mem_closedBall.1 hw
          have h2 : ‖w‖ ≤ dist w ((s : ℂ) * z) + ‖(s : ℂ) * z‖ := by
            simpa [dist_eq_norm] using norm_add_le (w - (s : ℂ) * z) ((s : ℂ) * z)
          rw [norm_mul, Complex.norm_of_nonneg hs0.le] at h2
          nlinarith [hrz.2, norm_nonneg z]
        have hrew' : (fun φ : ℝ => fn (φ, u)) = fun φ : ℝ =>
            poissonExt (g' m) ((s : ℂ) * z + ((s * r : ℝ) : ℂ) *
              Complex.exp ((φ : ℂ) * Complex.I)) := by
          ext φ
          change poissonExt (g' m)
            ((s : ℂ) * (z + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) = _
          congr 1; push_cast; ring
        rw [hrew', integral_unitAngle_eq_circleAverage_step ((s : ℂ) * z)
          (mul_nonneg hs0.le hrz.1)
          ((hPc.mono (Metric.sphere_subset_closedBall.trans
            (by simpa [abs_of_nonneg (mul_nonneg hs0.le hrz.1)] using
              hcb_s.trans Metric.ball_subset_closedBall))).circleIntegrable')]
        rcases eq_or_lt_of_le hrz.1 with hr0 | hrp
        · simp [← hr0, z]
        · rw [if_neg (mul_pos hs0 hrp).ne']
          exact poissonExt_circleAverage (hg'_cont m) (mul_pos hs0 hrp) hcb_s
      simp_rw [hinner]
      exact ih sr' (fun i => hcs i.castSucc) (fun i w hw => hrs i.castSucc w hw)
  have hle_m : ∀ m : ℕ,
      (∫ ω, f (kakutaniWalk stepRad 0 ω (Fin.last n)) ∂angleProductMeasure n) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g' m θ := by
    intro m
    let _ := isProbabilityMeasure_angleProduct n
    have hPc := poissonExt_continuousOn (hg'_cont m) (hg'_per m)
    obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.2 zero_le_one) (continuous_abs.comp_continuousOn hPc)
    set MP : ℝ := |poissonExt (g' m) wM|
    have hint_f : MeasureTheory.Integrable
        (fun ω => f (kakutaniWalk stepRad 0 ω (Fin.last n))) (angleProductMeasure n) :=
      (MeasureTheory.integrable_const M).mono'
        (hf_meas.comp ((kakutaniWalk_continuous stepRad 0 hc (Fin.last n)).subtype_mk
          (fun ω => kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀
            (Fin.last n))).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          have hm := kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀ (Fin.last n)
          rw [Real.norm_of_nonneg (hnn _ (hU hm))]; exact hM _ hm)
    have hint_P : MeasureTheory.Integrable
        (fun ω => poissonExt (g' m) (kakutaniWalk stepRad 0 ω (Fin.last n)))
        (angleProductMeasure n) :=
      (MeasureTheory.integrable_const MP).mono'
        (hPc.comp_continuous (kakutaniWalk_continuous stepRad 0 hc (Fin.last n))
          (fun ω => kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀
            (Fin.last n))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω =>
          hwM (kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀ (Fin.last n)))
    have h1 : (∫ ω, f (kakutaniWalk stepRad 0 ω (Fin.last n)) ∂angleProductMeasure n) ≤
        ∫ ω, poissonExt (g' m) (kakutaniWalk stepRad 0 ω (Fin.last n))
          ∂angleProductMeasure n :=
      MeasureTheory.integral_mono hint_f hint_P fun ω =>
        hmaj_all m _ (kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀ (Fin.last n))
    have hP_eq : (∫ ω, poissonExt (g' m) (kakutaniWalk stepRad 0 ω (Fin.last n))
          ∂angleProductMeasure n) = poissonExt (g' m) 0 := by
      let sk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
      have hsk0 : ∀ k, 0 < sk k := fun k => by
        have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp [sk]; linarith
      have hsk1 : ∀ k, sk k < 1 := fun k => by
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        dsimp [sk]; linarith
      have hsk_lim : Filter.Tendsto sk Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          refine h1.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa [sk] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hdct : Filter.Tendsto
          (fun k => ∫ ω, poissonExt (g' m) ((sk k : ℂ) *
            kakutaniWalk stepRad 0 ω (Fin.last n)) ∂angleProductMeasure n)
          Filter.atTop
          (nhds (∫ ω, poissonExt (g' m) (kakutaniWalk stepRad 0 ω (Fin.last n))
            ∂angleProductMeasure n)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => MP)
          (fun k => by
            have hck : Continuous (fun ω : Fin n → ℝ =>
                (sk k : ℂ) * kakutaniWalk stepRad 0 ω (Fin.last n)) :=
              continuous_const.mul (kakutaniWalk_continuous stepRad 0 hc (Fin.last n))
            refine (hPc.comp_continuous hck fun ω => ?_).aestronglyMeasurable
            have hm : ‖kakutaniWalk stepRad 0 ω (Fin.last n)‖ ≤ 1 := by
              simpa using kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀ (Fin.last n)
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul,
              Complex.norm_of_nonneg (hsk0 k).le]
            exact (mul_le_mul (hsk1 k).le hm (norm_nonneg _) zero_le_one).trans (by norm_num))
          (MeasureTheory.integrable_const MP)
          (fun k => Filter.Eventually.of_forall fun ω => hwM (by
            have hm := kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀ (Fin.last n)
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul,
              Complex.norm_of_nonneg (hsk0 k).le]
            have : ‖kakutaniWalk stepRad 0 ω (Fin.last n)‖ ≤ 1 := by simpa using hm
            exact (mul_le_mul (hsk1 k).le this (norm_nonneg _) zero_le_one).trans (by norm_num)))
          (Filter.Eventually.of_forall fun ω => by
            set z := kakutaniWalk stepRad 0 ω (Fin.last n)
            have hzm := kakutaniWalk_mem_closedBall stepRad 0 ω hr hz₀ (Fin.last n)
            have hzt : Filter.Tendsto (fun k => (sk k : ℂ) * z) Filter.atTop
                (nhdsWithin z (Metric.closedBall (0 : ℂ) 1)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
                hsk_lim).mul_const z, Filter.Eventually.of_forall fun k => ?_⟩
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul,
                Complex.norm_of_nonneg (hsk0 k).le]
              have : ‖z‖ ≤ 1 := by simpa using hzm
              exact (mul_le_mul (hsk1 k).le this (norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (hPc z hzm).tendsto.comp hzt)
      have hconst : (fun k => ∫ ω, poissonExt (g' m) ((sk k : ℂ) *
          kakutaniWalk stepRad 0 ω (Fin.last n)) ∂angleProductMeasure n) =
          fun _ => poissonExt (g' m) 0 :=
        funext fun k => hmart m (sk k) (hsk0 k) (hsk1 k) stepRad hc hr
      rw [hconst] at hdct
      exact tendsto_nhds_unique hdct tendsto_const_nhds
    have hP0 : poissonExt (g' m) 0 = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g' m θ := by
      have := poissonExt_polar (g := g' m) (r := 0) le_rfl zero_lt_one 0
      simpa [poissonDiskKernel] using this
    linarith [h2pi]
  exact ge_of_tendsto (hint'_lim.const_mul (2 * Real.pi)⁻¹) (Filter.Eventually.of_forall hle_m)

/-- **Theorem 9 (Sharp constant-`1` Kakutani-Doob circle-walk upcrossing inequality for arbitrary
nonnegative subharmonic functions).**
For every open set `U ⊇ Metric.closedBall 0 1`, every nonnegative subharmonic function `f : ℂ → ℝ`
on `U`, every threshold `lam > 0`, every horizon `n : ℕ`, and every continuous step-radius rule
`stepRad : Fin n → ℂ → ℝ` with `0 ≤ stepRad k z ≤ 1 - ‖z‖` on `closedBall 0 1`, the isotropic
circle-step walk started at `0` satisfies
`2π * ∫ ω, U_lam(f ∘ Z(ω)) dP(ω) ≤ lam⁻¹ * ∫ θ in 0..2π, f(exp(i θ)) dθ`
with exact constant `1`. -/
theorem kakutani_walk_upcrossing_le (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ)
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hsub : SubharmonicOn f U)
    (hnn : ∀ z ∈ U, 0 ≤ f z) (hlam : 0 < lam) (n : ℕ) (stepRad : Fin n → ℂ → ℝ)
    (hcont : ∀ k, Continuous (stepRad k))
    (hrad : ∀ k z, z ∈ Metric.closedBall (0 : ℂ) 1 →
      0 ≤ stepRad k z ∧ stepRad k z ≤ 1 - ‖z‖) :
    2 * Real.pi * (∫ ω,
        (seqUpcrossings lam (fun j => f (kakutaniWalk stepRad 0 ω j)) : ℝ)
        ∂angleProductMeasure n) ≤
      lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let _ := isProbabilityMeasure_angleProduct n
  obtain ⟨⟨M, _, hM⟩, hf_meas, _⟩ :=
    usc_nonneg_bdd_and_integrable hsub.1 hsub.2.1 hnn zero_le_one hU
  have hz₀ : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  let v : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun ω j => f (kakutaniWalk stepRad 0 ω j)
  have hv_nn : ∀ ω j, 0 ≤ v ω j := fun ω j =>
    hnn _ (hU (kakutaniWalk_mem_closedBall stepRad 0 ω hrad hz₀ j))
  have hv_meas : ∀ j, Measurable fun ω => v ω j := fun j =>
    hf_meas.comp ((kakutaniWalk_continuous stepRad 0 hcont j).subtype_mk
      (fun ω => kakutaniWalk_mem_closedBall stepRad 0 ω hrad hz₀ j)).measurable
  have hpt : ∀ ω, lam * (seqUpcrossings lam (v ω) : ℝ) ≤
      ∑ j : Fin n, doobHoldInd lam (v ω) j.1 * (v ω j.succ - v ω j.castSucc) := by
    intro ω
    have h1 : (seqUpcrossings lam (v ω) : ℝ) ≤ (doobCount lam (v ω) n : ℝ) := by
      exact_mod_cast seqUpcrossings_le_doobCount_of_pos hlam (v ω)
    have h2 := doob_telescoping_le lam hlam (v ω) (hv_nn ω) n le_rfl
    have hextra : 0 ≤ if doobHold lam (v ω) n then v ω ⟨n, Nat.lt_succ_self n⟩ else 0 := by
      split_ifs
      · exact hv_nn ω _
      · exact le_rfl
    have hsum_eq : (∑ j : Fin n,
          if j.1 < n then
            (if doobHold lam (v ω) j.1 then (1 : ℝ) else 0) * (v ω j.succ - v ω j.castSucc)
          else 0) =
        ∑ j : Fin n, doobHoldInd lam (v ω) j.1 * (v ω j.succ - v ω j.castSucc) :=
      Finset.sum_congr rfl fun j _ => by simp [j.2, doobHoldInd]
    rw [hsum_eq] at h2
    linarith [mul_le_mul_of_nonneg_left h1 hlam.le]
  have hrhs_int : MeasureTheory.Integrable
      (fun ω => ∑ j : Fin n, doobHoldInd lam (v ω) j.1 * (v ω j.succ - v ω j.castSucc))
      (angleProductMeasure n) := by
    refine MeasureTheory.integrable_finsetSum Finset.univ fun j _ => ?_
    refine (MeasureTheory.integrable_const (2 * M)).mono'
      ((doobHoldInd_measurable lam v hv_meas j.1 j.2.le).mul
        ((hv_meas j.succ).sub (hv_meas j.castSucc))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hb : |doobHoldInd lam (v ω) j.1| ≤ 1 := by dsimp [doobHoldInd]; split_ifs <;> norm_num
    have h1 := kakutaniWalk_mem_closedBall stepRad 0 ω hrad hz₀ j.succ
    have h2 := kakutaniWalk_mem_closedBall stepRad 0 ω hrad hz₀ j.castSucc
    have hd : |v ω j.succ - v ω j.castSucc| ≤ 2 * M :=
      abs_le.2 ⟨by linarith [hv_nn ω j.succ, hM _ h2], by linarith [hM _ h1, hv_nn ω j.castSucc]⟩
    rw [Real.norm_eq_abs, abs_mul]
    linarith [mul_le_mul hb hd (abs_nonneg _) zero_le_one]
  -- Integral bound on seqUpcrossings over the product angle measure.
  have hup_meas : Measurable (fun ω => (seqUpcrossings lam (v ω) : ℝ)) := by
    have hset : ∀ N : ℕ, MeasurableSet {ω : Fin n → ℝ | HasSeqUpcrossings lam (v ω) N} := by
      intro N
      have heq : {ω : Fin n → ℝ | HasSeqUpcrossings lam (v ω) N} =
          ⋃ (s : Fin N → Fin (n + 1)) (t : Fin N → Fin (n + 1)),
            if (∀ i, s i < t i) ∧ (∀ i j, i < j → t i < s j) then
              ⋂ i : Fin N, ({ω | v ω (s i) = 0} ∩ {ω | lam ≤ v ω (t i)})
            else ∅ := by
        classical
        ext ω
        simp only [HasSeqUpcrossings, Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun ⟨s, t, hst, hord, hv'⟩ =>
          ⟨s, t, by rw [if_pos ⟨hst, hord⟩]; exact Set.mem_iInter.2 hv'⟩,
          fun ⟨s, t, hm⟩ => ?_⟩
        by_cases hc : (∀ i, s i < t i) ∧ (∀ i j, i < j → t i < s j)
        · rw [if_pos hc] at hm
          exact ⟨s, t, hc.1, hc.2, Set.mem_iInter.1 hm⟩
        · rw [if_neg hc] at hm
          exact False.elim hm
      classical
      rw [heq]
      refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => ?_
      split_ifs
      · exact MeasurableSet.iInter fun i =>
          ((measurableSet_singleton 0).preimage (hv_meas (s i))).inter
            (measurableSet_Ici.preimage (hv_meas (t i)))
      · exact MeasurableSet.empty
    have hcnt_le : ∀ ω, seqUpcrossings lam (v ω) ≤ n := fun ω =>
      (seqUpcrossings_le_doobCount_of_pos hlam (v ω)).trans (by
        have : ∀ k : ℕ, doobCount lam (v ω) k ≤ k := fun k => by
          induction k with
          | zero => simp [doobCount]
          | succ k ih => dsimp [doobCount]; split_ifs <;> omega
        exact this n)
    refine Measurable.comp (g := fun m : ℕ => (m : ℝ)) (by fun_prop) ?_
    refine measurable_to_countable' fun m => ?_
    by_cases hmn : m ≤ n
    · have heq : {ω | seqUpcrossings lam (v ω) = m} =
          {ω | HasSeqUpcrossings lam (v ω) m} ∩
            ⋂ k ∈ Finset.Ioc m n, {ω | HasSeqUpcrossings lam (v ω) k}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioc,
          Set.mem_compl_iff]
        refine ⟨fun hm => ?_, fun ⟨hm, hno⟩ => ?_⟩
        · subst hm
          have hne : {N : ℕ | HasSeqUpcrossings lam (v ω) N}.Nonempty :=
            ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
          have hbd : BddAbove {N : ℕ | HasSeqUpcrossings lam (v ω) N} := by
            refine ⟨doobCount lam (v ω) n, fun N hN => ?_⟩
            have hle : seqUpcrossings lam (v ω) ≤ doobCount lam (v ω) n :=
              seqUpcrossings_le_doobCount_of_pos hlam (v ω)
            exact (le_csSup (⟨n, fun K ⟨s, t, hst, hord, _⟩ => by
              rcases Nat.eq_zero_or_pos K with rfl | _
              · exact Nat.zero_le _
              · have hg : ∀ r : ℕ, (hr' : r < K) → r + 1 ≤ (t ⟨r, hr'⟩).1 := fun r hr' => by
                  induction r with
                  | zero => have := hst ⟨0, hr'⟩; change 1 ≤ (t ⟨0, hr'⟩).1; omega
                  | succ r ihr =>
                    have h1 := ihr (Nat.lt_of_succ_lt hr')
                    have h2 : (t ⟨r, Nat.lt_of_succ_lt hr'⟩).1 < (s ⟨r + 1, hr'⟩).1 :=
                      hord ⟨r, Nat.lt_of_succ_lt hr'⟩ ⟨r + 1, hr'⟩ (by change r < r + 1; omega)
                    have h3 : (s ⟨r + 1, hr'⟩).1 < (t ⟨r + 1, hr'⟩).1 := hst ⟨r + 1, hr'⟩
                    omega
                have := hg (K - 1) (by omega)
                have := (t ⟨K - 1, by omega⟩).2
                omega⟩ : BddAbove {N : ℕ | HasSeqUpcrossings lam (v ω) N}) hN).trans hle
          refine ⟨Nat.sSup_mem hne hbd, fun k hk hhas => ?_⟩
          exact not_le_of_gt hk.1 (le_csSup hbd hhas)
        · have hbd : BddAbove {N : ℕ | HasSeqUpcrossings lam (v ω) N} := by
            refine ⟨n, fun K hK => ?_⟩
            rcases Nat.eq_zero_or_pos K with rfl | _
            · exact Nat.zero_le _
            · rcases hK with ⟨s, t, hst, hord, _⟩
              have hg : ∀ r : ℕ, (hr' : r < K) → r + 1 ≤ (t ⟨r, hr'⟩).1 := fun r hr' => by
                induction r with
                | zero => have := hst ⟨0, hr'⟩; change 1 ≤ (t ⟨0, hr'⟩).1; omega
                | succ r ihr =>
                  have h1 := ihr (Nat.lt_of_succ_lt hr')
                  have h2 : (t ⟨r, Nat.lt_of_succ_lt hr'⟩).1 < (s ⟨r + 1, hr'⟩).1 :=
                    hord ⟨r, Nat.lt_of_succ_lt hr'⟩ ⟨r + 1, hr'⟩ (by change r < r + 1; omega)
                  have h3 : (s ⟨r + 1, hr'⟩).1 < (t ⟨r + 1, hr'⟩).1 := hst ⟨r + 1, hr'⟩
                  omega
              have := hg (K - 1) (by omega)
              have := (t ⟨K - 1, by omega⟩).2
              omega
          apply le_antisymm
          · refine csSup_le ⟨m, hm⟩ fun k hk => ?_
            by_contra hgt
            exact hno k ⟨lt_of_not_ge hgt, hbd.choose_spec |> fun _ => by
              have hk1 : k ≤ seqUpcrossings lam (v ω) := le_csSup hbd hk
              have hk2 : seqUpcrossings lam (v ω) ≤ n := hcnt_le ω
              exact hk1.trans hk2⟩ hk
          · exact le_csSup hbd hm
      change MeasurableSet {ω | seqUpcrossings lam (v ω) = m}
      rw [heq]
      exact (hset m).inter (MeasurableSet.iInter fun k =>
        MeasurableSet.iInter fun _ => (hset k).compl)
    · have heq : {ω | seqUpcrossings lam (v ω) = m} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; have := hcnt_le ω; omega
      change MeasurableSet {ω | seqUpcrossings lam (v ω) = m}
      rw [heq]; exact MeasurableSet.empty
  have hup_int : MeasureTheory.Integrable
      (fun ω => (seqUpcrossings lam (v ω) : ℝ)) (angleProductMeasure n) :=
    (MeasureTheory.integrable_const (n : ℝ)).mono' hup_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have h1 := seqUpcrossings_le_doobCount_of_pos hlam (v ω)
        have h2 : ∀ k : ℕ, doobCount lam (v ω) k ≤ k := fun k => by
          induction k with
          | zero => simp [doobCount]
          | succ k ih => dsimp [doobCount]; split_ifs <;> omega
        exact_mod_cast h1.trans (h2 n))
  have hint_doob : lam * (∫ ω, (seqUpcrossings lam (v ω) : ℝ) ∂angleProductMeasure n) ≤
      (∫ ω, f (kakutaniWalk stepRad 0 ω (Fin.last n)) ∂angleProductMeasure n) := by
    rw [← MeasureTheory.integral_const_mul]
    have h1 := MeasureTheory.integral_mono (hup_int.const_mul lam) hrhs_int hpt
    have h2 := kakutani_predictable_sum_le hU hsub hnn lam stepRad 0 hcont hrad hz₀
    have hf0 : 0 ≤ f 0 := hnn 0 (hU hz₀)
    linarith
  have hterm := kakutani_terminal_expect_le hU hsub hnn stepRad hcont hrad
  have hle1 : (∫ ω, (seqUpcrossings lam (v ω) : ℝ) ∂angleProductMeasure n) ≤
      lam⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I))) :=
    (le_inv_mul_iff₀ hlam).2 (hint_doob.trans hterm)
  have := mul_le_mul_of_nonneg_left hle1 h2pi.le
  have hsimp : 2 * Real.pi * (lam⁻¹ * ((2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)))) =
      lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)) := by
    set I := ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I))
    calc 2 * Real.pi * (lam⁻¹ * ((2 * Real.pi)⁻¹ * I))
        = (2 * Real.pi * (2 * Real.pi)⁻¹) * (lam⁻¹ * I) := by ring
      _ = lam⁻¹ * I := by rw [mul_inv_cancel₀ h2pi.ne', one_mul]
  linarith

end Mathoverflow464399

end
