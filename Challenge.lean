module

public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.CircleAverage

@[expose] public section

namespace Mathoverflow464399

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow464399

end
