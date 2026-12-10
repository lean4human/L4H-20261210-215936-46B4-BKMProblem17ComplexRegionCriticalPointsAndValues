import Mathlib

def wishpool_target_prop : Prop :=
  let PhasePoint := ℝ × ℝ × ℝ × ℝ

  let Level := ℝ × ℝ

  let Admissible (c : Polynomial ℝ) : Prop :=
    c.Monic ∧ c.natDegree = 5 ∧ 0 < c.eval 0 ∧
      ∃ roots : Fin 5 → ℝ, Function.Injective roots ∧ ∀ i, c.eval (roots i) = 0

  let InComplexRegion (x : PhasePoint) : Prop :=
    x.1 ^ 2 - 4 * x.2.1 < 0

  let upperEigenvalue (x : PhasePoint) : ℂ :=
    ⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩

  let complexEval (c : Polynomial ℝ) (q : ℂ) : ℂ :=
    c.eval₂ (algebraMap ℝ ℂ) q

  let potential (c : Polynomial ℝ) (q : ℂ) : ℂ :=
    complexEval c q / q

  let zeroCovectorLevels (c : Polynomial ℝ) (q : ℂ) : Level :=
    let value := potential c q
    let g₁ := value.im / q.im
    (g₁, q.re * g₁ - value.re)

  let momentum (c : Polynomial ℝ) (x : PhasePoint) : Level :=
    let w := x.1
    let z := x.2.1
    let p₁ := x.2.2.1
    let p₂ := x.2.2.2
    let zeroLevels := zeroCovectorLevels c (upperEigenvalue x)
    ( (2 * p₁ * p₂ + w * p₂ ^ 2) / 2 + zeroLevels.1,
      (-(p₁ ^ 2) - 2 * w * p₁ * p₂ + (z - w ^ 2) * p₂ ^ 2) / 2 + zeroLevels.2 )

  let CriticalPoint (c : Polynomial ℝ) (x : PhasePoint) : Prop :=
    InComplexRegion x ∧
      ¬ Function.Surjective (fun dx : PhasePoint => (fderiv ℝ (momentum c) x) dx)

  let CriticalValue (c : Polynomial ℝ) (value : Level) : Prop :=
    ∃ x : PhasePoint, CriticalPoint c x ∧ momentum c x = value

  let remainingRoot (c : Polynomial ℝ) (w : ℝ) : ℝ :=
    2 * w - c.coeff 4

  let candidateZ (c : Polynomial ℝ) (w : ℝ) : ℝ :=
    (c.coeff 3 + 3 * w ^ 2 - 2 * c.coeff 4 * w) / 2

  let CriticalCandidate (c : Polynomial ℝ) (w : ℝ) : Prop :=
    let z := candidateZ c w
    w ^ 2 - 4 * z < 0 ∧ -(remainingRoot c w) * z ^ 2 = c.coeff 0

  let candidateLevels (c : Polynomial ℝ) (w : ℝ) : Level :=
    let z := candidateZ c w
    let r := remainingRoot c w
    (c.coeff 2 - 2 * w * z + r * (w ^ 2 + 2 * z),
      z ^ 2 - 2 * r * w * z - c.coeff 1)

  let separationPolynomial (c : Polynomial ℝ) (value : Level) : Polynomial ℝ :=
    Polynomial.C value.1 * Polynomial.X ^ 2 - Polynomial.C value.2 * Polynomial.X - c

  let HasMultipleNonrealRoot (P : Polynomial ℝ) : Prop :=
    ∃ q : ℂ, q.im ≠ 0 ∧ complexEval P q = 0 ∧ complexEval P.derivative q = 0

  ∀ c : Polynomial ℝ, Admissible c →
    (∀ (x : PhasePoint) (value : Level),
      (CriticalPoint c x ∧ momentum c x = value) ↔
        ∃ w : ℝ, CriticalCandidate c w ∧
          x = (w, candidateZ c w, 0, 0) ∧ value = candidateLevels c w) ∧
    (∀ value : Level,
      CriticalValue c value ↔ HasMultipleNonrealRoot (separationPolynomial c value))
