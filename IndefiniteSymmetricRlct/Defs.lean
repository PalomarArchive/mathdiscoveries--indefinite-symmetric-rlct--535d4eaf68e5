/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions (`IndefiniteSymmetricRlct.Defs`)

Indefinite symmetric matrix factorization map `F_{p,q}(U, V) = Uᵀ U - Vᵀ V`, Frobenius squared
loss `K_{p,q,M₀}(U, V) = ‖Uᵀ U - Vᵀ V - M₀‖_F²`, exact RLCT and global/local multiplicities,
two-sided Lebesgue sublevel volume scaling `HasVolumeScaling`, real symmetric inertia signatures,
and the scalar-output Bilinear MLP and fixed-sign quadratic neural network population losses.

Definitions in this file match `Challenge.lean` verbatim.
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory
open scoped Matrix

/-- Squared Frobenius norm of a real matrix: `∑ i, ∑ j, (A i j) ^ 2`. -/
def frobeniusSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

/-- Indefinite symmetric Gram factorization map `F_{p,q}(U, V) = Uᵀ U - Vᵀ V`. -/
def indefSymMap {p q N : ℕ}
    (U : Matrix (Fin p) (Fin N) ℝ) (V : Matrix (Fin q) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Uᵀ * U - Vᵀ * V

/-- Squared Frobenius loss `K_{p,q,M₀}(U, V) = ‖Uᵀ U - Vᵀ V - M₀‖_F²`. -/
def indefSymLoss {p q N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) : ℝ :=
  frobeniusSq (indefSymMap w.1 w.2 - M₀)

/-- Stacked parameter matrix `W = [U; V]` with row index `Fin p ⊕ Fin q` and column index `Fin N`. -/
def stackedMatrix {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin N) ℝ :=
  Sum.elim w.1 w.2

/-- Rank of the stacked parameter matrix `W = [U; V]`. -/
noncomputable def stackedRank {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) : ℕ :=
  (stackedMatrix w).rank

/-- Centered closed coordinate cube `[-R, R]^{p × N} × [-R, R]^{q × N}`. -/
def paramBox (p q N : ℕ) (R : ℝ) :
    Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :=
  {w | (∀ i j, |w.1 i j| ≤ R) ∧ (∀ i j, |w.2 i j| ≤ R)}

/-- Euclidean (Frobenius) distance between two parameter pairs `(U₁, V₁)` and `(U₂, V₂)`. -/
noncomputable def paramDist {p q N : ℕ}
    (w₁ w₂ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) : ℝ :=
  Real.sqrt (frobeniusSq (w₁.1 - w₂.1) + frobeniusSq (w₁.2 - w₂.2))

/-- Closed Euclidean (Frobenius) ball `B_ρ(W₀) = {W : ‖W - W₀‖_F ≤ ρ}`. -/
def paramFrobBall {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (ρ : ℝ) :
    Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :=
  {w | paramDist w W₀ ≤ ρ}

/-- Infimum Euclidean (Frobenius) distance from a zero `W₀` to the stratum of zeros of
strictly smaller stacked rank. -/
noncomputable def lowerRankDist {p q N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) : ℝ :=
  sInf {d : ℝ | ∃ w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
    indefSymMap w.1 w.2 = M₀ ∧ stackedRank w < stackedRank W₀ ∧ d = paramDist w W₀}

/-- Canonical entrywise Lebesgue measure on `Matrix (Fin m) (Fin n) ℝ`, obtained by transporting
product Lebesgue measure on `Fin m → Fin n → ℝ` along `Matrix.of`. -/
noncomputable def matrixVolume (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  Measure.map (Matrix.of : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) volume

/-- Canonical entrywise Lebesgue measure on parameter pairs
`Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ`. -/
noncomputable def paramVolume (p q N : ℕ) :
    Measure (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :=
  (matrixVolume p N).prod (matrixVolume q N)

/-- Exact Real Log Canonical Threshold (RLCT) `λ(p, q, N; r₊, r₋)` of `K_{p,q,M₀}` for a
real symmetric target `M₀` of inertia signature `(r₊, r₋)`. -/
noncomputable def indefSymRlct (p q N rPlus rMinus : ℕ) : ℝ :=
  let r := rPlus + rMinus
  let p' := p - rPlus
  let q' := q - rMinus
  let N' := N - r
  let pBar := max p' q'
  let qBar := min p' q'
  let k := min qBar N'
  ((r : ℝ) * (2 * (N : ℝ) - (r : ℝ) + 1) +
    ((k : ℝ) * (2 * (N' : ℝ) - (k : ℝ) + 1) +
      ((pBar : ℝ) - (k : ℝ)) * ((N' : ℝ) - (k : ℝ)))) / 4

/-- Global (box / minimal-rank) multiplicity `m_box(p, q, N; r₊, r₋)`: equals `2` when the
residual signature is balanced and non-overcomplete (`p' = q'` and `1 ≤ q' ≤ N'`), and `1`
otherwise. -/
def indefSymMultBox (p q N rPlus rMinus : ℕ) : ℕ :=
  let p' := p - rPlus
  let q' := q - rMinus
  let N' := N - (rPlus + rMinus)
  if p' = q' ∧ 1 ≤ q' ∧ q' ≤ N' then 2 else 1

/-- Pointwise local multiplicity `m_loc(p, q, N; r₊, r₋; rankW)` at a zero `W_*` of stacked rank
`rankW`: equals `2` iff `p' = q' ∈ [1, N']` and `rankW < r + q'`, and `1` otherwise. -/
def indefSymMultLoc (p q N rPlus rMinus rankW : ℕ) : ℕ :=
  let r := rPlus + rMinus
  let p' := p - rPlus
  let q' := q - rMinus
  let N' := N - r
  if p' = q' ∧ 1 ≤ q' ∧ q' ≤ N' ∧ rankW < r + q' then 2 else 1

/-- Two-sided sublevel volume scaling `μ {w ∈ W₀ | K w ≤ ε} ≍ ε^lam (-log ε)^(m - 1)`
as `ε → 0⁺`, with `1 ≤ m` and explicit finite positive `ENNReal` bounds. -/
def HasVolumeScaling {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (W₀ : Set E) (lam : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧
    ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ENNReal.ofReal (c₁ * ε ^ lam * (-Real.log ε) ^ (m - 1)) ≤
          μ {w ∈ W₀ | K w ≤ ε} ∧
        μ {w ∈ W₀ | K w ≤ ε} ≤
          ENNReal.ofReal (c₂ * ε ^ lam * (-Real.log ε) ^ (m - 1))

/-- Standard diagonal inertia matrix `diag(I_{r₊}, -I_{r₋}, 0_{N - r₊ - r₋})`. -/
def stdInertiaMatrix (N rPlus rMinus : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N =>
    if (i : ℕ) < rPlus then 1
    else if (i : ℕ) < rPlus + rMinus then -1
    else 0

/-- A real `N × N` matrix `M₀` has real inertia signature `(r₊, r₋)` when `r₊ + r₋ ≤ N` and
there exists an invertible real matrix `G` such that `Gᵀ M₀ G = stdInertiaMatrix N r₊ r₋`.
(This implies symmetry of `M₀`, and by Sylvester's law of inertia uniquely determines `(r₊, r₋)`.) -/
def HasRealInertiaSignature {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (rPlus rMinus : ℕ) : Prop :=
  rPlus + rMinus ≤ N ∧
    ∃ G : Matrix (Fin N) (Fin N) ℝ, IsUnit G.det ∧
      Gᵀ * M₀ * G = stdInertiaMatrix N rPlus rMinus

/-- Symmetric quadratic interaction matrix of a scalar-output Bilinear MLP:
`bilinearSymMap A B = (1 / 2) • (Aᵀ B + Bᵀ A)`. -/
noncomputable def bilinearSymMap {H N : ℕ}
    (A B : Matrix (Fin H) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Aᵀ * B + Bᵀ * A)

/-- Exact Gaussian population squared `L²` loss for a quadratic form with symmetric
discrepancy `Δ`: `2 ‖Δ‖_F² + (tr Δ)²`. -/
def gaussianQuadPopLoss {N : ℕ} (Δ : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  2 * frobeniusSq Δ + (Matrix.trace Δ) ^ 2

/-- Scalar-output Bilinear MLP Gaussian population squared `L²` loss at symmetric target `M₀`. -/
noncomputable def bilinearMLPLoss {H N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (w : Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ) : ℝ :=
  gaussianQuadPopLoss (bilinearSymMap w.1 w.2 - M₀)

/-- Fixed-sign quadratic neural network Gaussian population squared `L²` loss at target `M₀`. -/
def fixedSignQuadNNLoss {p q N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) : ℝ :=
  gaussianQuadPopLoss (indefSymMap w.1 w.2 - M₀)

end IndefiniteSymmetricRlct
