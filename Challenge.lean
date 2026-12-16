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
# Palomar Challenge: Exact RLCT, Multiplicity, Pointwise Rank-Stratum Classification, and Signature Phase Transitions of Indefinite Symmetric Matrix Factorization and Scalar-Output Bilinear MLPs

Definitions verbatim as in `IndefiniteSymmetricRlct/Defs.lean`; 14 compared declarations (12 main
results and 2 supporting propositions) matched by `Solution.lean` via `comparator.json`.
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

/-! ### Compared Declarations (14 total: 12 main results and 2 supporting propositions) -/

/-- C1 / Proposition 4 (Pure PSD Zero-Target Base Case, `q = 0`, `M₀ = 0`): for every `p ≥ 1`,
`N ≥ 1`, and `R > 0`, the pure PSD Gram loss `‖Uᵀ U‖_F²` on `[-R, R]^{p × N} × [-R, R]^{0 × N}`
scales with exact RLCT `p N / 4` and multiplicity `1`. -/
theorem zeroTarget_psd_base {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    HasVolumeScaling (paramVolume p 0 N)
      (indefSymLoss (p := p) (q := 0) (0 : Matrix (Fin N) (Fin N) ℝ))
      (paramBox p 0 N R) (((p : ℝ) * (N : ℝ)) / 4) 1 := by
  sorry

/-- C2 / Theorem 5 (Zero-Target Global RLCT and Multiplicity): for all `p, q, N` with
`p + q ≥ 1`, `N ≥ 1`, and every `R > 0`, `K_{p,q,0}` on `[-R, R]^{(p+q) × N}` has exact volume
scaling with RLCT `indefSymRlct p q N 0 0` and multiplicity `indefSymMultBox p q N 0 0`. -/
theorem zeroTarget_global_rlct {p q N : ℕ} (hpq : 1 ≤ p + q) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    HasVolumeScaling (paramVolume p q N)
      (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin N) (Fin N) ℝ))
      (paramBox p q N R) (indefSymRlct p q N 0 0) (indefSymMultBox p q N 0 0) := by
  sorry

/-- C3 / Theorem 6 (Rank Classification of the Zero Fiber): for `p + q ≥ 1`, `N ≥ 1`, and any
real symmetric target `M₀` of feasible real inertia `(r₊, r₋)` (`r₊ ≤ p`, `r₋ ≤ q`, `r₊ + r₋ ≤ N`),
every real zero `W_*` satisfies `r ≤ rank(W_*) ≤ r + k` where `r = r₊ + r₋` and `k = min (min (p - r₊) (q - r₋)) (N - r)`,
and conversely every integer `s ∈ {0, ..., k}` is attained by a zero of stacked rank `r + s`. -/
theorem nonzeroTarget_zero_rank_classification {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus) :
    (∀ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      indefSymMap W.1 W.2 = M₀ →
        rPlus + rMinus ≤ stackedRank W ∧
        stackedRank W ≤ rPlus + rMinus +
          min (min (p - rPlus) (q - rMinus)) (N - (rPlus + rMinus))) ∧
    (∀ s : ℕ, s ≤ min (min (p - rPlus) (q - rMinus)) (N - (rPlus + rMinus)) →
      ∃ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
        indefSymMap W.1 W.2 = M₀ ∧ stackedRank W = rPlus + rMinus + s) := by
  sorry

/-- C4 / Theorem 7 (Exact Pointwise Local RLCT, Rank-Stratum Multiplicity, and Radius Dichotomy):
for `p + q ≥ 1`, `N ≥ 1`, any real symmetric `M₀` of feasible real inertia `(r₊, r₋)` (`r₊ ≤ p`,
`r₋ ≤ q`, `r₊ + r₋ ≤ N`), and any real zero `W_*` of `K_{p,q,M₀}`, with `r = r₊ + r₋`, `q' = q - r₋`:
1. If `m_box = 1` or `rank(W_*) < r + q'`, then on `B_ρ(W_*)` for every `ρ > 0`, `K_{p,q,M₀}`
   scales with `(indefSymRlct p q N r₊ r₋, indefSymMultLoc p q N r₊ r₋ (stackedRank W_*))`.
2. If `m_box = 2` and `rank(W_*) = r + q'`, then `ρ₀ := lowerRankDist M₀ W_* > 0`,
   every `0 < ρ < ρ₀` gives scaling with multiplicity `1`, and every `ρ > ρ₀` gives scaling
   with multiplicity `2`. -/
theorem nonzeroTarget_local_rlct_stratum {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    {W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hZero : indefSymMap W₀.1 W₀.2 = M₀) :
    ((indefSymMultBox p q N rPlus rMinus = 1 ∨
        stackedRank W₀ < rPlus + rMinus + (q - rMinus)) →
      ∀ ρ : ℝ, 0 < ρ →
        HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall W₀ ρ)
          (indefSymRlct p q N rPlus rMinus)
          (indefSymMultLoc p q N rPlus rMinus (stackedRank W₀))) ∧
    ((indefSymMultBox p q N rPlus rMinus = 2 ∧
        stackedRank W₀ = rPlus + rMinus + (q - rMinus)) →
      0 < lowerRankDist M₀ W₀ ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < lowerRankDist M₀ W₀ →
        HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall W₀ ρ)
          (indefSymRlct p q N rPlus rMinus) 1) ∧
      (∀ ρ : ℝ, lowerRankDist M₀ W₀ < ρ →
        HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall W₀ ρ)
          (indefSymRlct p q N rPlus rMinus) 2)) := by
  sorry

/-- C5 / Theorem 8 (Global Compact Domain RLCT and Multiplicity): for `p + q ≥ 1`, `N ≥ 1`, real
symmetric `M₀` of feasible real inertia `(r₊, r₋)` (`r₊ ≤ p`, `r₋ ≤ q`, `r₊ + r₋ ≤ N`), and any compact `W₀`
containing an interior zero `W_*` with `m_box = 1` or `rank(W_*) < r + q'`, `K_{p,q,M₀}` on `W₀` scales with `(indefSymRlct p q N r₊ r₋, indefSymMultBox p q N r₊ r₋)`. -/
theorem nonzeroTarget_global_compact_rlct {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hInt : WStar ∈ interior W₀) (hZero : indefSymMap WStar.1 WStar.2 = M₀)
    (hRank : indefSymMultBox p q N rPlus rMinus = 1 ∨
      stackedRank WStar < rPlus + rMinus + (q - rMinus)) :
    HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) W₀
      (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus) := by
  sorry

/-- C6 / Corollary 9 (Centered Coordinate Cubes): for `p + q ≥ 1`, `N ≥ 1`, and a real symmetric target `M₀` of
feasible real inertia `(r₊, r₋)` (`r₊ ≤ p`, `r₋ ≤ q`, `r₊ + r₋ ≤ N`), if `R > 0` strictly exceeds `√|μ_i(M₀)|` for every
eigenvalue `μ_i` of `M₀`, then `K_{p,q,M₀}` on the centered cube `[-R, R]^{(p+q) × N}` scales with `(indefSymRlct p q N r₊ r₋, indefSymMultBox p q N r₊ r₋)`. -/
theorem nonzeroTarget_cube_rlct {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    (hM : M₀.IsHermitian) {R : ℝ} (hR : 0 < R)
    (hEig : ∀ i : Fin N, Real.sqrt |hM.eigenvalues i| < R) :
    HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramBox p q N R)
      (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus) := by
  sorry

/-- C7 / Theorem 10 (Pure Maximal-Rank Compact Domain): for `p + q ≥ 1`, `N ≥ 1`, and real symmetric `M₀` of
feasible real inertia `(r₊, r₋)` (`r₊ ≤ p`, `r₋ ≤ q`, `r₊ + r₋ ≤ N`), if `m_box = 2`, `W₀` is compact with an interior zero,
and every zero in `W₀` (including the boundary) has maximal stacked rank `r + q'`, then `K_{p,q,M₀}` on `W₀` scales with `(indefSymRlct p q N r₊ r₋, 1)`. -/
theorem nonzeroTarget_maximalRank_compact_rlct {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    (hBox : indefSymMultBox p q N rPlus rMinus = 2)
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hInt : WStar ∈ interior W₀) (hZero : indefSymMap WStar.1 WStar.2 = M₀)
    (hMax : ∀ W ∈ W₀, indefSymMap W.1 W.2 = M₀ →
      stackedRank W = rPlus + rMinus + (q - rMinus)) :
    HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) W₀
      (indefSymRlct p q N rPlus rMinus) 1 := by
  sorry

/-- C8 / Proposition 12 (Exact Gaussian Population Squared `L²` Loss Identity and Constant-Multiple Equivalence):
for every symmetric matrix `Δ ∈ ℝ^{N × N}` and standard Gaussian `x ~ N(0, I_N)`,
`E[(xᵀ Δ x)²] = 2 ‖Δ‖_F² + (tr Δ)²`, satisfying `2 ‖Δ‖_F² ≤ E[(xᵀ Δ x)²] ≤ (2 + N) ‖Δ‖_F²`. -/
theorem gaussianQuadPopLoss_eq_integral {N : ℕ} {Δ : Matrix (Fin N) (Fin N) ℝ}
    (hSym : Δᵀ = Δ) :
    (∫ x : Fin N → ℝ, (dotProduct x (Δ.mulVec x)) ^ 2
        ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)) =
      gaussianQuadPopLoss Δ ∧
    2 * frobeniusSq Δ ≤ gaussianQuadPopLoss Δ ∧
    gaussianQuadPopLoss Δ ≤ (2 + (N : ℝ)) * frobeniusSq Δ := by
  sorry

/-- C9 / Corollary 13 (Pure PSD Gram Factorization): for `p ≥ 1`, `N ≥ 1`, `r₊ ≤ p`, a real PSD
target `M₀` of feasible real inertia `(r₊, 0)` (`r₊ ≤ N`), and any compact `W₀ ⊆ ℝ^{p × N}` containing an interior zero
`U_*` (`U_*ᵀ U_* = M₀`), the loss `‖Uᵀ U - M₀‖_F²` scales with RLCT
`(r₊(2N - r₊ + 1) + (p - r₊)(N - r₊)) / 4` and multiplicity `1`. -/
theorem psdGram_exact_rlct {p N rPlus : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) (hrp : rPlus ≤ p)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus 0)
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {UStar : Matrix (Fin p) (Fin N) ℝ} (hInt : UStar ∈ interior W₀)
    (hZero : UStarᵀ * UStar = M₀) :
    HasVolumeScaling (matrixVolume p N)
      (fun U : Matrix (Fin p) (Fin N) ℝ => frobeniusSq (Uᵀ * U - M₀)) W₀
      (((rPlus : ℝ) * (2 * (N : ℝ) - (rPlus : ℝ) + 1) +
        ((p : ℝ) - (rPlus : ℝ)) * ((N : ℝ) - (rPlus : ℝ))) / 4) 1 := by
  sorry

/-- C10 / Corollary 14 (Scalar-Output Bilinear MLP Exact RLCT and Local Multiplicity Drop): for `H ≥ 1`,
`N ≥ 1`, bias-free with fixed unit readout, under the standard Gaussian (`x ~ N(0, I_N)`) squared `L²` loss:
1. At `M₀ = 0`, on any compact `W₀` containing `(0, 0)` in its interior, `bilinearMLPLoss 0`
   scales with `(H(2N - H + 1)/4, 2)` when `H ≤ N` and `(N(N + 1)/4, 1)` when `N < H`.
2. When `H ≤ N`, at any zero `(A_*, B_*)` of `bilinearSymMap` whose reparameterized matrix
   `((1/2)(A_* + B_*), (1/2)(A_* - B_*))` has rank `H`, there exists `ρ₀ > 0` such that on
   every Frobenius ball `B_ρ(A_*, B_*)` with `0 < ρ < ρ₀`, `bilinearMLPLoss 0` scales with
   `(H(2N - H + 1)/4, 1)`. -/
theorem bilinearMLP_exact_rlct {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    (∀ W₀ : Set (Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ),
      IsCompact W₀ → ((0 : Matrix (Fin H) (Fin N) ℝ), (0 : Matrix (Fin H) (Fin N) ℝ)) ∈ interior W₀ →
      (H ≤ N → HasVolumeScaling (paramVolume H H N)
        (bilinearMLPLoss (0 : Matrix (Fin N) (Fin N) ℝ)) W₀
        (((H : ℝ) * (2 * (N : ℝ) - (H : ℝ) + 1)) / 4) 2) ∧
      (N < H → HasVolumeScaling (paramVolume H H N)
        (bilinearMLPLoss (0 : Matrix (Fin N) (Fin N) ℝ)) W₀
        (((N : ℝ) * ((N : ℝ) + 1)) / 4) 1)) ∧
    (H ≤ N →
      ∀ WStar : Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ,
        bilinearSymMap WStar.1 WStar.2 = 0 →
        stackedRank ((1 / 2 : ℝ) • (WStar.1 + WStar.2), (1 / 2 : ℝ) • (WStar.1 - WStar.2)) = H →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
          HasVolumeScaling (paramVolume H H N)
            (bilinearMLPLoss (0 : Matrix (Fin N) (Fin N) ℝ))
            (paramFrobBall WStar ρ) (((H : ℝ) * (2 * (N : ℝ) - (H : ℝ) + 1)) / 4) 1) := by
  sorry

/-- C11 / Corollary 15 (Fixed-Sign Quadratic Neural Network): under the standard Gaussian (`x ~ N(0, I_N)`)
population squared `L²` loss `fixedSignQuadNNLoss M₀`, for `p + q ≥ 1`, `N ≥ 1`, and any real symmetric target `M₀` of
feasible real inertia `(r₊, r₋)` (`r₊ ≤ p`, `r₋ ≤ q`, `r₊ + r₋ ≤ N`), every compact `W₀` satisfying the C5 / Theorem 8 hypothesis scales with
`(indefSymRlct p q N r₊ r₋, indefSymMultBox p q N r₊ r₋)`, and at every zero `W_*` there exists
`ρ₀ > 0` such that every `B_ρ(W_*)` (`0 < ρ < ρ₀`) scales with
`(indefSymRlct p q N r₊ r₋, indefSymMultLoc p q N r₊ r₋ (stackedRank W_*))`. -/
theorem fixedSignQuadNN_exact_rlct {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus) :
    (∀ W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ),
      IsCompact W₀ →
      ∀ WStar ∈ interior W₀, indefSymMap WStar.1 WStar.2 = M₀ →
      (indefSymMultBox p q N rPlus rMinus = 1 ∨
        stackedRank WStar < rPlus + rMinus + (q - rMinus)) →
      HasVolumeScaling (paramVolume p q N) (fixedSignQuadNNLoss M₀) W₀
        (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus)) ∧
    (∀ WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      indefSymMap WStar.1 WStar.2 = M₀ →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        HasVolumeScaling (paramVolume p q N) (fixedSignQuadNNLoss M₀) (paramFrobBall WStar ρ)
          (indefSymRlct p q N rPlus rMinus)
          (indefSymMultLoc p q N rPlus rMinus (stackedRank WStar))) := by
  sorry

/-- C12 / Corollary 16 (Exact Real-vs-Half-SymDim Equality Wall and Unbounded Separation Ratios):
1. Exact identity: `4 * λ(p, q, N; 0, 0) - N(N + 1)` equals `(N - min p q)(max p q - N - 1)`
   when `min p q ≤ N`, and `0` when `min p q > N`.
2. Strict excess: `λ(p, q, N; 0, 0) > N(N + 1) / 4 ↔ min p q < N ∧ N + 2 ≤ max p q`.
3. For fixed `N ≥ 1` and total width `H_tot ≥ 2N`, the splits `(H_tot, 0)` and `(H_tot - N, N)`
   (and `(H_tot - 1, 1)` for `N ≥ 2`) achieve exact ratios `H_tot / (N + 1)` and
   `(H_tot(N - 1) + 2) / (N(N + 1))` against `λ(H_tot - N, N, N; 0, 0) = N(N + 1) / 4`, which
   exceed every real bound as `H_tot → ∞`. -/
theorem real_gt_half_symDim_iff :
    (∀ p q N : ℕ,
      4 * indefSymRlct p q N 0 0 - (N : ℝ) * ((N : ℝ) + 1) =
        if min p q ≤ N then
          ((N : ℝ) - (min p q : ℝ)) * ((max p q : ℝ) - (N : ℝ) - 1)
        else 0) ∧
    (∀ p q N : ℕ,
      ((N : ℝ) * ((N : ℝ) + 1)) / 4 < indefSymRlct p q N 0 0 ↔
        min p q < N ∧ N + 2 ≤ max p q) ∧
    (∀ N H_tot : ℕ, 1 ≤ N → 2 * N ≤ H_tot →
      indefSymRlct (H_tot - N) N N 0 0 = ((N : ℝ) * ((N : ℝ) + 1)) / 4 ∧
      indefSymRlct H_tot 0 N 0 0 / indefSymRlct (H_tot - N) N N 0 0 =
        (H_tot : ℝ) / ((N : ℝ) + 1) ∧
      (2 ≤ N →
        indefSymRlct (H_tot - 1) 1 N 0 0 / indefSymRlct (H_tot - N) N N 0 0 =
          ((H_tot : ℝ) * ((N : ℝ) - 1) + 2) / ((N : ℝ) * ((N : ℝ) + 1)))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ B : ℝ, ∃ H_tot : ℕ, 2 * N ≤ H_tot ∧
      B < indefSymRlct H_tot 0 N 0 0 / indefSymRlct (H_tot - N) N N 0 0 ∧
      (2 ≤ N →
        B < indefSymRlct (H_tot - 1) 1 N 0 0 / indefSymRlct (H_tot - N) N N 0 0)) := by
  sorry

/-- C13 / Corollary 17 (Strict Parameter Non-Monotonicity Under Adding a Negative Neuron):
at `M₀ = 0`, for all `p ≥ N + 2` and `q < N`, adding one negative row changes the RLCT by
`(N + 1 - p) / 4 < 0`, a strict decrease; moreover, for every `N ≥ 1`, the nested model chain
`(N + 1, 0) → (N + 2, 0) → (N + 2, 1)` strictly increases then strictly decreases the RLCT. -/
theorem negative_neuron_strict_decrease :
    (∀ p q N : ℕ, N + 2 ≤ p → q < N →
      indefSymRlct p (q + 1) N 0 0 - indefSymRlct p q N 0 0 =
        ((N : ℝ) + 1 - (p : ℝ)) / 4 ∧
      indefSymRlct p (q + 1) N 0 0 < indefSymRlct p q N 0 0) ∧
    (∀ N : ℕ, 1 ≤ N →
      indefSymRlct (N + 1) 0 N 0 0 < indefSymRlct (N + 2) 0 N 0 0 ∧
      indefSymRlct (N + 2) 1 N 0 0 < indefSymRlct (N + 2) 0 N 0 0) := by
  sorry

/-- C14 / Corollary 18 (Target-Signature Splitting at Fixed Architecture and Fixed Target Rank):
explicit diagonal target pairs realized with proved `HasVolumeScaling` on `paramBox _ _ _ 2`:
1. `(2, 2, 3)`, rank `2`: `(1, 1) ↦ (3, 2)` vs `(2, 0) ↦ (3, 1)` (multiplicity split).
2. `(3, 3, 4)`, rank `3`: `(2, 1) ↦ (5, 1)` vs `(3, 0) ↦ (21 / 4, 1)` (RLCT split).
3. `(3, 1, 2)`, rank `1`: `(1, 0) ↦ (3 / 2, 1)` vs `(0, 1) ↦ (7 / 4, 1)` (sign-flip split). -/
theorem target_signature_splitting_witnesses :
    (indefSymRlct 2 2 3 1 1 = 3 ∧ indefSymMultBox 2 2 3 1 1 = 2 ∧
     indefSymRlct 2 2 3 2 0 = 3 ∧ indefSymMultBox 2 2 3 2 0 = 1 ∧
     HasVolumeScaling (paramVolume 2 2 3)
       (indefSymLoss (p := 2) (q := 2) (stdInertiaMatrix 3 1 1))
       (paramBox 2 2 3 2) 3 2 ∧
     HasVolumeScaling (paramVolume 2 2 3)
       (indefSymLoss (p := 2) (q := 2) (stdInertiaMatrix 3 2 0))
       (paramBox 2 2 3 2) 3 1) ∧
    (indefSymRlct 3 3 4 2 1 = 5 ∧ indefSymMultBox 3 3 4 2 1 = 1 ∧
     indefSymRlct 3 3 4 3 0 = 21 / 4 ∧ indefSymMultBox 3 3 4 3 0 = 1 ∧
     HasVolumeScaling (paramVolume 3 3 4)
       (indefSymLoss (p := 3) (q := 3) (stdInertiaMatrix 4 2 1))
       (paramBox 3 3 4 2) 5 1 ∧
     HasVolumeScaling (paramVolume 3 3 4)
       (indefSymLoss (p := 3) (q := 3) (stdInertiaMatrix 4 3 0))
       (paramBox 3 3 4 2) (21 / 4) 1) ∧
    (indefSymRlct 3 1 2 1 0 = 3 / 2 ∧ indefSymMultBox 3 1 2 1 0 = 1 ∧
     indefSymRlct 3 1 2 0 1 = 7 / 4 ∧ indefSymMultBox 3 1 2 0 1 = 1 ∧
     HasVolumeScaling (paramVolume 3 1 2)
       (indefSymLoss (p := 3) (q := 1) (stdInertiaMatrix 2 1 0))
       (paramBox 3 1 2 2) (3 / 2) 1 ∧
     HasVolumeScaling (paramVolume 3 1 2)
       (indefSymLoss (p := 3) (q := 1) (stdInertiaMatrix 2 0 1))
       (paramBox 3 1 2 2) (7 / 4) 1) := by
  sorry

end IndefiniteSymmetricRlct
