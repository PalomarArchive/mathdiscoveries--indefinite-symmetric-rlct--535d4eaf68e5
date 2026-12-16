/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Ball/Shell Volume Estimates, 1D Radial Integrals, and Scaling Toolkit

Provides:
- Basic squared Euclidean norm (`vecNormSq`) and Frobenius norm (`frobeniusSq`) inequalities.
- Exact Lebesgue volumes of balls, shifted/scaled balls, and spherical shells on `Fin q → ℝ`.
- Mean-value two-sided shell volume bounds on `[A, B]` (`0 < A ≤ B`) uniformly for all `q ≥ 1`.
- 1D radial `lintegral` dichotomy for `α = 0` (`m = 1 → 2`) vs `α ≥ 1` (preserving `m`).
- Reusable `HasVolumeLower`, `HasVolumeUpper`, and `HasVolumeScaling` transfer lemmas.
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory Set Filter
open scoped Matrix ENNReal

/-! ### 1. Squared Euclidean norm and Frobenius norm helpers -/

/-- Squared Euclidean norm `∑ i, (v i) ^ 2` on `Fin q → ℝ`. -/
def vecNormSq {q : ℕ} (v : Fin q → ℝ) : ℝ :=
  ∑ i : Fin q, (v i) ^ 2

lemma vecNormSq_nonneg {q : ℕ} (v : Fin q → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
lemma vecNormSq_zero {q : ℕ} : vecNormSq (0 : Fin q → ℝ) = 0 := by
  simp [vecNormSq]

lemma vecNormSq_neg {q : ℕ} (v : Fin q → ℝ) : vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]

lemma vecNormSq_smul {q : ℕ} (c : ℝ) (v : Fin q → ℝ) :
    vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma vecNormSq_eq_dotProduct {q : ℕ} (v : Fin q → ℝ) :
    vecNormSq v = dotProduct v v := by
  simp [vecNormSq, dotProduct, sq]

lemma vecNormSq_eq_zero {q : ℕ} {v : Fin q → ℝ} : vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 = 0 := by
      have hle : (v i) ^ 2 ≤ vecNormSq v :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      linarith [sq_nonneg (v i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; simp

lemma sq_apply_le_vecNormSq {q : ℕ} (v : Fin q → ℝ) (i : Fin q) :
    (v i) ^ 2 ≤ vecNormSq v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

lemma abs_apply_le_sqrt_vecNormSq {q : ℕ} (v : Fin q → ℝ) (i : Fin q) :
    |v i| ≤ Real.sqrt (vecNormSq v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_apply_le_vecNormSq v i)

lemma dotProduct_sq_le_vecNormSq_mul {q : ℕ} (u v : Fin q → ℝ) :
    (dotProduct u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  simpa [dotProduct, vecNormSq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) u v

lemma abs_dotProduct_le_sqrt_vecNormSq {q : ℕ} (u v : Fin q → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt (dotProduct_sq_le_vecNormSq_mul u v)

lemma sqrt_vecNormSq_add_le {q : ℕ} (u v : Fin q → ℝ) :
    Real.sqrt (vecNormSq (u + v)) ≤ Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v) := by
  have hsq : vecNormSq (u + v) ≤ (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 := by
    have hexp : vecNormSq (u + v) = vecNormSq u + 2 * dotProduct u v + vecNormSq v := by
      simp only [vecNormSq, dotProduct, Pi.add_apply, add_sq, Finset.sum_add_distrib,
        Finset.mul_sum]
      ring_nf
    have hcs : dotProduct u v ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) :=
      (le_abs_self _).trans (abs_dotProduct_le_sqrt_vecNormSq u v)
    have h1 : (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
        vecNormSq u + 2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) + vecNormSq v := by
      rw [add_sq, Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg v)]
      ring
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

lemma sqrt_vecNormSq_sub_le {q : ℕ} (u v : Fin q → ℝ) :
    Real.sqrt (vecNormSq (u - v)) ≤ Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v) := by
  rw [sub_eq_add_neg]
  simpa [vecNormSq_neg] using sqrt_vecNormSq_add_le u (-v)

lemma abs_sqrt_vecNormSq_sub_le {q : ℕ} (u v : Fin q → ℝ) :
    |Real.sqrt (vecNormSq u) - Real.sqrt (vecNormSq v)| ≤ Real.sqrt (vecNormSq (u - v)) := by
  rw [abs_le]
  constructor
  · have h := sqrt_vecNormSq_add_le (u - v) v
    rw [sub_add_cancel] at h
    have h' : Real.sqrt (vecNormSq v) ≤
        Real.sqrt (vecNormSq (v - u)) + Real.sqrt (vecNormSq u) := by
      have := sqrt_vecNormSq_add_le (v - u) u
      rwa [sub_add_cancel] at this
    have hsym : vecNormSq (v - u) = vecNormSq (u - v) := by
      rw [← vecNormSq_neg, neg_sub]
    rw [hsym] at h'
    linarith
  · have h := sqrt_vecNormSq_add_le (u - v) v
    rw [sub_add_cancel] at h
    linarith

lemma vecNormSq_add_le_two_mul {q : ℕ} (u v : Fin q → ℝ) :
    vecNormSq (u + v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have h := sqrt_vecNormSq_add_le u v
  have h1 : vecNormSq (u + v) ≤ (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 := by
    calc vecNormSq (u + v) = (Real.sqrt (vecNormSq (u + v))) ^ 2 :=
          (Real.sq_sqrt (vecNormSq_nonneg _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have h2 : (Real.sqrt (vecNormSq u) - Real.sqrt (vecNormSq v)) ^ 2 ≥ 0 := sq_nonneg _
  have h3 : (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 +
      (Real.sqrt (vecNormSq u) - Real.sqrt (vecNormSq v)) ^ 2 =
      2 * vecNormSq u + 2 * vecNormSq v := by
    rw [add_sq, sub_sq, Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg v)]
    ring
  linarith

lemma norm_toLp_sq_eq_vecNormSq {q : ℕ} (v : Fin q → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = vecNormSq v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecNormSq, Real.norm_eq_abs, sq_abs]

lemma frobeniusSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
lemma frobeniusSq_zero {m n : ℕ} : frobeniusSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobeniusSq]

lemma frobeniusSq_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq (-A) = frobeniusSq A := by
  simp [frobeniusSq]

lemma frobeniusSq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq Aᵀ = frobeniusSq A := by
  simp only [frobeniusSq, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma frobeniusSq_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq (c • A) = c ^ 2 * frobeniusSq A := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma frobeniusSq_eq_sum_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq A = ∑ i : Fin m, vecNormSq (A i) := rfl

lemma frobeniusSq_eq_sum_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq A = ∑ j : Fin n, vecNormSq (fun i => A i j) := by
  rw [frobeniusSq, Finset.sum_comm]
  rfl

lemma frobeniusSq_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    frobeniusSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : vecNormSq (A i) = 0 := by
      have hle : vecNormSq (A i) ≤ frobeniusSq A :=
        Finset.single_le_sum (fun r _ => vecNormSq_nonneg (A r)) (Finset.mem_univ i)
      linarith [vecNormSq_nonneg (A i)]
    exact congr_fun (vecNormSq_eq_zero.mp hi) j
  · rintro rfl; simp

lemma sq_entry_le_frobeniusSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (A i j) ^ 2 ≤ frobeniusSq A :=
  (sq_apply_le_vecNormSq (A i) j).trans
    (Finset.single_le_sum (fun r _ => vecNormSq_nonneg (A r)) (Finset.mem_univ i))

lemma sqrt_frobeniusSq_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobeniusSq (A + B)) ≤ Real.sqrt (frobeniusSq A) + Real.sqrt (frobeniusSq B) := by
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let a : Fin (m * n) → ℝ := fun k => A (e.symm k).1 (e.symm k).2
  let b : Fin (m * n) → ℝ := fun k => B (e.symm k).1 (e.symm k).2
  have hfa : frobeniusSq A = vecNormSq a := by
    rw [frobeniusSq, ← Finset.sum_product', Finset.univ_product_univ]
    exact Fintype.sum_equiv e (fun p : Fin m × Fin n => (A p.1 p.2) ^ 2)
      (fun k => (a k) ^ 2) fun p => by simp [a]
  have hfb : frobeniusSq B = vecNormSq b := by
    rw [frobeniusSq, ← Finset.sum_product', Finset.univ_product_univ]
    exact Fintype.sum_equiv e (fun p : Fin m × Fin n => (B p.1 p.2) ^ 2)
      (fun k => (b k) ^ 2) fun p => by simp [b]
  have hfab : frobeniusSq (A + B) = vecNormSq (a + b) := by
    rw [frobeniusSq, ← Finset.sum_product', Finset.univ_product_univ]
    exact Fintype.sum_equiv e (fun p : Fin m × Fin n => ((A + B) p.1 p.2) ^ 2)
      (fun k => ((a + b) k) ^ 2) fun p => by simp [a, b]
  rw [hfa, hfb, hfab]
  exact sqrt_vecNormSq_add_le a b

lemma sqrt_frobeniusSq_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobeniusSq (A - B)) ≤ Real.sqrt (frobeniusSq A) + Real.sqrt (frobeniusSq B) := by
  rw [sub_eq_add_neg]
  simpa [frobeniusSq_neg] using sqrt_frobeniusSq_add_le A (-B)

lemma frobeniusSq_vecMulVec {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobeniusSq (Matrix.vecMulVec u v) = vecNormSq u * vecNormSq v := by
  simp only [frobeniusSq, vecNormSq, Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum,
    ← Finset.sum_mul]

lemma frobeniusSq_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    frobeniusSq (A * B) ≤ frobeniusSq A * frobeniusSq B := by
  calc frobeniusSq (A * B)
      = ∑ i : Fin m, ∑ j : Fin n, (dotProduct (A i) (fun r => B r j)) ^ 2 := by
        simp [frobeniusSq, Matrix.mul_apply, dotProduct]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, vecNormSq (A i) * vecNormSq (fun r => B r j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact dotProduct_sq_le_vecNormSq_mul _ _
    _ = (∑ i : Fin m, vecNormSq (A i)) * (∑ j : Fin n, vecNormSq (fun r => B r j)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = frobeniusSq A * frobeniusSq B := by
        rw [frobeniusSq_eq_sum_rows, frobeniusSq_eq_sum_cols]

lemma vecNormSq_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecNormSq (A.mulVec v) ≤ frobeniusSq A * vecNormSq v := by
  calc vecNormSq (A.mulVec v)
      = ∑ i : Fin m, (dotProduct (A i) v) ^ 2 := by simp [vecNormSq, Matrix.mulVec]
    _ ≤ ∑ i : Fin m, vecNormSq (A i) * vecNormSq v :=
        Finset.sum_le_sum fun i _ => dotProduct_sq_le_vecNormSq_mul _ _
    _ = frobeniusSq A * vecNormSq v := by rw [← Finset.sum_mul, frobeniusSq_eq_sum_rows]

lemma frobeniusSq_vecMulVec_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤
      (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) := by
  have hdecomp : Matrix.vecMulVec x x - Matrix.vecMulVec y y =
      Matrix.vecMulVec x (x - y) + Matrix.vecMulVec (x - y) y := by
    ext i j
    simp [Matrix.vecMulVec_apply]
    ring
  rw [hdecomp]
  calc Real.sqrt (frobeniusSq (Matrix.vecMulVec x (x - y) + Matrix.vecMulVec (x - y) y))
      ≤ Real.sqrt (frobeniusSq (Matrix.vecMulVec x (x - y))) +
        Real.sqrt (frobeniusSq (Matrix.vecMulVec (x - y) y)) :=
        sqrt_frobeniusSq_add_le _ _
    _ = Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq (x - y)) +
        Real.sqrt (vecNormSq (x - y)) * Real.sqrt (vecNormSq y) := by
        rw [frobeniusSq_vecMulVec, frobeniusSq_vecMulVec,
          Real.sqrt_mul (vecNormSq_nonneg _), Real.sqrt_mul (vecNormSq_nonneg _)]
    _ = (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) := by
        ring

/-! ### 2. Exact Euclidean ball and shell volumes on `Fin q → ℝ` -/

/-- Real volume of the unit Euclidean ball in `ℝ^q`: `π^{q/2} / Γ(q/2 + 1)`.
Equals `1` when `q = 0` and is strictly positive for all `q : ℕ`. -/
noncomputable def unitBallVolReal (q : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ q / Real.Gamma ((q : ℝ) / 2 + 1)

lemma unitBallVolReal_pos (q : ℕ) : 0 < unitBallVolReal q := by
  unfold unitBallVolReal
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) q)
    (Real.Gamma_pos_of_pos (by positivity))

lemma unitBallVolReal_zero : unitBallVolReal 0 = 1 := by
  simp [unitBallVolReal]

lemma volume_vecNormSq_le (q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume {v : Fin q → ℝ | vecNormSq v ≤ r ^ 2} =
      ENNReal.ofReal (r ^ q * unitBallVolReal q) := by
  cases q with
  | zero =>
    have huniv : {v : Fin 0 → ℝ | vecNormSq v ≤ r ^ 2} = Set.univ := by
      ext v; simp [vecNormSq, sq_nonneg r]
    rw [huniv, pow_zero, one_mul, unitBallVolReal_zero, ENNReal.ofReal_one]
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  | succ k =>
    have hpre : {v : Fin (k + 1) → ℝ | vecNormSq v ≤ r ^ 2} =
        (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) r := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro h
        have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ r ^ 2 := by
          rwa [norm_toLp_sq_eq_vecNormSq]
        nlinarith [norm_nonneg (WithLp.toLp 2 v)]
      · intro h
        rw [← norm_toLp_sq_eq_vecNormSq]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hpre, (PiLp.volume_preserving_toLp (Fin (k + 1))).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr _), unitBallVolReal]

lemma volume_vecNormSq_lt {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    volume {v : Fin q → ℝ | vecNormSq v < r ^ 2} =
      ENNReal.ofReal (r ^ q * unitBallVolReal q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hpre : {v : Fin (k + 1) → ℝ | vecNormSq v < r ^ 2} =
      (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      have hsq : ‖WithLp.toLp 2 v‖ ^ 2 < r ^ 2 := by
        rwa [norm_toLp_sq_eq_vecNormSq]
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    · intro h
      rw [← norm_toLp_sq_eq_vecNormSq]
      exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
  rw [hpre, (PiLp.volume_preserving_toLp (Fin (k + 1))).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr _), unitBallVolReal]

lemma volume_vecNormSq_shifted_le (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (y : Fin n → ℝ) :
    volume {x : Fin n → ℝ | vecNormSq (a • x - y) ≤ t ^ 2} =
      ENNReal.ofReal ((t / a) ^ n * unitBallVolReal n) := by
  have hset : {x : Fin n → ℝ | vecNormSq (a • x - y) ≤ t ^ 2} =
      (fun x : Fin n → ℝ => x + (-(a⁻¹ • y))) ⁻¹'
        {z : Fin n → ℝ | vecNormSq z ≤ (t / a) ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h1 : a • (x + -(a⁻¹ • y)) = a • x - y := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [ha.ne']
      ring
    have h2 : vecNormSq (a • x - y) = a ^ 2 * vecNormSq (x + -(a⁻¹ • y)) := by
      rw [← h1, vecNormSq_smul]
    rw [h2, div_pow]
    constructor
    · intro h
      exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith)
    · intro h
      have := (le_div_iff₀ (sq_pos_of_pos ha)).mp h
      linarith
  rw [hset, measure_preimage_add_right, volume_vecNormSq_le n (div_nonneg ht ha.le)]

lemma volume_vecNormSq_shell {q : ℕ} (hq : 1 ≤ q) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    volume {v : Fin q → ℝ | s₁ ≤ vecNormSq v ∧ vecNormSq v ≤ s₂} =
      ENNReal.ofReal ((s₂ ^ ((q : ℝ) / 2) - s₁ ^ ((q : ℝ) / 2)) * unitBallVolReal q) := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans hs
  have hdiff : {v : Fin q → ℝ | s₁ ≤ vecNormSq v ∧ vecNormSq v ≤ s₂} =
      {v : Fin q → ℝ | vecNormSq v ≤ (Real.sqrt s₂) ^ 2} \
      {v : Fin q → ℝ | vecNormSq v < (Real.sqrt s₁) ^ 2} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Real.sq_sqrt hs₂, Real.sq_sqrt hs₁, not_lt]
    tauto
  have hsub : {v : Fin q → ℝ | vecNormSq v < (Real.sqrt s₁) ^ 2} ⊆
      {v : Fin q → ℝ | vecNormSq v ≤ (Real.sqrt s₂) ^ 2} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Real.sq_sqrt hs₁, Real.sq_sqrt hs₂] at hv ⊢
    linarith
  have hmeas : MeasurableSet {v : Fin q → ℝ | vecNormSq v < (Real.sqrt s₁) ^ 2} := by
    have hcont : Continuous (vecNormSq (q := q)) := by
      unfold vecNormSq
      fun_prop
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hfin : volume {v : Fin q → ℝ | vecNormSq v < (Real.sqrt s₁) ^ 2} ≠ ⊤ := by
    rw [volume_vecNormSq_lt hq (Real.sqrt_nonneg s₁)]
    exact ENNReal.ofReal_ne_top
  rw [hdiff, measure_sdiff hsub hmeas.nullMeasurableSet hfin,
    volume_vecNormSq_le q (Real.sqrt_nonneg s₂), volume_vecNormSq_lt hq (Real.sqrt_nonneg s₁),
    ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (Real.sqrt_nonneg s₁) q) (unitBallVolReal_pos q).le)]
  have hpow : ∀ s : ℝ, 0 ≤ s → (Real.sqrt s) ^ q = s ^ ((q : ℝ) / 2) := by
    intro s hs0
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    ring_nf
  rw [hpow s₂ hs₂, hpow s₁ hs₁, ← sub_mul]

lemma shell_rpow_bounds {q : ℕ} (hq : 1 ≤ q) {A B s₁ s₂ : ℝ}
    (hA : 0 < A) (hs₁ : A ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ B) :
    ((q : ℝ) / 2) * min (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) * (s₂ - s₁) ≤
      s₂ ^ ((q : ℝ) / 2) - s₁ ^ ((q : ℝ) / 2) ∧
    s₂ ^ ((q : ℝ) / 2) - s₁ ^ ((q : ℝ) / 2) ≤
      ((q : ℝ) / 2) * max (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) * (s₂ - s₁) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  · have hfc : ContinuousOn (fun x : ℝ => x ^ ((q : ℝ) / 2)) (Set.Icc s₁ s₂) := by
      intro x hx
      refine (Real.continuousAt_rpow_const x ((q : ℝ) / 2) (Or.inl ?_)).continuousWithinAt
      linarith [hx.1]
    have hfd : ∀ x ∈ Set.Ioo s₁ s₂,
        HasDerivAt (fun x : ℝ => x ^ ((q : ℝ) / 2))
          (((q : ℝ) / 2) * x ^ ((q : ℝ) / 2 - 1)) x := by
      intro x hx
      exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ ((q : ℝ) / 2))
      (fun x => ((q : ℝ) / 2) * x ^ ((q : ℝ) / 2 - 1)) hlt hfc hfd
    have hcA : A ≤ c := hs₁.trans hc.1.le
    have hcB : c ≤ B := hc.2.le.trans hs₂
    have hcpos : 0 < c := hA.trans_le hcA
    have hBpos : 0 < B := hA.trans_le (hcA.trans hcB)
    have hmono : min (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) ≤ c ^ ((q : ℝ) / 2 - 1) ∧
        c ^ ((q : ℝ) / 2 - 1) ≤ max (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) := by
      rcases le_total 0 ((q : ℝ) / 2 - 1) with hexp | hexp
      · constructor
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hA.le hcA hexp)
        · exact (Real.rpow_le_rpow hcpos.le hcB hexp).trans (le_max_right _ _)
      · constructor
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hcpos hcB hexp)
        · exact (Real.rpow_le_rpow_of_nonpos hA hcA hexp).trans (le_max_left _ _)
    have hdiff : s₂ ^ ((q : ℝ) / 2) - s₁ ^ ((q : ℝ) / 2) =
        ((q : ℝ) / 2) * c ^ ((q : ℝ) / 2 - 1) * (s₂ - s₁) := by
      have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope, div_mul_cancel₀ _ hne]
    have hqpos : 0 ≤ (q : ℝ) / 2 := by positivity
    have hdpos : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono.1 hqpos) hdpos,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono.2 hqpos) hdpos⟩

lemma volume_vecNormSq_shell_bounds {q : ℕ} (hq : 1 ≤ q) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ s₁ s₂ : ℝ, A ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ B →
        ENNReal.ofReal (c₁ * (s₂ - s₁)) ≤
          volume {v : Fin q → ℝ | s₁ ≤ vecNormSq v ∧ vecNormSq v ≤ s₂} ∧
        volume {v : Fin q → ℝ | s₁ ≤ vecNormSq v ∧ vecNormSq v ≤ s₂} ≤
          ENNReal.ofReal (c₂ * (s₂ - s₁)) := by
  have hB : 0 < B := hA.trans_le hAB
  let c₁ := ((q : ℝ) / 2) * min (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) *
      unitBallVolReal q
  let c₂ := ((q : ℝ) / 2) * max (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) *
      unitBallVolReal q
  have hqpos : (0 : ℝ) < (q : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hmin_pos : 0 < min (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) :=
    lt_min (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  refine ⟨c₁, c₂, ?_, ?_, ?_⟩
  · exact mul_pos (mul_pos hqpos hmin_pos) (unitBallVolReal_pos q)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_max) hqpos.le) (unitBallVolReal_pos q).le
  · intro s₁ s₂ hs₁ hs hs₂
    rw [volume_vecNormSq_shell hq (hA.le.trans hs₁) hs]
    obtain ⟨hl, hu⟩ := shell_rpow_bounds hq hA hs₁ hs hs₂
    constructor
    · apply ENNReal.ofReal_le_ofReal
      calc c₁ * (s₂ - s₁)
          = (((q : ℝ) / 2) * min (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) * (s₂ - s₁)) *
              unitBallVolReal q := by ring
        _ ≤ (s₂ ^ ((q : ℝ) / 2) - s₁ ^ ((q : ℝ) / 2)) * unitBallVolReal q :=
            mul_le_mul_of_nonneg_right hl (unitBallVolReal_pos q).le
    · apply ENNReal.ofReal_le_ofReal
      calc (s₂ ^ ((q : ℝ) / 2) - s₁ ^ ((q : ℝ) / 2)) * unitBallVolReal q
          ≤ (((q : ℝ) / 2) * max (A ^ ((q : ℝ) / 2 - 1)) (B ^ ((q : ℝ) / 2 - 1)) * (s₂ - s₁)) *
              unitBallVolReal q := mul_le_mul_of_nonneg_right hu (unitBallVolReal_pos q).le
        _ = c₂ * (s₂ - s₁) := by ring

/-! ### 3. 1D Radial `lintegral` Dichotomy -/

lemma lintegral_Ioc_inv_eq {r₀ b : ℝ} (hr₀ : 0 < r₀) (hb : r₀ ≤ b) :
    ∫⁻ r in Set.Ioc r₀ b, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (b / r₀)) := by
  have hbpos : 0 < b := hr₀.trans_le hb
  have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc r₀ b) :=
    fun r hr => continuousAt_inv₀ (by linarith [hr.1]) |>.continuousWithinAt
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioc r₀ b) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc r₀ b)] (fun r : ℝ => r⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact inv_nonneg.mpr (hr₀.trans hr.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hb,
    integral_inv_of_pos hr₀ hbpos]

lemma radial_lintegral_upper_zero {r₀ : ℝ} (hr₀ : 0 < r₀) (hr1 : r₀ ≤ 1) :
    ∫⁻ r in Set.Ioc r₀ 1, ENNReal.ofReal (r⁻¹) = ENNReal.ofReal (Real.log (1 / r₀)) :=
  lintegral_Ioc_inv_eq hr₀ hr1

lemma radial_lintegral_upper_pos {α m : ℕ} (_hα : 1 ≤ α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (_hr1 : r₀ ≤ 1) :
    ∫⁻ r in Set.Ioc r₀ 1,
      ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)) ≤
      ENNReal.ofReal ((1 + 4 * Real.log (1 / r₀)) ^ (m - 1)) := by
  have hmono : ∀ r ∈ Set.Ioc r₀ 1,
      ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)) ≤
      ENNReal.ofReal ((1 + 4 * Real.log (1 / r₀)) ^ (m - 1)) := by
    intro r hr
    apply ENNReal.ofReal_le_ofReal
    have hr_pos : 0 < r := hr₀.trans hr.1
    have hlog_nn : 0 ≤ Real.log (r / r₀) :=
      Real.log_nonneg ((one_le_div hr₀).mpr hr.1.le)
    have hlog_le : Real.log (r / r₀) ≤ Real.log (1 / r₀) :=
      Real.log_le_log (div_pos hr_pos hr₀) (div_le_div_of_nonneg_right hr.2 hr₀.le)
    have hr_pow : r ^ (α - 1) ≤ 1 := pow_le_one₀ hr_pos.le hr.2
    calc r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)
        ≤ 1 * (1 + 4 * Real.log (r / r₀)) ^ (m - 1) :=
          mul_le_mul_of_nonneg_right hr_pow (pow_nonneg (by linarith) _)
      _ = (1 + 4 * Real.log (r / r₀)) ^ (m - 1) := one_mul _
      _ ≤ (1 + 4 * Real.log (1 / r₀)) ^ (m - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
  calc ∫⁻ r in Set.Ioc r₀ 1,
        ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1))
      ≤ ∫⁻ _ in Set.Ioc r₀ 1, ENNReal.ofReal ((1 + 4 * Real.log (1 / r₀)) ^ (m - 1)) :=
        setLIntegral_mono' measurableSet_Ioc hmono
    _ = ENNReal.ofReal ((1 + 4 * Real.log (1 / r₀)) ^ (m - 1)) * volume (Set.Ioc r₀ 1) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal ((1 + 4 * Real.log (1 / r₀)) ^ (m - 1)) * 1 := by
        gcongr
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_le_one.mpr (by linarith)
    _ = ENNReal.ofReal ((1 + 4 * Real.log (1 / r₀)) ^ (m - 1)) := mul_one _

lemma radial_lintegral_lower_pos {α m : ℕ} (hα : 1 ≤ α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr4 : r₀ ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 4 : ℝ) ^ α * (1 + 4 * Real.log ((1 / 4 : ℝ) / r₀)) ^ (m - 1)) ≤
      ∫⁻ r in Set.Ioc r₀ (1 / 2),
        ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)) := by
  have hsub : Set.Ioc (1 / 4 : ℝ) (1 / 2) ⊆ Set.Ioc r₀ (1 / 2) :=
    Set.Ioc_subset_Ioc_left hr4
  have hmono : ∀ r ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2),
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (α - 1) * (1 + 4 * Real.log ((1 / 4 : ℝ) / r₀)) ^ (m - 1)) ≤
      ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)) := by
    intro r hr
    apply ENNReal.ofReal_le_ofReal
    have hlog4_nn : 0 ≤ Real.log ((1 / 4 : ℝ) / r₀) :=
      Real.log_nonneg ((one_le_div hr₀).mpr hr4)
    have hlog_le : Real.log ((1 / 4 : ℝ) / r₀) ≤ Real.log (r / r₀) :=
      Real.log_le_log (div_pos (by norm_num) hr₀) (div_le_div_of_nonneg_right hr.1.le hr₀.le)
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hr.1.le _)
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith [hr.1]) _)
  have hlog4_nn : 0 ≤ Real.log ((1 / 4 : ℝ) / r₀) :=
    Real.log_nonneg ((one_le_div hr₀).mpr hr4)
  calc ENNReal.ofReal ((1 / 4 : ℝ) ^ α * (1 + 4 * Real.log ((1 / 4 : ℝ) / r₀)) ^ (m - 1))
      = ENNReal.ofReal ((1 / 4 : ℝ) ^ (α - 1) *
          (1 + 4 * Real.log ((1 / 4 : ℝ) / r₀)) ^ (m - 1)) *
          volume (Set.Ioc (1 / 4 : ℝ) (1 / 2)) := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul
          (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _))]
        congr 1
        have hα1 : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
        conv_lhs => rw [hα1, pow_succ]
        ring
    _ = ∫⁻ _ in Set.Ioc (1 / 4 : ℝ) (1 / 2),
          ENNReal.ofReal ((1 / 4 : ℝ) ^ (α - 1) *
            (1 + 4 * Real.log ((1 / 4 : ℝ) / r₀)) ^ (m - 1)) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ r in Set.Ioc (1 / 4 : ℝ) (1 / 2),
          ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)) :=
        setLIntegral_mono' measurableSet_Ioc hmono
    _ ≤ ∫⁻ r in Set.Ioc r₀ (1 / 2),
          ENNReal.ofReal (r ^ (α - 1) * (1 + 4 * Real.log (r / r₀)) ^ (m - 1)) :=
        lintegral_mono_set hsub

/-! ### 4. Reusable `HasVolumeLower`, `HasVolumeUpper`, and `HasVolumeScaling` toolkit -/

/-- One-sided lower volume scaling bound as `ε → 0⁺`. -/
def HasVolumeLower {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (W₀ : Set E) (lam : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧
    ∃ c₁ ε₀ : ℝ, 0 < c₁ ∧ 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ENNReal.ofReal (c₁ * ε ^ lam * (-Real.log ε) ^ (m - 1)) ≤
          μ {w ∈ W₀ | K w ≤ ε}

/-- One-sided upper volume scaling bound as `ε → 0⁺`. -/
def HasVolumeUpper {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (W₀ : Set E) (lam : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧
    ∃ c₂ ε₀ : ℝ, 0 < c₂ ∧ 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        μ {w ∈ W₀ | K w ≤ ε} ≤
          ENNReal.ofReal (c₂ * ε ^ lam * (-Real.log ε) ^ (m - 1))

lemma hasVolumeScaling_iff {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {W₀ : Set E} {lam : ℝ} {m : ℕ} :
    HasVolumeScaling μ K W₀ lam m ↔
      HasVolumeLower μ K W₀ lam m ∧ HasVolumeUpper μ K W₀ lam m := by
  constructor
  · rintro ⟨hm, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, h⟩
    exact ⟨⟨hm, c₁, ε₀, hc₁, hε₀, hε1, fun ε h1 h2 => (h ε h1 h2).1⟩,
      ⟨hm, c₂, ε₀, hc₁.trans_le hc12, hε₀, hε1, fun ε h1 h2 => (h ε h1 h2).2⟩⟩
  · rintro ⟨⟨hm, c₁, ε₁, hc₁, hε₁, hε1', hl⟩, ⟨_, c₂, ε₂, hc₂, hε₂, hε2', hu⟩⟩
    refine ⟨hm, min c₁ c₂, max c₁ c₂, min ε₁ ε₂, lt_min hc₁ hc₂, min_le_max,
      lt_min hε₁ hε₂, (min_le_left _ _).trans_lt hε1', fun ε h0 hlt => ?_⟩
    have hlog : 0 ≤ -Real.log ε := by
      have : ε < 1 := hlt.trans ((min_le_left _ _).trans_lt (hε1'.trans (by norm_num)))
      linarith [Real.log_neg h0 this]
    have hfac : 0 ≤ ε ^ lam * (-Real.log ε) ^ (m - 1) :=
      mul_nonneg (Real.rpow_nonneg h0.le _) (pow_nonneg hlog _)
    constructor
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hl ε h0 (lt_of_lt_of_le hlt (min_le_left _ _)))
      have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hfac
      linarith
    · refine (hu ε h0 (lt_of_lt_of_le hlt (min_le_right _ _))).trans (ENNReal.ofReal_le_ofReal ?_)
      have := mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hfac
      linarith

lemma HasVolumeLower.mono_set {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {W₁ W₂ : Set E} {lam : ℝ} {m : ℕ}
    (h : HasVolumeLower μ K W₁ lam m) (hsub : W₁ ⊆ W₂) :
    HasVolumeLower μ K W₂ lam m := by
  rcases h with ⟨hm, c₁, ε₀, hc₁, hε₀, hε1, hb⟩
  refine ⟨hm, c₁, ε₀, hc₁, hε₀, hε1, fun ε h1 h2 => (hb ε h1 h2).trans (measure_mono ?_)⟩
  intro w hw
  exact ⟨hsub hw.1, hw.2⟩

lemma HasVolumeUpper.mono_set {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {W₁ W₂ : Set E} {lam : ℝ} {m : ℕ}
    (h : HasVolumeUpper μ K W₂ lam m) (hsub : W₁ ⊆ W₂) :
    HasVolumeUpper μ K W₁ lam m := by
  rcases h with ⟨hm, c₂, ε₀, hc₂, hε₀, hε1, hb⟩
  refine ⟨hm, c₂, ε₀, hc₂, hε₀, hε1, fun ε h1 h2 => (measure_mono ?_).trans (hb ε h1 h2)⟩
  intro w hw
  exact ⟨hsub hw.1, hw.2⟩

lemma HasVolumeUpper.mono_mult {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {W₀ : Set E} {lam : ℝ} {m₁ m₂ : ℕ}
    (h : HasVolumeUpper μ K W₀ lam m₁) (hm : m₁ ≤ m₂) :
    HasVolumeUpper μ K W₀ lam m₂ := by
  rcases h with ⟨hm₁, c₂, ε₀, hc₂, hε₀, hε1, hb⟩
  let ε₁ := min ε₀ (Real.exp (-1))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (Real.exp_pos _)
  have hε₁_half : ε₁ < 1 / 2 := (min_le_left _ _).trans_lt hε1
  refine ⟨hm₁.trans hm, c₂, ε₁, hc₂, hε₁_pos, hε₁_half, fun ε h0 hlt => ?_⟩
  have hlt0 : ε < ε₀ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hle_exp : ε ≤ Real.exp (-1) := (lt_of_lt_of_le hlt (min_le_right _ _)).le
  have h1log : 1 ≤ -Real.log ε := by
    have := Real.log_le_log h0 hle_exp
    rw [Real.log_exp] at this
    linarith
  refine (hb ε h0 hlt0).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (-Real.log ε) ^ (m₁ - 1) ≤ (-Real.log ε) ^ (m₂ - 1) :=
    pow_le_pow_right₀ h1log (Nat.sub_le_sub_right hm 1)
  have hc_pos : 0 ≤ c₂ * ε ^ lam := mul_nonneg hc₂.le (Real.rpow_nonneg h0.le _)
  exact mul_le_mul_of_nonneg_left hpow hc_pos

lemma HasVolumeUpper.union {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {W₁ W₂ : Set E} {lam : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasVolumeUpper μ K W₁ lam m₁) (h₂ : HasVolumeUpper μ K W₂ lam m₂) :
    HasVolumeUpper μ K (W₁ ∪ W₂) lam (max m₁ m₂) := by
  have h₁' := h₁.mono_mult (le_max_left m₁ m₂)
  have h₂' := h₂.mono_mult (le_max_right m₁ m₂)
  rcases h₁' with ⟨hm, c₁, ε₁, hc₁, hε₁, hε1', hb₁⟩
  rcases h₂' with ⟨_, c₂, ε₂, hc₂, hε₂, hε2', hb₂⟩
  refine ⟨hm, c₁ + c₂, min ε₁ ε₂, add_pos hc₁ hc₂, lt_min hε₁ hε₂,
    (min_le_left _ _).trans_lt hε1', fun ε h0 hlt => ?_⟩
  have hsub : {w ∈ W₁ ∪ W₂ | K w ≤ ε} ⊆ {w ∈ W₁ | K w ≤ ε} ∪ {w ∈ W₂ | K w ≤ ε} := by
    rintro w ⟨h1 | h2, hk⟩
    · exact Or.inl ⟨h1, hk⟩
    · exact Or.inr ⟨h2, hk⟩
  calc μ {w ∈ W₁ ∪ W₂ | K w ≤ ε}
      ≤ μ ({w ∈ W₁ | K w ≤ ε} ∪ {w ∈ W₂ | K w ≤ ε}) := measure_mono hsub
    _ ≤ μ {w ∈ W₁ | K w ≤ ε} + μ {w ∈ W₂ | K w ≤ ε} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (c₁ * ε ^ lam * (-Real.log ε) ^ (max m₁ m₂ - 1)) +
        ENNReal.ofReal (c₂ * ε ^ lam * (-Real.log ε) ^ (max m₁ m₂ - 1)) :=
        add_le_add (hb₁ ε h0 (lt_of_lt_of_le hlt (min_le_left _ _)))
          (hb₂ ε h0 (lt_of_lt_of_le hlt (min_le_right _ _)))
    _ = ENNReal.ofReal ((c₁ + c₂) * ε ^ lam * (-Real.log ε) ^ (max m₁ m₂ - 1)) := by
        have hlog : 0 ≤ -Real.log ε := by
          have : ε < 1 := hlt.trans ((min_le_left _ _).trans_lt (hε1'.trans (by norm_num)))
          linarith [Real.log_neg h0 this]
        have hfac : 0 ≤ ε ^ lam * (-Real.log ε) ^ (max m₁ m₂ - 1) :=
          mul_nonneg (Real.rpow_nonneg h0.le _) (pow_nonneg hlog _)
        rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
        congr 1; ring

lemma HasVolumeUpper.empty {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {lam : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    HasVolumeUpper μ K ∅ lam m := by
  refine ⟨hm, 1, 1 / 4, by norm_num, by norm_num, by norm_num, fun ε _ _ => ?_⟩
  simp

lemma HasVolumeUpper.of_pos_on_set {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {W₀ : Set E} {lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (hc : 0 < c) (hK : ∀ w ∈ W₀, c ≤ K w) :
    HasVolumeUpper μ K W₀ lam m := by
  refine ⟨hm, 1, min c (1 / 4), by norm_num, lt_min hc (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun ε _ hlt => ?_⟩
  have hemp : {w ∈ W₀ | K w ≤ ε} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hw
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt (min_le_left _ _)) (hK w hw)
  rw [hemp, measure_empty]
  exact bot_le

lemma HasVolumeUpper.biUnion_finset {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} {s : Finset ι} {W : ι → Set E} {lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ i ∈ s, HasVolumeUpper μ K (W i) lam m) :
    HasVolumeUpper μ K (⋃ i ∈ s, W i) lam m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using HasVolumeUpper.empty (μ := μ) (K := K) (lam := lam) hm
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hu := h1.union h2
    rw [max_self] at hu
    simpa [Set.biUnion_insert] using hu

/-- Scaling tolerance `ε ↦ c * ε` (`c > 0`) changes `ε^lam * (-log ε)^(m - 1)` by positive
constant factors for sufficiently small `ε > 0`. -/
lemma log_scale_equiv {c lam : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ k₁ k₂ ε₁ : ℝ, 0 < k₁ ∧ k₁ ≤ k₂ ∧ 0 < ε₁ ∧ ε₁ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        c * ε < 1 / 2 ∧
        k₁ * (ε ^ lam * (-Real.log ε) ^ (m - 1)) ≤
          (c * ε) ^ lam * (-Real.log (c * ε)) ^ (m - 1) ∧
        (c * ε) ^ lam * (-Real.log (c * ε)) ^ (m - 1) ≤
          k₂ * (ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
  let L := max 2 (2 * |Real.log c|)
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let ε₁ := min (min (1 / 4) ((4 * c)⁻¹)) (Real.exp (-L))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min (by norm_num) (inv_pos.mpr (by positivity))) (Real.exp_pos _)
  have hε₁_half : ε₁ < 1 / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  refine ⟨c ^ lam * (1 / 2 : ℝ) ^ (m - 1), c ^ lam * (3 / 2 : ℝ) ^ (m - 1), ε₁,
    mul_pos (Real.rpow_pos_of_pos hc _) (pow_pos (by norm_num) _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (Real.rpow_nonneg hc.le _),
    hε₁_pos, hε₁_half, fun ε h0 hlt => ?_⟩
  have hce : c * ε < 1 / 2 := by
    have hlt2 : ε < (4 * c)⁻¹ :=
      lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _))
    have : c * ε < c * (4 * c)⁻¹ := mul_lt_mul_of_pos_left hlt2 hc
    have h4 : c * (4 * c)⁻¹ = 1 / 4 := by field_simp [hc.ne']
    linarith
  have hlog_big : L ≤ -Real.log ε := by
    have hle : ε ≤ Real.exp (-L) := (lt_of_lt_of_le hlt (min_le_right _ _)).le
    have := Real.log_le_log h0 hle
    rw [Real.log_exp] at this
    linarith
  have habs_le : |Real.log c| ≤ (1 / 2 : ℝ) * (-Real.log ε) := by
    have h2 : 2 * |Real.log c| ≤ L := le_max_right _ _
    linarith
  have hlog_mul : -Real.log (c * ε) = -Real.log ε - Real.log c := by
    rw [Real.log_mul hc.ne' h0.ne']; ring
  have hlog_pos : 0 < -Real.log ε := lt_of_lt_of_le hL_pos hlog_big
  have hlo : (1 / 2 : ℝ) * (-Real.log ε) ≤ -Real.log (c * ε) := by
    rw [hlog_mul]; linarith [le_abs_self (Real.log c)]
  have hhi : -Real.log (c * ε) ≤ (3 / 2 : ℝ) * (-Real.log ε) := by
    rw [hlog_mul]; linarith [neg_le_abs (Real.log c)]
  have hrpow : (c * ε) ^ lam = c ^ lam * ε ^ lam := Real.mul_rpow hc.le h0.le
  refine ⟨hce, ?_, ?_⟩
  · rw [hrpow]
    have h1 : ((1 / 2 : ℝ) * (-Real.log ε)) ^ (m - 1) ≤ (-Real.log (c * ε)) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) hlo _
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.rpow_nonneg hc.le lam) (Real.rpow_nonneg h0.le lam))
    linarith
  · rw [hrpow]
    have h1 : (-Real.log (c * ε)) ^ (m - 1) ≤ ((3 / 2 : ℝ) * (-Real.log ε)) ^ (m - 1) :=
      pow_le_pow_left₀ (by linarith) hhi _
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.rpow_nonneg hc.le lam) (Real.rpow_nonneg h0.le lam))
    linarith

/-- Transfer `HasVolumeScaling` across constant-multiple loss equivalence `a * K₁ ≤ K₂ ≤ b * K₁`. -/
lemma HasVolumeScaling.of_loss_equiv {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K₁ K₂ : E → ℝ} {W₀ : Set E} {lam : ℝ} {m : ℕ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : ∀ w ∈ W₀, a * K₁ w ≤ K₂ w) (h2 : ∀ w ∈ W₀, K₂ w ≤ b * K₁ w)
    (h : HasVolumeScaling μ K₁ W₀ lam m) :
    HasVolumeScaling μ K₂ W₀ lam m := by
  rcases h with ⟨hm, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, hvol⟩
  obtain ⟨k₁, k₂, εb, hk₁, _, hεb, _, hscale_b⟩ := log_scale_equiv (c := b⁻¹) (lam := lam)
    (inv_pos.mpr hb) m
  obtain ⟨j₁, j₂, εa, hj₁, _, hεa, _, hscale_a⟩ := log_scale_equiv (c := a⁻¹) (lam := lam)
    (inv_pos.mpr ha) m
  let ε' := min (min ε₀ (min εb εa)) (min (b * ε₀) (a * ε₀))
  have hε'_pos : 0 < ε' :=
    lt_min (lt_min hε₀ (lt_min hεb hεa)) (lt_min (mul_pos hb hε₀) (mul_pos ha hε₀))
  have hε'_half : ε' < 1 / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε1
  have hc₂ : 0 < c₂ := hc₁.trans_le hc12
  refine hasVolumeScaling_iff.mpr ⟨⟨hm, c₁ * k₁, ε', mul_pos hc₁ hk₁, hε'_pos, hε'_half, ?_⟩,
    ⟨hm, c₂ * j₂, ε', mul_pos hc₂ (hj₁.trans_le (by assumption)), hε'_pos, hε'_half, ?_⟩⟩
  · intro ε h0 hlt
    have hlt_b : ε < εb := lt_of_lt_of_le hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlt_b0 : b⁻¹ * ε < ε₀ := by
      have : ε < b * ε₀ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
      rw [inv_mul_lt_iff₀ hb]; exact this
    have hsub : {w ∈ W₀ | K₁ w ≤ b⁻¹ * ε} ⊆ {w ∈ W₀ | K₂ w ≤ ε} := by
      rintro w ⟨hw, hk⟩
      refine ⟨hw, (h2 w hw).trans ?_⟩
      have := mul_le_mul_of_nonneg_left hk hb.le
      rwa [mul_inv_cancel_left₀ hb.ne'] at this
    have hsc := (hscale_b ε h0 hlt_b).2.1
    calc ENNReal.ofReal (c₁ * k₁ * ε ^ lam * (-Real.log ε) ^ (m - 1))
        ≤ ENNReal.ofReal (c₁ * (b⁻¹ * ε) ^ lam * (-Real.log (b⁻¹ * ε)) ^ (m - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hsc hc₁.le
          linarith
      _ ≤ μ {w ∈ W₀ | K₁ w ≤ b⁻¹ * ε} := (hvol (b⁻¹ * ε) (mul_pos (inv_pos.mpr hb) h0) hlt_b0).1
      _ ≤ μ {w ∈ W₀ | K₂ w ≤ ε} := measure_mono hsub
  · intro ε h0 hlt
    have hlt_a : ε < εa := lt_of_lt_of_le hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlt_a0 : a⁻¹ * ε < ε₀ := by
      have : ε < a * ε₀ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
      rw [inv_mul_lt_iff₀ ha]; exact this
    have hsub : {w ∈ W₀ | K₂ w ≤ ε} ⊆ {w ∈ W₀ | K₁ w ≤ a⁻¹ * ε} := by
      rintro w ⟨hw, hk⟩
      refine ⟨hw, ?_⟩
      have hle : a * K₁ w ≤ ε := (h1 w hw).trans hk
      rw [le_inv_mul_iff₀ ha]; exact hle
    have hsc := (hscale_a ε h0 hlt_a).2.2
    calc μ {w ∈ W₀ | K₂ w ≤ ε}
        ≤ μ {w ∈ W₀ | K₁ w ≤ a⁻¹ * ε} := measure_mono hsub
      _ ≤ ENNReal.ofReal (c₂ * (a⁻¹ * ε) ^ lam * (-Real.log (a⁻¹ * ε)) ^ (m - 1)) :=
          (hvol (a⁻¹ * ε) (mul_pos (inv_pos.mpr ha) h0) hlt_a0).2
      _ ≤ ENNReal.ofReal (c₂ * j₂ * ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hsc hc₂.le
          linarith

/-- Transfer `HasVolumeScaling` across a bijection scaling measure by a positive real factor `s`. -/
lemma HasVolumeScaling.of_measure_equiv {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μE : Measure E} {μF : Measure F} {K₁ : E → ℝ} {K₂ : F → ℝ} {W₁ : Set E} {W₂ : Set F}
    {lam : ℝ} {m : ℕ} (e : E ≃ F) {s : ℝ} (hs : 0 < s)
    (hmeas : ∀ A : Set F, μE (e ⁻¹' A) = ENNReal.ofReal s * μF A)
    (hW : e ⁻¹' W₂ = W₁) (hK : ∀ x, K₂ (e x) = K₁ x)
    (h : HasVolumeScaling μF K₂ W₂ lam m) :
    HasVolumeScaling μE K₁ W₁ lam m := by
  rcases h with ⟨hm, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, hvol⟩
  refine ⟨hm, s * c₁, s * c₂, ε₀, mul_pos hs hc₁, mul_le_mul_of_nonneg_left hc12 hs.le,
    hε₀, hε1, fun ε h0 hlt => ?_⟩
  have hpre : {x ∈ W₁ | K₁ x ≤ ε} = e ⁻¹' {y ∈ W₂ | K₂ y ≤ ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← hW, hK x]
  rw [hpre, hmeas]
  obtain ⟨hl, hu⟩ := hvol ε h0 hlt
  have hlog : 0 ≤ -Real.log ε := by
    have : ε < 1 := hlt.trans (hε1.trans (by norm_num))
    linarith [Real.log_neg h0 this]
  have hfac : 0 ≤ ε ^ lam * (-Real.log ε) ^ (m - 1) :=
    mul_nonneg (Real.rpow_nonneg h0.le _) (pow_nonneg hlog _)
  constructor
  · calc ENNReal.ofReal (s * c₁ * ε ^ lam * (-Real.log ε) ^ (m - 1))
        = ENNReal.ofReal s * ENNReal.ofReal (c₁ * ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
          rw [← ENNReal.ofReal_mul hs.le]; congr 1; ring
      _ ≤ ENNReal.ofReal s * μF {y ∈ W₂ | K₂ y ≤ ε} := by gcongr
  · calc ENNReal.ofReal s * μF {y ∈ W₂ | K₂ y ≤ ε}
        ≤ ENNReal.ofReal s * ENNReal.ofReal (c₂ * ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
          gcongr
      _ = ENNReal.ofReal (s * c₂ * ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
          rw [← ENNReal.ofReal_mul hs.le]; congr 1; ring

end IndefiniteSymmetricRlct
