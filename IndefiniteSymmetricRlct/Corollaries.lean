/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.NonzeroTarget
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Neural-Network Corollaries, Separation Walls, and Splitting Witnesses (`IndefiniteSymmetricRlct.Corollaries`)

Proves Compared Theorems 8 through 14:
- `gaussianQuadPopLoss_eq_integral`: exact Gaussian `L²` population loss identity
  `E[(xᵀ Δ x)²] = 2 ‖Δ‖_F² + (tr Δ)²` and two-sided Frobenius equivalence.
- `psdGram_exact_rlct`: Corollary 1(a) (pure PSD Gram factorization).
- `bilinearMLP_exact_rlct`: Corollary 1(b) (scalar-output Bilinear MLP global & local RLCT).
- `fixedSignQuadNN_exact_rlct`: Corollary 1(c) (fixed-sign quadratic neural network).
- `real_gt_half_symDim_iff`: Corollary 2 (exact algebraic wall and unbounded separation ratios).
- `negative_neuron_strict_decrease`: Corollary 3 (strict parameter non-monotonicity).
- `target_signature_splitting_witnesses`: Corollary 4 (concrete splitting benchmarks).
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal NNReal

/-! ### 1. Standard 1D Gaussian moments and 4-point Wick identity (Theorem 8) -/

private lemma integrable_pow_gaussianReal_std (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  cases k with
  | zero =>
    exact integrable_const (1 : ℝ)
  | succ m =>
    have hmem : MemLp id ((m + 1 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal (m + 1 : ℕ)
    have h1 := hmem.integrable_norm_rpow (by positivity) (by simp)
    refine Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_pow, id_eq, ENNReal.toReal_natCast, Real.rpow_natCast]

private lemma gaussianReal_std_moment_zero :
    ∫ x : ℝ, (x ^ 0) ∂(gaussianReal 0 1) = 1 := by
  simp

private lemma gaussianReal_std_moment_one :
    ∫ x : ℝ, (x ^ 1) ∂(gaussianReal 0 1) = 0 := by
  simp

private lemma gaussianReal_std_moment_two :
    ∫ x : ℝ, (x ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

private lemma gaussianReal_std_moment_three :
    ∫ x : ℝ, (x ^ 3) ∂(gaussianReal 0 1) = 0 := by
  have hmap : (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have h1 : ∫ x : ℝ, (x ^ 3) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, ((-x) ^ 3) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∫ x : ℝ, ((-x) ^ 3) ∂(gaussianReal 0 1) =
      -(∫ x : ℝ, (x ^ 3) ∂(gaussianReal 0 1)) := by
    have hfun : (fun x : ℝ => (-x) ^ 3) = fun x => -(x ^ 3) := by funext x; ring
    rw [hfun, integral_neg]
  linarith

private lemma gaussianReal_std_moment_four :
    ∫ x : ℝ, (x ^ 4) ∂(gaussianReal 0 1) = 3 := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hint_pdf : ∀ k : ℕ, Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) volume := by
    intro k
    have hi := integrable_pow_gaussianReal_std k
    rw [gaussianReal_of_var_ne_zero 0 h1ne] at hi
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
    simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using hi
  let f : ℝ → ℝ := fun x => -(x ^ 3) * gaussianPDFReal 0 1 x
  let f' : ℝ → ℝ := fun x => (x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hpdf : gaussianPDFReal 0 1 =
        fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
      funext t
      simp [gaussianPDFReal_def]
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 3)) (-3 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).neg using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
        ((-x) * Real.exp (-(x ^ 2) / 2)) x := by
      have hexp : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const 2
        convert this using 1; ring
      simpa [mul_comm] using hexp.exp
    have h3 : HasDerivAt (gaussianPDFReal 0 1) ((-x) * gaussianPDFReal 0 1 x) x := by
      rw [hpdf]
      have := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      convert this using 1; ring
    have hmul := h1.mul h3
    convert hmul using 1
    simp only [f']
    ring
  have hf_int : Integrable f volume := by
    have : f = fun x => -(gaussianPDFReal 0 1 x * x ^ 3) := by funext x; simp only [f]; ring
    rw [this]
    exact (hint_pdf 3).neg
  have hf'_int : Integrable f' volume := by
    have : f' = fun x => gaussianPDFReal 0 1 x * x ^ 4 - (3 : ℝ) * (gaussianPDFReal 0 1 x * x ^ 2) := by
      funext x; simp only [f']; ring
    rw [this]
    exact (hint_pdf 4).sub ((hint_pdf 2).const_mul (3 : ℝ))
  have hzero : ∫ x : ℝ, f' x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int hf_int
  have hsplit : ∫ x : ℝ, f' x =
      (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 4) - 3 * (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2) := by
    have heq : f' = fun x => gaussianPDFReal 0 1 x * x ^ 4 - 3 * (gaussianPDFReal 0 1 x * x ^ 2) := by
      funext x; simp only [f']; ring
    rw [heq, integral_sub (hint_pdf 4) ((hint_pdf 2).const_mul 3), integral_const_mul]
  have hm4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 4 := by
    simpa [smul_eq_mul] using integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) h1ne
      (f := fun x : ℝ => x ^ 4)
  have hm2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2 := by
    simpa [smul_eq_mul] using integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) h1ne
      (f := fun x : ℝ => x ^ 2)
  rw [← hm4, ← hm2, gaussianReal_std_moment_two] at hsplit
  linarith

private lemma gaussianReal_std_moment_eval (d : ℕ) (hd : d ≤ 4) :
    ∫ x : ℝ, (x ^ d) ∂(gaussianReal 0 1) =
      if d = 0 then 1 else if d = 2 then 1 else if d = 4 then 3 else 0 := by
  interval_cases d
  · simp
  · simp
  · simpa using gaussianReal_std_moment_two
  · simpa using gaussianReal_std_moment_three
  · simpa using gaussianReal_std_moment_four

/-- Four-point Wick / Isserlis identity for `x ~ N(0, I_N)`. -/
private lemma gaussian_pi_four_point {N : ℕ} (i j k l : Fin N) :
    (∫ x : Fin N → ℝ, x i * x j * x k * x l
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) =
      (if i = j ∧ k = l then (1 : ℝ) else 0) +
      (if i = k ∧ j = l then (1 : ℝ) else 0) +
      (if i = l ∧ j = k then (1 : ℝ) else 0) := by
  let mult : Fin N → ℕ := fun r =>
    (if r = i then 1 else 0) + (if r = j then 1 else 0) +
    (if r = k then 1 else 0) + (if r = l then 1 else 0)
  have hprod_eq : ∀ x : Fin N → ℝ, x i * x j * x k * x l = ∏ r : Fin N, x r ^ mult r := by
    intro x
    have h1 : ∀ a : Fin N, ∏ r : Fin N, x r ^ (if r = a then 1 else 0) = x a := by
      intro a
      rw [Finset.prod_eq_single a]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsplit : ∀ r : Fin N,
        x r ^ mult r =
          x r ^ (if r = i then 1 else 0) * x r ^ (if r = j then 1 else 0) *
          x r ^ (if r = k then 1 else 0) * x r ^ (if r = l then 1 else 0) := by
      intro r
      simp only [mult, pow_add]
    simp_rw [hsplit, Finset.prod_mul_distrib, h1]
  simp_rw [hprod_eq]
  rw [integral_fintype_prod_eq_prod (f := fun r t => t ^ mult r)]
  have hmult_le : ∀ r : Fin N, mult r ≤ 4 := by
    intro r; simp only [mult]; split_ifs <;> omega
  have hfac : ∀ r : Fin N,
      ∫ t : ℝ, t ^ mult r ∂(gaussianReal 0 1) =
        if mult r = 0 then 1 else if mult r = 2 then 1 else if mult r = 4 then 3 else 0 :=
    fun r => gaussianReal_std_moment_eval (mult r) (hmult_le r)
  simp_rw [hfac]
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        rw [Finset.prod_eq_single i]
        · simp [mult]; norm_num
        · intro r _ hr; simp [mult, hr]
        · intro h; exact absurd (Finset.mem_univ i) h
      · have hprod1 : (∏ r : Fin N,
            if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 1 := by
          refine Finset.prod_eq_one fun r _ => ?_
          by_cases hri : r = i
          · subst hri; simp [mult, hik]
          · by_cases hrk : r = k
            · subst hrk; simp [mult, Ne.symm hik]
            · simp [mult, hri, hrk]
        rw [hprod1]
        simp [hik]
    · -- `i = j`, `k ≠ l`: either `k ≠ i` (mult k = 1) or `l ≠ i` (mult l = 1)
      have hodd : ∃ r : Fin N, mult r = 1 := by
        by_cases hki : k = i
        · have hli : l ≠ i := fun h => hkl (hki.trans h.symm)
          exact ⟨l, by simp [mult, hki, hli]⟩
        · exact ⟨k, by simp [mult, hki, hkl]⟩
      rcases hodd with ⟨r₀, hr₀⟩
      have hprod0 : (∏ r : Fin N,
          if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
      rw [hprod0]
      have hne1 : ¬ (i = k ∧ i = l) := fun h => hkl (h.1.symm.trans h.2)
      have hne2 : ¬ (i = l ∧ i = k) := fun h => hkl (h.2.symm.trans h.1)
      simp [hkl, hne1, hne2]
  · -- `i ≠ j`
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have hprod1 : (∏ r : Fin N,
            if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 1 := by
          refine Finset.prod_eq_one fun r _ => ?_
          by_cases hri : r = i
          · subst hri; simp [mult, hij]
          · by_cases hrj : r = j
            · subst hrj; simp [mult, Ne.symm hij]
            · simp [mult, hri, hrj]
        rw [hprod1]
        simp [hij]
      · have hodd : ∃ r : Fin N, mult r = 1 := by
          by_cases hli : l = i
          · exact ⟨j, by simp [mult, Ne.symm hij, hli]⟩
          · exact ⟨l, by simp [mult, hli, Ne.symm hjl]⟩
        rcases hodd with ⟨r₀, hr₀⟩
        have hprod0 : (∏ r : Fin N,
            if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
        rw [hprod0]
        simp [hij, hjl, Ne.symm hij]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have hprod1 : (∏ r : Fin N,
              if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 1 := by
            refine Finset.prod_eq_one fun r _ => ?_
            by_cases hri : r = i
            · subst hri; simp [mult, hij]
            · by_cases hrj : r = j
              · subst hrj; simp [mult, Ne.symm hij]
              · simp [mult, hri, hrj]
          rw [hprod1]
          simp [hij]
        · have hodd : ∃ r : Fin N, mult r = 1 := by
            exact ⟨j, by simp [mult, Ne.symm hij, hjk]⟩
          rcases hodd with ⟨r₀, hr₀⟩
          have hprod0 : (∏ r : Fin N,
              if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
          rw [hprod0]
          simp [hij, hik, hjk]
      · -- `i ≠ j`, `i ≠ k`, `i ≠ l`, so `mult i = 1`
        have hi1 : mult i = 1 := by simp [mult, hij, hik, hil]
        have hprod0 : (∏ r : Fin N,
            if mult r = 0 then (1 : ℝ) else if mult r = 2 then 1 else if mult r = 4 then 3 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi1])
        rw [hprod0]
        simp [hij, hik, hil]

private lemma integrable_four_point_gaussian_pi {N : ℕ} (i j k l : Fin N) :
    Integrable (fun x : Fin N → ℝ => x i * x j * x k * x l)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  let mult : Fin N → ℕ := fun r =>
    (if r = i then 1 else 0) + (if r = j then 1 else 0) +
    (if r = k then 1 else 0) + (if r = l then 1 else 0)
  have hprod_eq : (fun x : Fin N → ℝ => x i * x j * x k * x l) =
      fun x => ∏ r : Fin N, x r ^ mult r := by
    funext x
    have h1 : ∀ a : Fin N, ∏ r : Fin N, x r ^ (if r = a then 1 else 0) = x a := by
      intro a
      rw [Finset.prod_eq_single a]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsplit : ∀ r : Fin N,
        x r ^ mult r =
          x r ^ (if r = i then 1 else 0) * x r ^ (if r = j then 1 else 0) *
          x r ^ (if r = k then 1 else 0) * x r ^ (if r = l then 1 else 0) := by
      intro r; simp only [mult, pow_add]
    simp_rw [hsplit, Finset.prod_mul_distrib, h1]
  rw [hprod_eq]
  exact Integrable.fintype_prod fun r => integrable_pow_gaussianReal_std (mult r)

/-- Exact Gaussian Population Squared `L²` Loss Identity and Constant-Multiple Equivalence:
for every symmetric matrix `Δ ∈ ℝ^{N × N}` and standard Gaussian `x ~ N(0, I_N)`,
`E[(xᵀ Δ x)²] = 2 ‖Δ‖_F² + (tr Δ)²`, satisfying `2 ‖Δ‖_F² ≤ E[(xᵀ Δ x)²] ≤ (2 + N) ‖Δ‖_F²`. -/
theorem gaussianQuadPopLoss_eq_integral {N : ℕ} {Δ : Matrix (Fin N) (Fin N) ℝ}
    (hSym : Δᵀ = Δ) :
    (∫ x : Fin N → ℝ, (dotProduct x (Δ.mulVec x)) ^ 2
        ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)) =
      gaussianQuadPopLoss Δ ∧
    2 * frobeniusSq Δ ≤ gaussianQuadPopLoss Δ ∧
    gaussianQuadPopLoss Δ ≤ (2 + (N : ℝ)) * frobeniusSq Δ := by
  let μ := Measure.pi fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1
  have hexpand : ∀ x : Fin N → ℝ,
      (dotProduct x (Δ.mulVec x)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (Δ i j * Δ k l) * (x i * x j * x k * x l) := by
    intro x
    have hq : dotProduct x (Δ.mulVec x) = ∑ i : Fin N, ∑ j : Fin N, Δ i j * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ i j k l : Fin N,
      Integrable (fun x : Fin N → ℝ => (Δ i j * Δ k l) * (x i * x j * x k * x l)) μ :=
    fun i j k l => (integrable_four_point_gaussian_pi i j k l).const_mul _
  have hint_sum1 : ∀ i j k : Fin N,
      Integrable (fun x : Fin N → ℝ => ∑ l : Fin N, (Δ i j * Δ k l) * (x i * x j * x k * x l)) μ :=
    fun i j k => integrable_finsetSum _ fun l _ => hint i j k l
  have hint_sum2 : ∀ i j : Fin N,
      Integrable (fun x : Fin N → ℝ => ∑ k : Fin N, ∑ l : Fin N,
        (Δ i j * Δ k l) * (x i * x j * x k * x l)) μ :=
    fun i j => integrable_finsetSum _ fun k _ => hint_sum1 i j k
  have hint_sum3 : ∀ i : Fin N,
      Integrable (fun x : Fin N → ℝ => ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (Δ i j * Δ k l) * (x i * x j * x k * x l)) μ :=
    fun i => integrable_finsetSum _ fun j _ => hint_sum2 i j
  have hEq : (∫ x : Fin N → ℝ, (dotProduct x (Δ.mulVec x)) ^ 2 ∂μ) = gaussianQuadPopLoss Δ := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ => hint_sum3 i]
    have hstep : ∀ i : Fin N,
        (∫ x : Fin N → ℝ, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (Δ i j * Δ k l) * (x i * x j * x k * x l) ∂μ) =
        ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (Δ i j * Δ k l) *
            ((if i = j ∧ k = l then (1 : ℝ) else 0) +
             (if i = k ∧ j = l then (1 : ℝ) else 0) +
             (if i = l ∧ j = k then (1 : ℝ) else 0)) := by
      intro i
      rw [integral_finsetSum _ fun j _ => hint_sum2 i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hint_sum1 i j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint i j k l]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, gaussian_pi_four_point]
    simp_rw [hstep]
    have hsym_ij : ∀ i j : Fin N, Δ j i = Δ i j := fun i j => by
      have := congr_fun (congr_fun hSym i) j
      simpa [Matrix.transpose_apply] using this
    have hS1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (Δ i j * Δ k l) * (if i = j ∧ k = l then (1 : ℝ) else 0)) = (Matrix.trace Δ) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, ∑ l, (Δ i j * Δ k l) * (if i = j ∧ k = l then (1 : ℝ) else 0)
          = ∑ i, ∑ k, Δ i i * Δ k k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact absurd (Finset.mem_univ k) h
            · intro j _ hj
              refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
              simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ i) h
        _ = (∑ i : Fin N, Δ i i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (Matrix.trace Δ) ^ 2 := by simp [Matrix.trace, Matrix.diag]
    have hS2 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (Δ i j * Δ k l) * if i = k ∧ j = l then (1 : ℝ) else 0) = frobeniusSq Δ := by
      unfold frobeniusSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hS3 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (Δ i j * Δ k l) * if i = l ∧ j = k then (1 : ℝ) else 0) = frobeniusSq Δ := by
      unfold frobeniusSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp [hsym_ij, sq]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hk
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hdist : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (Δ i j * Δ k l) *
          ((if i = j ∧ k = l then (1 : ℝ) else 0) +
           (if i = k ∧ j = l then (1 : ℝ) else 0) +
           (if i = l ∧ j = k then (1 : ℝ) else 0))) =
        (∑ i, ∑ j, ∑ k, ∑ l, (Δ i j * Δ k l) * if i = j ∧ k = l then (1 : ℝ) else 0) +
        (∑ i, ∑ j, ∑ k, ∑ l, (Δ i j * Δ k l) * if i = k ∧ j = l then (1 : ℝ) else 0) +
        (∑ i, ∑ j, ∑ k, ∑ l, (Δ i j * Δ k l) * if i = l ∧ j = k then (1 : ℝ) else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hdist, hS1, hS2, hS3]
    unfold gaussianQuadPopLoss
    ring
  have hLow : 2 * frobeniusSq Δ ≤ gaussianQuadPopLoss Δ := by
    unfold gaussianQuadPopLoss
    linarith [sq_nonneg (Matrix.trace Δ)]
  have hUp : gaussianQuadPopLoss Δ ≤ (2 + (N : ℝ)) * frobeniusSq Δ := by
    unfold gaussianQuadPopLoss
    have htr : (Matrix.trace Δ) ^ 2 ≤ (N : ℝ) * frobeniusSq Δ := by
      have hcs : (∑ i : Fin N, (1 : ℝ) * Δ i i) ^ 2 ≤
          (∑ _i : Fin N, (1 : ℝ) ^ 2) * (∑ i : Fin N, (Δ i i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => Δ i i)
      have hdiag_le : (∑ i : Fin N, (Δ i i) ^ 2) ≤ frobeniusSq Δ := by
        unfold frobeniusSq
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg (Δ i j)) (Finset.mem_univ i)
      have hsum1 : (∑ _i : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
      simp only [Matrix.trace, Matrix.diag, one_mul] at hcs ⊢
      rw [hsum1] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg N))
    linarith
  exact ⟨hEq, hLow, hUp⟩

/-! ### 2. Corollary 1(a): Pure PSD Gram Factorization (Theorem 9) -/

/-- Corollary 1(a) (Pure PSD Gram Factorization). -/
theorem psdGram_exact_rlct {p N rPlus : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) (hrp : rPlus ≤ p)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus 0)
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {UStar : Matrix (Fin p) (Fin N) ℝ} (hInt : UStar ∈ interior W₀)
    (hZero : UStarᵀ * UStar = M₀) :
    HasVolumeScaling (matrixVolume p N)
      (fun U : Matrix (Fin p) (Fin N) ℝ => frobeniusSq (Uᵀ * U - M₀)) W₀
      (((rPlus : ℝ) * (2 * (N : ℝ) - (rPlus : ℝ) + 1) +
        ((p : ℝ) - (rPlus : ℝ)) * ((N : ℝ) - (rPlus : ℝ))) / 4) 1 := by
  have hrN : rPlus ≤ N := by simpa using hSig.1
  let W₀' : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin 0) (Fin N) ℝ) := W₀ ×ˢ Set.univ
  have hComp' : IsCompact W₀' := hComp.prod isCompact_univ
  have hInt' : (UStar, (0 : Matrix (Fin 0) (Fin N) ℝ)) ∈ interior W₀' := by
    rw [interior_prod_eq, interior_univ]
    exact ⟨hInt, trivial⟩
  have hZero' : indefSymMap UStar (0 : Matrix (Fin 0) (Fin N) ℝ) = M₀ := by
    simpa [indefSymMap] using hZero
  have hMult : indefSymMultBox p 0 N rPlus 0 = 1 := by
    simp [indefSymMultBox]
  have hRlct : indefSymRlct p 0 N rPlus 0 =
      ((rPlus : ℝ) * (2 * (N : ℝ) - (rPlus : ℝ) + 1) +
        ((p : ℝ) - (rPlus : ℝ)) * ((N : ℝ) - (rPlus : ℝ))) / 4 := by
    unfold indefSymRlct
    simp only [add_zero, Nat.sub_zero, Nat.min_zero, Nat.zero_min,
      Nat.cast_zero, sub_zero, zero_mul, zero_add]
    rw [max_eq_left (Nat.zero_le _), Nat.cast_sub hrp, Nat.cast_sub hrN]
  have hGlobal := nonzeroTarget_global_compact_rlct (p := p) (q := 0) (N := N)
    (rPlus := rPlus) (rMinus := 0) (by omega) hN hrp (Nat.zero_le 0) hSig hComp' hInt' hZero'
    (Or.inl hMult)
  rw [hMult, hRlct] at hGlobal
  let e : Matrix (Fin p) (Fin N) ℝ ≃ Matrix (Fin p) (Fin N) ℝ × Matrix (Fin 0) (Fin N) ℝ := {
    toFun := fun U => (U, 0)
    invFun := Prod.fst
    left_inv := fun _ => rfl
    right_inv := fun ⟨U, V⟩ => Prod.ext rfl (Subsingleton.elim _ _)
  }
  have hmp := measurePreserving_pairZero p N
  refine hGlobal.of_measure_equiv e (s := 1) zero_lt_one ?_ ?_ ?_
  · intro A
    rw [ENNReal.ofReal_one, one_mul]
    let eMeas : Matrix (Fin p) (Fin N) ℝ ≃ᵐ
        Matrix (Fin p) (Fin N) ℝ × Matrix (Fin 0) (Fin N) ℝ :=
      { toFun := fun U : Matrix (Fin p) (Fin N) ℝ => (U, (0 : Matrix (Fin 0) (Fin N) ℝ))
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)
        measurable_toFun := measurable_id.prodMk measurable_const
        measurable_invFun := measurable_fst }
    have hmp' : MeasurePreserving eMeas (matrixVolume p N) (paramVolume p 0 N) := hmp
    exact hmp'.measure_preimage_equiv A
  · ext U; simp [e, W₀']
  · intro U; simp [e, indefSymLoss, indefSymMap]

/-! ### 3. Corollary 1(b): Bilinear MLP (Theorem 10) -/

private lemma bilinearSymMap_eq_indefSymMap {H N : ℕ}
    (A B : Matrix (Fin H) (Fin N) ℝ) :
    indefSymMap ((1 / 2 : ℝ) • (A + B)) ((1 / 2 : ℝ) • (A - B)) = bilinearSymMap A B := by
  ext i j
  simp only [indefSymMap, bilinearSymMap, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma bilinearSymMap_transpose {H N : ℕ} (A B : Matrix (Fin H) (Fin N) ℝ) :
    (bilinearSymMap A B)ᵀ = bilinearSymMap A B := by
  rw [← bilinearSymMap_eq_indefSymMap A B]
  exact indefSymMap_sym _ _

/-- Corollary 1(b) (Scalar-Output Bilinear MLP Exact RLCT and Local Multiplicity Drop). -/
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
  let L : Matrix (Fin H ⊕ Fin H) (Fin H ⊕ Fin H) ℝ :=
    Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix (Fin H) (Fin H) ℝ))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin H) (Fin H) ℝ))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin H) (Fin H) ℝ))
      (-(1 / 2 : ℝ) • (1 : Matrix (Fin H) (Fin H) ℝ))
  let Linv : Matrix (Fin H ⊕ Fin H) (Fin H ⊕ Fin H) ℝ := (2 : ℝ) • L
  have hLLinv : L * Linv = 1 := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [L, Linv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_multiply, Matrix.one_apply, Matrix.fromBlocks_apply₁₁]
      simp [smul_smul, Matrix.add_apply, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp only [L, Linv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_multiply, Matrix.one_apply, Matrix.fromBlocks_apply₁₂]
      simp [smul_smul, Matrix.add_apply, Matrix.one_apply]
    · simp only [L, Linv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_multiply, Matrix.one_apply, Matrix.fromBlocks_apply₂₁]
      simp [smul_smul, Matrix.add_apply, Matrix.one_apply]
    · simp only [L, Linv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_multiply, Matrix.one_apply, Matrix.fromBlocks_apply₂₂]
      simp [smul_smul, Matrix.add_apply, Matrix.one_apply]
      split_ifs <;> norm_num
  have hLinvL : Linv * L = 1 := mul_eq_one_comm.mp hLLinv
  have hL_det : L.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hLLinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    norm_num at h1
  let e : (Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ) ≃
      (Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ) := {
    toFun := fun w => ((1 / 2 : ℝ) • (w.1 + w.2), (1 / 2 : ℝ) • (w.1 - w.2))
    invFun := fun w => (w.1 + w.2, w.1 - w.2)
    left_inv := fun ⟨A, B⟩ => by
      apply Prod.ext <;> ext i j <;> simp <;> ring
    right_inv := fun ⟨U, V⟩ => by
      apply Prod.ext <;> ext i j <;> simp <;> ring
  }
  have he_eq_stack : ∀ w, e w = stackMulLeft L w := by
    intro ⟨A, B⟩
    apply Prod.ext <;> ext i j
    · simp only [e, Equiv.coe_fn_mk, stackMulLeft, stackME_symm_fst, Matrix.of_symm_apply,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, stackME_apply_inl, stackME_apply_inr,
        L, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.add_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [e, Equiv.coe_fn_mk, stackMulLeft, stackME_symm_snd, Matrix.of_symm_apply,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, stackME_apply_inl, stackME_apply_inr,
        L, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.sub_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
  have he_meas : ∀ A, paramVolume H H N (e ⁻¹' A) =
      ENNReal.ofReal (|L.det|⁻¹ ^ N) * paramVolume H H N A := by
    intro A
    have hpre : e ⁻¹' A = (fun w => stackMulLeft L w) ⁻¹' A := by
      ext w; simp [he_eq_stack w]
    rw [hpre]
    exact paramVolume_preimage_stack_mul_left L hL_det A
  let he_homeo : Homeomorph (Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ)
      (Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ) := {
    toEquiv := e
    continuous_toFun := by
      change Continuous fun w : Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ =>
        ((1 / 2 : ℝ) • (w.1 + w.2), (1 / 2 : ℝ) • (w.1 - w.2))
      fun_prop
    continuous_invFun := by
      change Continuous fun w : Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ =>
        (w.1 + w.2, w.1 - w.2)
      fun_prop
  }
  have hloss_bounds : ∀ w : Matrix (Fin H) (Fin N) ℝ × Matrix (Fin H) (Fin N) ℝ,
      2 * indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (e w) ≤ bilinearMLPLoss 0 w ∧
      bilinearMLPLoss 0 w ≤ (2 + (N : ℝ)) * indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (e w) := by
    intro ⟨A, B⟩
    have hsym : (bilinearSymMap A B)ᵀ = bilinearSymMap A B := bilinearSymMap_transpose A B
    have hgb := gaussianQuadPopLoss_eq_integral hsym
    have heq : indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (e (A, B)) =
        frobeniusSq (bilinearSymMap A B) := by
      unfold indefSymLoss
      simp only [e, Equiv.coe_fn_mk, sub_zero, bilinearSymMap_eq_indefSymMap]
    simpa [bilinearMLPLoss, heq, sub_zero] using ⟨hgb.2.1, hgb.2.2⟩
  have hSig0 : HasRealInertiaSignature (0 : Matrix (Fin N) (Fin N) ℝ) 0 0 :=
    ⟨Nat.zero_le N, 1, by simp, by simp [stdInertiaMatrix_zero]⟩
  have hrlct_le : H ≤ N →
      indefSymRlct H H N 0 0 = ((H : ℝ) * (2 * (N : ℝ) - (H : ℝ) + 1)) / 4 := by
    intro hle
    unfold indefSymRlct
    simp only [add_zero, Nat.sub_zero, min_self, max_self, Nat.cast_zero, zero_mul, zero_add]
    rw [min_eq_left hle]
    ring
  have hrlct_gt : N < H →
      indefSymRlct H H N 0 0 = ((N : ℝ) * ((N : ℝ) + 1)) / 4 := by
    intro hgt
    unfold indefSymRlct
    simp only [add_zero, Nat.sub_zero, min_self, max_self, Nat.cast_zero, zero_mul, zero_add]
    rw [min_eq_right hgt.le]
    ring
  have hmult_le : H ≤ N → indefSymMultBox H H N 0 0 = 2 := by
    intro hle; simp [indefSymMultBox, hH, hle]
  have hmult_gt : N < H → indefSymMultBox H H N 0 0 = 1 := by
    intro hgt; have : ¬ H ≤ N := by omega
    simp [indefSymMultBox, this]
  constructor
  · intro W₀ hComp hInt
    have hComp' : IsCompact (e '' W₀) := by
      change IsCompact (he_homeo '' W₀)
      exact hComp.image he_homeo.continuous
    have hInt' : ((0 : Matrix (Fin H) (Fin N) ℝ), (0 : Matrix (Fin H) (Fin N) ℝ)) ∈ interior (e '' W₀) := by
      have he0 : e (0, 0) = (0, 0) := by simp [e]
      rw [← he0]
      change he_homeo (0, 0) ∈ interior (he_homeo '' W₀)
      rw [← he_homeo.image_interior]
      exact Set.mem_image_of_mem he_homeo hInt
    have hZero0 : indefSymMap (0 : Matrix (Fin H) (Fin N) ℝ) (0 : Matrix (Fin H) (Fin N) ℝ) = 0 := by
      simp [indefSymMap]
    have hRank0 : stackedRank ((0 : Matrix (Fin H) (Fin N) ℝ), (0 : Matrix (Fin H) (Fin N) ℝ)) = 0 := by
      unfold stackedRank
      have : stackedMatrix ((0 : Matrix (Fin H) (Fin N) ℝ), (0 : Matrix (Fin H) (Fin N) ℝ)) = 0 := by
        ext x j; cases x <;> rfl
      rw [this, Matrix.rank_zero]
    have hGlobal := nonzeroTarget_global_compact_rlct (p := H) (q := H) (N := N)
      (rPlus := 0) (rMinus := 0) (by omega) hN (Nat.zero_le H) (Nat.zero_le H) hSig0
      hComp' hInt' hZero0 (Or.inr (by omega))
    have hPull : HasVolumeScaling (paramVolume H H N)
        (fun w => indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (e w)) W₀
        (indefSymRlct H H N 0 0) (indefSymMultBox H H N 0 0) := by
      refine hGlobal.of_measure_equiv e (s := |L.det|⁻¹ ^ N)
        (pow_pos (inv_pos.mpr (abs_pos.mpr hL_det)) N) he_meas ?_ (fun _ => rfl)
      ext w
      simp [e.preimage_image]
    have hMLP : HasVolumeScaling (paramVolume H H N) (bilinearMLPLoss 0) W₀
        (indefSymRlct H H N 0 0) (indefSymMultBox H H N 0 0) :=
      hPull.of_loss_equiv (a := 2) (b := 2 + (N : ℝ)) (by norm_num) (by positivity)
        (fun w _ => (hloss_bounds w).1) (fun w _ => (hloss_bounds w).2)
    constructor
    · intro hle; rwa [hrlct_le hle, hmult_le hle] at hMLP
    · intro hgt; rwa [hrlct_gt hgt, hmult_gt hgt] at hMLP
  · intro hle WStar hZeroW hRankW
    have hZero_e : indefSymMap (e WStar).1 (e WStar).2 = 0 := by
      change indefSymMap ((1 / 2 : ℝ) • (WStar.1 + WStar.2)) ((1 / 2 : ℝ) • (WStar.1 - WStar.2)) = 0
      rw [bilinearSymMap_eq_indefSymMap, hZeroW]
    have hMult_e : indefSymMultLoc H H N 0 0 (stackedRank (e WStar)) = 1 := by
      have hr : stackedRank (e WStar) = H := hRankW
      unfold indefSymMultLoc
      simp [hr]
    obtain ⟨ρ₁, hρ₁, hSmall⟩ := nonzeroTarget_small_ball_rlct (p := H) (q := H) (N := N)
      (rPlus := 0) (rMinus := 0) (Nat.zero_le H) (Nat.zero_le H) hSig0 hZero_e
    rw [hrlct_le hle, hMult_e] at hSmall
    have hdist_eq : ∀ w, paramDist (e w) (e WStar) = (1 / Real.sqrt 2) * paramDist w WStar := by
      intro w
      have hsq : frobeniusSq ((e w).1 - (e WStar).1) + frobeniusSq ((e w).2 - (e WStar).2) =
          (1 / 2 : ℝ) * (frobeniusSq (w.1 - WStar.1) + frobeniusSq (w.2 - WStar.2)) := by
        unfold frobeniusSq
        simp only [e, Equiv.coe_fn_mk, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      unfold paramDist
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_ge1 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    refine small_ball_scaling_transport e
      (s := |L.det|⁻¹ ^ N) (C := Real.sqrt 2) (a := (2 + (N : ℝ))⁻¹) (b := (2 : ℝ)⁻¹)
      (pow_pos (inv_pos.mpr (abs_pos.mpr hL_det)) N) hsq2_ge1
      (inv_pos.mpr (by positivity)) (by norm_num) hρ₁ he_meas ?_ ?_ ?_ ?_ hSmall
    · intro w
      rw [hdist_eq w]
      have h1 : 1 / Real.sqrt 2 ≤ Real.sqrt 2 := by
        rw [div_le_iff₀ hsq2_pos, Real.mul_self_sqrt (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h1 (paramDist_nonneg _ _)
    · intro w
      rw [hdist_eq w]
      have : Real.sqrt 2 * (1 / Real.sqrt 2 * paramDist w WStar) = paramDist w WStar := by
        field_simp [hsq2_pos.ne']
      linarith
    · intro w
      rw [inv_mul_le_iff₀ (by positivity)]
      exact (hloss_bounds w).2
    · intro w
      rw [le_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact (hloss_bounds w).1

/-! ### 4. Corollary 1(c): Fixed-Sign Quadratic Neural Network (Theorem 11) -/

/-- Corollary 1(c) (Fixed-Sign Quadratic Neural Network). -/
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
  have hM0_sym : M₀ᵀ = M₀ := hSig.transpose_eq
  have hloss_eq : ∀ w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      2 * indefSymLoss M₀ w ≤ fixedSignQuadNNLoss M₀ w ∧
      fixedSignQuadNNLoss M₀ w ≤ (2 + (N : ℝ)) * indefSymLoss M₀ w := by
    intro w
    have hsym : (indefSymMap w.1 w.2 - M₀)ᵀ = indefSymMap w.1 w.2 - M₀ := by
      rw [Matrix.transpose_sub, indefSymMap_sym, hM0_sym]
    have hgb := gaussianQuadPopLoss_eq_integral hsym
    exact ⟨hgb.2.1, hgb.2.2⟩
  constructor
  · intro W₀ hComp WStar hInt hZero hCond
    have hG := nonzeroTarget_global_compact_rlct hpq hN hrp hrm hSig hComp hInt hZero hCond
    exact hG.of_loss_equiv (a := 2) (b := 2 + (N : ℝ)) (by norm_num) (by positivity)
      (fun w _ => (hloss_eq w).1) (fun w _ => (hloss_eq w).2)
  · intro WStar hZero
    obtain ⟨ρ₀, hρ₀, hSc⟩ := nonzeroTarget_small_ball_rlct hrp hrm hSig hZero
    refine ⟨ρ₀, hρ₀, fun ρ hρ hlt => ?_⟩
    exact (hSc ρ hρ hlt).of_loss_equiv (a := 2) (b := 2 + (N : ℝ)) (by norm_num) (by positivity)
      (fun w _ => (hloss_eq w).1) (fun w _ => (hloss_eq w).2)

/-! ### 5. Corollaries 2 and 3: Algebraic Walls, Separation Ratios, and Non-Monotonicity (Theorems 12–13) -/

/-- Corollary 2 (Exact Real-vs-Half-SymDim Equality Wall and Unbounded Separation Ratios). -/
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
  have hId : ∀ p q N : ℕ,
      4 * indefSymRlct p q N 0 0 - (N : ℝ) * ((N : ℝ) + 1) =
        if min p q ≤ N then
          ((N : ℝ) - (min p q : ℝ)) * ((max p q : ℝ) - (N : ℝ) - 1)
        else 0 := by
    intro p q N
    unfold indefSymRlct
    simp only [add_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
    by_cases hle : min p q ≤ N
    · simp only [hle, ↓reduceIte, min_eq_left hle]
      rw [Nat.cast_min, Nat.cast_max]
      ring
    · simp only [hle, ↓reduceIte, min_eq_right (le_of_not_ge hle)]
      ring
  have hIff : ∀ p q N : ℕ,
      ((N : ℝ) * ((N : ℝ) + 1)) / 4 < indefSymRlct p q N 0 0 ↔
        min p q < N ∧ N + 2 ≤ max p q := by
    intro p q N
    have hdiff : ((N : ℝ) * ((N : ℝ) + 1)) / 4 < indefSymRlct p q N 0 0 ↔
        0 < 4 * indefSymRlct p q N 0 0 - (N : ℝ) * ((N : ℝ) + 1) := by
      constructor <;> intro h <;> linarith
    rw [hdiff, hId p q N]
    by_cases hle : min p q ≤ N
    · simp only [hle, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ (N : ℝ) - (min p q : ℝ) := by
        have : (min p q : ℝ) ≤ (N : ℝ) := by rw [← Nat.cast_min]; exact_mod_cast hle
        linarith
      constructor
      · intro hpos
        have hlt_min : min p q < N := by
          by_contra h
          have heq : min p q = N := by omega
          have heq' : min (p : ℝ) (q : ℝ) = (N : ℝ) := by rw [← Nat.cast_min, heq]
          rw [heq'] at hpos; simp at hpos
        have hpos1 : (0 : ℝ) < (N : ℝ) - (min p q : ℝ) := by
          have : (min p q : ℝ) < (N : ℝ) := by rw [← Nat.cast_min]; exact_mod_cast hlt_min
          linarith
        have hpos2 : (0 : ℝ) < (max p q : ℝ) - (N : ℝ) - 1 := by nlinarith
        have hge : N + 2 ≤ max p q := by
          by_contra h
          have hle1 : max p q ≤ N + 1 := by omega
          have hle1' : (max p q : ℝ) ≤ (N : ℝ) + 1 := by rw [← Nat.cast_max]; exact_mod_cast hle1
          linarith
        exact ⟨hlt_min, hge⟩
      · rintro ⟨hlt_min, hge_max⟩
        have hpos1 : (0 : ℝ) < (N : ℝ) - (min p q : ℝ) := by
          have : (min p q : ℝ) < (N : ℝ) := by rw [← Nat.cast_min]; exact_mod_cast hlt_min
          linarith
        have hpos2 : (0 : ℝ) < (max p q : ℝ) - (N : ℝ) - 1 := by
          have : (N : ℝ) + 2 ≤ (max p q : ℝ) := by rw [← Nat.cast_max]; exact_mod_cast hge_max
          linarith
        exact mul_pos hpos1 hpos2
    · simp only [hle, ↓reduceIte]
      constructor
      · intro h; linarith
      · rintro ⟨hlt, _⟩; omega
  have hRatios : ∀ N H_tot : ℕ, 1 ≤ N → 2 * N ≤ H_tot →
      indefSymRlct (H_tot - N) N N 0 0 = ((N : ℝ) * ((N : ℝ) + 1)) / 4 ∧
      indefSymRlct H_tot 0 N 0 0 / indefSymRlct (H_tot - N) N N 0 0 =
        (H_tot : ℝ) / ((N : ℝ) + 1) ∧
      (2 ≤ N →
        indefSymRlct (H_tot - 1) 1 N 0 0 / indefSymRlct (H_tot - N) N N 0 0 =
          ((H_tot : ℝ) * ((N : ℝ) - 1) + 2) / ((N : ℝ) * ((N : ℝ) + 1))) := by
    intro N H_tot hN h2N
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hBase : indefSymRlct (H_tot - N) N N 0 0 = ((N : ℝ) * ((N : ℝ) + 1)) / 4 := by
      have hmin : min (H_tot - N) N = N := min_eq_right (by omega)
      have h := hId (H_tot - N) N N
      rw [← Nat.cast_min, hmin] at h
      simp only [le_refl, ↓reduceIte, sub_self, zero_mul] at h
      linarith
    have hH0 : indefSymRlct H_tot 0 N 0 0 = ((H_tot : ℝ) * (N : ℝ)) / 4 := by
      unfold indefSymRlct
      simp only [add_zero, Nat.sub_zero, Nat.min_zero, Nat.zero_min,
        Nat.cast_zero, sub_zero, zero_mul, zero_add]
      rw [max_eq_left (Nat.zero_le _)]
    have hR1 : indefSymRlct H_tot 0 N 0 0 / indefSymRlct (H_tot - N) N N 0 0 =
        (H_tot : ℝ) / ((N : ℝ) + 1) := by
      rw [hH0, hBase]
      field_simp [hNpos.ne', hN1pos.ne']
    refine ⟨hBase, hR1, fun hN2 => ?_⟩
    have hH1 : indefSymRlct (H_tot - 1) 1 N 0 0 = ((H_tot : ℝ) * ((N : ℝ) - 1) + 2) / 4 := by
      have hmin : min (H_tot - 1) 1 = 1 := min_eq_right (by omega)
      have hmax : max (H_tot - 1) 1 = H_tot - 1 := max_eq_left (by omega)
      have h := hId (H_tot - 1) 1 N
      rw [← Nat.cast_min, ← Nat.cast_max, hmin, hmax] at h
      have h1N : 1 ≤ N := by omega
      simp only [h1N, ↓reduceIte, Nat.cast_one] at h
      have hsub : ((H_tot - 1 : ℕ) : ℝ) = (H_tot : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub] at h
      linarith
    rw [hH1, hBase]
    field_simp [hNpos.ne', hN1pos.ne']
  refine ⟨hId, hIff, hRatios, ?_⟩
  intro N hN B
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 B * ((N : ℝ) * ((N : ℝ) + 1)))
  let H_tot := max (2 * N) (M + 2)
  have h2N : 2 * N ≤ H_tot := le_max_left _ _
  have hMle : (M : ℝ) + 2 ≤ (H_tot : ℝ) := by exact_mod_cast le_max_right (2 * N) (M + 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  obtain ⟨_, hR1, hR2⟩ := hRatios N H_tot hN h2N
  refine ⟨H_tot, h2N, ?_, ?_⟩
  · rw [hR1, lt_div_iff₀ hN1pos]
    have hB1 : B * ((N : ℝ) + 1) ≤ max 0 B * ((N : ℝ) * ((N : ℝ) + 1)) := by
      calc B * ((N : ℝ) + 1) ≤ max 0 B * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right 0 B) hN1pos.le
        _ = max 0 B * (1 * ((N : ℝ) + 1)) := by ring
        _ ≤ max 0 B * ((N : ℝ) * ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hN1pos.le) (le_max_left 0 B)
    linarith
  · intro hN2
    rw [hR2 hN2, lt_div_iff₀ (mul_pos hNpos hN1pos)]
    have hNm1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hB2 : B * ((N : ℝ) * ((N : ℝ) + 1)) ≤ max 0 B * ((N : ℝ) * ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 B) (mul_pos hNpos hN1pos).le
    have hHge : (H_tot : ℝ) ≤ (H_tot : ℝ) * ((N : ℝ) - 1) := by
      have hnn : (0 : ℝ) ≤ (H_tot : ℝ) := Nat.cast_nonneg H_tot
      nlinarith
    linarith

/-- Corollary 3 (Strict Parameter Non-Monotonicity Under Adding a Negative Neuron). -/
theorem negative_neuron_strict_decrease :
    (∀ p q N : ℕ, N + 2 ≤ p → q < N →
      indefSymRlct p (q + 1) N 0 0 - indefSymRlct p q N 0 0 =
        ((N : ℝ) + 1 - (p : ℝ)) / 4 ∧
      indefSymRlct p (q + 1) N 0 0 < indefSymRlct p q N 0 0) ∧
    (∀ N : ℕ, 1 ≤ N →
      indefSymRlct (N + 1) 0 N 0 0 < indefSymRlct (N + 2) 0 N 0 0 ∧
      indefSymRlct (N + 2) 1 N 0 0 < indefSymRlct (N + 2) 0 N 0 0) := by
  have hStep : ∀ p q N : ℕ, N + 2 ≤ p → q < N →
      indefSymRlct p (q + 1) N 0 0 - indefSymRlct p q N 0 0 =
        ((N : ℝ) + 1 - (p : ℝ)) / 4 ∧
      indefSymRlct p (q + 1) N 0 0 < indefSymRlct p q N 0 0 := by
    intro p q N hp hq
    have h1 := real_gt_half_symDim_iff.1 p (q + 1) N
    have h2 := real_gt_half_symDim_iff.1 p q N
    have hmin1 : min p (q + 1) = q + 1 := min_eq_right (by omega)
    have hmax1 : max p (q + 1) = p := max_eq_left (by omega)
    have hmin2 : min p q = q := min_eq_right (by omega)
    have hmax2 : max p q = p := max_eq_left (by omega)
    rw [← Nat.cast_min, ← Nat.cast_max, hmin1, hmax1] at h1
    have hq1 : q + 1 ≤ N := by omega
    simp only [hq1, ↓reduceIte] at h1
    rw [← Nat.cast_min, ← Nat.cast_max, hmin2, hmax2] at h2
    have hq0 : q ≤ N := by omega
    simp only [hq0, ↓reduceIte] at h2
    have hdiff : indefSymRlct p (q + 1) N 0 0 - indefSymRlct p q N 0 0 =
        ((N : ℝ) + 1 - (p : ℝ)) / 4 := by
      push_cast at h1
      linarith
    have hlt : indefSymRlct p (q + 1) N 0 0 < indefSymRlct p q N 0 0 := by
      have hp' : (N : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    exact ⟨hdiff, hlt⟩
  refine ⟨hStep, fun N hN => ?_⟩
  constructor
  · unfold indefSymRlct
    simp only [add_zero, Nat.sub_zero, Nat.min_zero, Nat.zero_min,
      Nat.cast_zero, sub_zero, zero_mul, zero_add]
    rw [max_eq_left (Nat.zero_le _), max_eq_left (Nat.zero_le _)]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    push_cast
    linarith
  · exact (hStep (N + 2) 0 N (le_refl _) (by omega)).2

/-! ### 6. Corollary 4: Target-Signature Splitting Witnesses (Theorem 14) -/

private lemma stdInertiaMatrix_cube_two {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q) (hrN : rPlus + rMinus ≤ N) :
    HasVolumeScaling (paramVolume p q N)
      (indefSymLoss (p := p) (q := q) (stdInertiaMatrix N rPlus rMinus))
      (paramBox p q N 2)
      (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus) := by
  have hSig : HasRealInertiaSignature (stdInertiaMatrix N rPlus rMinus) rPlus rMinus :=
    ⟨hrN, 1, by simp, by simp⟩
  have hM : (stdInertiaMatrix N rPlus rMinus).IsHermitian :=
    stdInertiaMatrix_isHermitian N rPlus rMinus
  refine nonzeroTarget_cube_rlct hpq hN hrp hrm hSig hM (by norm_num : (0 : ℝ) < 2) fun i => ?_
  -- Every eigenvalue of `stdInertiaMatrix` has `|μ_i| ≤ 1`, so `√|μ_i| ≤ 1 < 2`.
  let O : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hOtO : Oᵀ * O = 1 := by
    simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hO_diag : Oᵀ * stdInertiaMatrix N rPlus rMinus * O = Matrix.diagonal hM.eigenvalues := by
    have hspec := hM.spectral_theorem
    have h1 : stdInertiaMatrix N rPlus rMinus = O * Matrix.diagonal hM.eigenvalues * Oᵀ := by
      simpa [O, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    calc Oᵀ * stdInertiaMatrix N rPlus rMinus * O
        = (Oᵀ * O) * Matrix.diagonal hM.eigenvalues * (Oᵀ * O) := by
          conv_lhs => rw [h1]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hM.eigenvalues := by rw [hOtO, Matrix.one_mul, Matrix.mul_one]
  have hnorm1 : (∑ k : Fin N, (O k i) ^ 2) = 1 := by
    have hii := congr_fun (congr_fun hOtO i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hii
  have heig_eq : hM.eigenvalues i =
      ∑ k : Fin N, (if (k : ℕ) < rPlus then (1 : ℝ) else if (k : ℕ) < rPlus + rMinus then -1 else 0) *
        (O k i) ^ 2 := by
    have hii := congr_fun (congr_fun hO_diag i) i
    rw [Matrix.diagonal_apply_eq] at hii
    rw [← hii]
    simp only [stdInertiaMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ k) h
  have habs_le1 : |hM.eigenvalues i| ≤ 1 := by
    rw [heig_eq]
    calc |∑ k : Fin N, (if (k : ℕ) < rPlus then (1 : ℝ)
            else if (k : ℕ) < rPlus + rMinus then -1 else 0) * (O k i) ^ 2|
        ≤ ∑ k : Fin N, |(if (k : ℕ) < rPlus then (1 : ℝ)
            else if (k : ℕ) < rPlus + rMinus then -1 else 0) * (O k i) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin N, (O k i) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg (O k i))]
          split_ifs <;> simp [sq_nonneg]
      _ = 1 := hnorm1
  have hsq_le1 : Real.sqrt |hM.eigenvalues i| ≤ 1 := by
    calc Real.sqrt |hM.eigenvalues i| ≤ Real.sqrt 1 := Real.sqrt_le_sqrt habs_le1
      _ = 1 := Real.sqrt_one
  linarith

/-- Corollary 4 (Target-Signature Splitting at Fixed Architecture and Fixed Target Rank). -/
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
  have h1r : indefSymRlct 2 2 3 1 1 = 3 := by norm_num [indefSymRlct]
  have h1m : indefSymMultBox 2 2 3 1 1 = 2 := by norm_num [indefSymMultBox]
  have h2r : indefSymRlct 2 2 3 2 0 = 3 := by norm_num [indefSymRlct]
  have h2m : indefSymMultBox 2 2 3 2 0 = 1 := by norm_num [indefSymMultBox]
  have h3r : indefSymRlct 3 3 4 2 1 = 5 := by norm_num [indefSymRlct]
  have h3m : indefSymMultBox 3 3 4 2 1 = 1 := by norm_num [indefSymMultBox]
  have h4r : indefSymRlct 3 3 4 3 0 = 21 / 4 := by norm_num [indefSymRlct]
  have h4m : indefSymMultBox 3 3 4 3 0 = 1 := by norm_num [indefSymMultBox]
  have h5r : indefSymRlct 3 1 2 1 0 = 3 / 2 := by norm_num [indefSymRlct]
  have h5m : indefSymMultBox 3 1 2 1 0 = 1 := by norm_num [indefSymMultBox]
  have h6r : indefSymRlct 3 1 2 0 1 = 7 / 4 := by norm_num [indefSymRlct]
  have h6m : indefSymMultBox 3 1 2 0 1 = 1 := by norm_num [indefSymMultBox]
  refine ⟨⟨h1r, h1m, h2r, h2m, ?_, ?_⟩, ⟨h3r, h3m, h4r, h4m, ?_, ?_⟩, ⟨h5r, h5m, h6r, h6m, ?_, ?_⟩⟩
  · simpa [h1r, h1m] using stdInertiaMatrix_cube_two (p := 2) (q := 2) (N := 3) (rPlus := 1) (rMinus := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [h2r, h2m] using stdInertiaMatrix_cube_two (p := 2) (q := 2) (N := 3) (rPlus := 2) (rMinus := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [h3r, h3m] using stdInertiaMatrix_cube_two (p := 3) (q := 3) (N := 4) (rPlus := 2) (rMinus := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [h4r, h4m] using stdInertiaMatrix_cube_two (p := 3) (q := 3) (N := 4) (rPlus := 3) (rMinus := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [h5r, h5m] using stdInertiaMatrix_cube_two (p := 3) (q := 1) (N := 2) (rPlus := 1) (rMinus := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [h6r, h6m] using stdInertiaMatrix_cube_two (p := 3) (q := 1) (N := 2) (rPlus := 0) (rMinus := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)

end IndefiniteSymmetricRlct
