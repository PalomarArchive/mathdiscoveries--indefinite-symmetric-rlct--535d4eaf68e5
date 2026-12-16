/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`IndefiniteSymmetricRlct.Sanity`)

Affirmative and negative unit tests for all 21 public definitions in `Challenge.lean`,
plus explicit hypothesis-satisfiability (non-vacuity) witnesses for every binder-bearing
compared theorem in `Challenge.lean`.
-/

@[expose] public section

namespace IndefiniteSymmetricRlct.Sanity

open IndefiniteSymmetricRlct MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. `frobeniusSq` affirmative & negative tests -/

theorem frobeniusSq_id_two :
    frobeniusSq (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  simp [frobeniusSq, Matrix.one_apply]

theorem frobeniusSq_id_two_ne_zero :
    frobeniusSq (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  rw [frobeniusSq_id_two]; norm_num

/-! ### 2. `indefSymMap` and `indefSymLoss` affirmative & negative tests -/

theorem indefSymMap_unit_cancel :
    indefSymMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  simp [indefSymMap]

theorem indefSymMap_unit_pos_ne_zero :
    indefSymMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [indefSymMap] at h00

theorem indefSymLoss_zero_at_witness :
    indefSymLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
  simp [indefSymLoss, indefSymMap, frobeniusSq]

theorem indefSymLoss_pos_off_fiber :
    indefSymLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  simp [indefSymLoss, indefSymMap, frobeniusSq]

theorem indefSymLoss_pos_off_fiber_ne_zero :
    indefSymLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ 0 := by
  rw [indefSymLoss_pos_off_fiber]; norm_num

/-! ### 3. `stackedMatrix` and `stackedRank` affirmative & negative tests -/

theorem stackedMatrix_inl_inr :
    stackedMatrix ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) (Sum.inl 0) 0 = 1 ∧
    stackedMatrix ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) (Sum.inr 0) 0 = 0 := by
  exact ⟨by change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1; simp,
    by change (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0; simp⟩

theorem stackedMatrix_inl_ne_zero :
    stackedMatrix ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) (Sum.inl 0) 0 ≠ 0 := by
  rw [stackedMatrix_inl_inr.1]; norm_num

theorem stackedRank_unit_eq_one :
    stackedRank ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  have h := (stackedRank_eq_of_gram_eq (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) rfl).1
  rw [h, Matrix.rank_one, Fintype.card_fin]

theorem stackedRank_zero_ne_one :
    stackedRank ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ 1 := by
  have h : stackedMatrix ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
    ext x j; cases x <;> rfl
  unfold stackedRank
  rw [h, Matrix.rank_zero]
  omega

/-! ### 4. `paramBox`, `paramDist`, `paramFrobBall` affirmative & negative tests -/

theorem zero_mem_paramBox_one :
    ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∈ paramBox 1 1 1 1 := by
  simp [paramBox]

theorem two_not_mem_paramBox_one :
    ((2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∉ paramBox 1 1 1 1 := by
  rintro ⟨h1, _⟩
  have h00 := h1 0 0
  simp at h00

theorem paramDist_unit_zero_eq_one :
    paramDist ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ))
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  simp [paramDist, frobeniusSq]

theorem paramDist_unit_zero_ne_zero :
    paramDist ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ))
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ 0 := by
  rw [paramDist_unit_zero_eq_one]; norm_num

theorem unit_mem_paramFrobBall_one :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∈
      paramFrobBall ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
  simp [paramFrobBall, paramDist_unit_zero_eq_one]

theorem unit_not_mem_paramFrobBall_half :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∉
      paramFrobBall ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) := by
  simp only [paramFrobBall, Set.mem_ofPred_eq, paramDist_unit_zero_eq_one]
  norm_num

/-! ### 5. `lowerRankDist` affirmative & negative tests -/

theorem lowerRankDist_unit_iso_pos :
    0 < lowerRankDist (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hSig : HasRealInertiaSignature (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    ⟨Nat.zero_le 1, 1, by simp, by simp [stdInertiaMatrix]⟩
  have hStr := (nonzeroTarget_local_rlct_stratum (p := 1) (q := 1) (N := 1)
    (rPlus := 0) (rMinus := 0) (by omega) (by omega) (by omega) (by omega) hSig
    (W₀ := (1, 1)) (by simp [indefSymMap])).2
  exact (hStr ⟨by norm_num [indefSymMultBox], by simpa using stackedRank_unit_eq_one⟩).1

theorem lowerRankDist_unit_iso_ne_zero :
    lowerRankDist (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ 0 :=
  ne_of_gt lowerRankDist_unit_iso_pos

theorem lowerRankDist_unit_iso_le_sqrt_two :
    lowerRankDist (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤ Real.sqrt 2 := by
  have hbdd : BddBelow {d : ℝ | ∃ w : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      indefSymMap w.1 w.2 = 0 ∧ stackedRank w < stackedRank ((1 : Matrix (Fin 1) (Fin 1) ℝ),
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      d = paramDist w ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ))} :=
    ⟨0, by rintro d ⟨w, _, _, rfl⟩; exact paramDist_nonneg _ _⟩
  have h0_rank : stackedRank ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
    have h : stackedMatrix ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
      ext x j; cases x <;> rfl
    unfold stackedRank; rw [h, Matrix.rank_zero]
  have hmem : Real.sqrt 2 ∈ {d : ℝ | ∃ w : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      indefSymMap w.1 w.2 = 0 ∧ stackedRank w < stackedRank ((1 : Matrix (Fin 1) (Fin 1) ℝ),
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      d = paramDist w ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ))} := by
    refine ⟨(0, 0), by simp [indefSymMap], by rw [h0_rank, stackedRank_unit_eq_one]; omega, ?_⟩
    simp [paramDist, frobeniusSq]; norm_num
  exact csInf_le hbdd hmem

/-! ### 6. `matrixVolume` and `paramVolume` affirmative & negative tests -/

theorem matrixVolume_box_one_one :
    matrixVolume 1 1 {U : Matrix (Fin 1) (Fin 1) ℝ | ∀ i j, |U i j| ≤ 1} = ENNReal.ofReal 2 := by
  simpa using matrixVolume_box 1 1 (R := 1) (by norm_num)

theorem matrixVolume_box_one_one_ne_zero :
    matrixVolume 1 1 {U : Matrix (Fin 1) (Fin 1) ℝ | ∀ i j, |U i j| ≤ 1} ≠ 0 := by
  rw [matrixVolume_box_one_one]; norm_num

theorem paramVolume_box_one_one_ne_zero :
    paramVolume 1 1 1 (paramBox 1 1 1 1) ≠ 0 := by
  rw [paramVolume_box 1 1 1 (by norm_num)]
  norm_num

/-! ### 7. `indefSymRlct`, `indefSymMultBox`, `indefSymMultLoc` affirmative & negative tests -/

theorem indefSymRlct_and_mult_eval :
    indefSymRlct 2 2 3 1 1 = 3 ∧
    indefSymMultBox 2 2 3 1 1 = 2 ∧
    indefSymMultLoc 2 2 3 1 1 2 = 2 ∧
    indefSymMultLoc 2 2 3 1 1 3 = 1 := by
  norm_num [indefSymRlct, indefSymMultBox, indefSymMultLoc]

theorem indefSymMultLoc_maximal_ne_two :
    indefSymMultLoc 2 2 3 1 1 3 ≠ 2 := by
  norm_num [indefSymMultLoc]

theorem indefSymRlct_two_two_three_ne_zero :
    indefSymRlct 2 2 3 1 1 ≠ 0 := by
  norm_num [indefSymRlct]

theorem indefSymMultBox_two_two_three_ne_one :
    indefSymMultBox 2 2 3 1 1 ≠ 1 := by
  norm_num [indefSymMultBox]

/-! ### 8. `HasVolumeScaling` affirmative & negative tests -/

theorem hasVolumeScaling_psd_one_one :
    HasVolumeScaling (paramVolume 1 0 1)
      (indefSymLoss (p := 1) (q := 0) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (paramBox 1 0 1 1) (1 / 4) 1 := by
  simpa using zeroTarget_psd_base (p := 1) (N := 1) (by omega) (by omega) (R := 1) (by norm_num)

theorem not_hasVolumeScaling_mult_zero :
    ¬ HasVolumeScaling (paramVolume 1 0 1)
      (indefSymLoss (p := 1) (q := 0) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (paramBox 1 0 1 1) (1 / 4) 0 := by
  rintro ⟨hm, _⟩
  omega

theorem not_hasVolumeScaling_empty :
    ¬ HasVolumeScaling (paramVolume 1 0 1)
      (indefSymLoss (p := 1) (q := 0) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      ∅ (1 / 4) 1 := by
  rintro ⟨_, c₁, _, ε₀, hc₁, _, hε₀, _, hvol⟩
  have h := (hvol (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)).1
  simp only [Set.mem_empty_iff_false, false_and, Set.ofPred_false, measure_empty,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  have hpos : 0 < c₁ * (ε₀ / 2) ^ (1 / 4 : ℝ) * (-Real.log (ε₀ / 2)) ^ (1 - 1) := by
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact mul_pos hc₁ (Real.rpow_pos_of_pos (half_pos hε₀) _)
  linarith

/-! ### 9. `stdInertiaMatrix` and `HasRealInertiaSignature` affirmative & negative tests -/

theorem hasRealInertiaSignature_std_one_zero :
    HasRealInertiaSignature (stdInertiaMatrix 2 1 0) 1 0 :=
  ⟨by omega, 1, by simp, by simp⟩

theorem stdInertiaMatrix_one_zero_ne_zero :
    stdInertiaMatrix 2 1 0 ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [stdInertiaMatrix] at h00

theorem not_hasRealInertiaSignature_wrong_inertia :
    ¬ HasRealInertiaSignature (stdInertiaMatrix 2 1 0) 0 1 := by
  intro h
  have huniq := sylvester_inertia_unique hasRealInertiaSignature_std_one_zero h
  omega

theorem not_hasRealInertiaSignature_nonsymmetric :
    ¬ HasRealInertiaSignature (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) 1 0 := by
  intro h
  have hsym := h.transpose_eq
  have h01 := congr_fun (congr_fun hsym 0) 1
  simp [Matrix.transpose_apply] at h01

/-! ### 10. `bilinearSymMap`, `gaussianQuadPopLoss`, `bilinearMLPLoss`, `fixedSignQuadNNLoss` -/

theorem bilinear_and_quad_loss_eval :
    bilinearSymMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
    gaussianQuadPopLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) = 3 ∧
    bilinearMLPLoss (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 3 ∧
    fixedSignQuadNNLoss (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [bilinearSymMap]; norm_num
  · simp [gaussianQuadPopLoss, frobeniusSq, Matrix.trace]; norm_num
  · unfold bilinearMLPLoss
    have h1 : bilinearSymMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [bilinearSymMap]; norm_num
    rw [h1, sub_zero]
    simp [gaussianQuadPopLoss, frobeniusSq, Matrix.trace]; norm_num
  · unfold fixedSignQuadNNLoss
    have h1 : indefSymMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      simp [indefSymMap]
    rw [h1, sub_zero]
    simp [gaussianQuadPopLoss, frobeniusSq, Matrix.trace]; norm_num

theorem bilinearMLPLoss_zero_ne_three :
    bilinearMLPLoss (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ 3 := by
  simp [bilinearMLPLoss, bilinearSymMap, gaussianQuadPopLoss, frobeniusSq, Matrix.trace]

theorem bilinearSymMap_one_ne_zero :
    bilinearSymMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  rw [bilinear_and_quad_loss_eval.1]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

theorem gaussianQuadPopLoss_one_ne_zero :
    gaussianQuadPopLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  rw [bilinear_and_quad_loss_eval.2.1]; norm_num

theorem fixedSignQuadNNLoss_one_ne_zero :
    fixedSignQuadNNLoss (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ 0 := by
  rw [bilinear_and_quad_loss_eval.2.2.2]; norm_num

/-! ### 11. Hypothesis-satisfiability witnesses for every binder-bearing compared theorem -/

theorem zeroTarget_psd_base_nonvacuous :
    ∃ (p N : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ N) (R : ℝ) (_ : 0 < R), True :=
  ⟨1, 1, by omega, by omega, 1, by norm_num, trivial⟩

theorem zeroTarget_global_rlct_nonvacuous :
    ∃ (p q N : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (R : ℝ) (_ : 0 < R), True :=
  ⟨1, 1, 1, by omega, by omega, 1, by norm_num, trivial⟩

theorem nonzeroTarget_zero_rank_classification_nonvacuous :
    ∃ (p q N rPlus rMinus : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (_ : rPlus ≤ p) (_ : rMinus ≤ q)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus rMinus), True :=
  ⟨2, 2, 3, 1, 1, by omega, by omega, by omega, by omega, stdInertiaMatrix 3 1 1,
    ⟨by omega, 1, by simp, by simp⟩, trivial⟩

theorem nonzeroTarget_local_rlct_stratum_nonvacuous :
    ∃ (p q N rPlus rMinus : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (_ : rPlus ≤ p) (_ : rMinus ≤ q)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus rMinus)
      (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)
      (_ : indefSymMap W₀.1 W₀.2 = M₀), True :=
  ⟨1, 1, 1, 0, 0, by omega, by omega, by omega, by omega, 0,
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩, (1, 1), by simp [indefSymMap], trivial⟩

theorem nonzeroTarget_global_compact_rlct_nonvacuous :
    ∃ (p q N rPlus rMinus : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (_ : rPlus ≤ p) (_ : rMinus ≤ q)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus rMinus)
      (W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)) (_ : IsCompact W₀)
      (WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)
      (_ : WStar ∈ interior W₀) (_ : indefSymMap WStar.1 WStar.2 = M₀)
      (_ : indefSymMultBox p q N rPlus rMinus = 1 ∨
        stackedRank WStar < rPlus + rMinus + (q - rMinus)), True :=
  ⟨1, 1, 1, 0, 0, by omega, by omega, by omega, by omega, 0,
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩,
    paramFrobBall (0, 0) 1, isCompact_paramFrobBall (0, 0) 1,
    (0, 0), mem_interior_paramFrobBall (0, 0) (by simp [paramDist_self]),
    by simp [indefSymMap],
    Or.inr (by
      have h : stackedMatrix ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
        ext x j; cases x <;> rfl
      unfold stackedRank; rw [h, Matrix.rank_zero]; omega),
    trivial⟩

theorem nonzeroTarget_cube_rlct_nonvacuous :
    ∃ (p q N rPlus rMinus : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (_ : rPlus ≤ p) (_ : rMinus ≤ q)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus rMinus)
      (hM : M₀.IsHermitian) (R : ℝ) (_ : 0 < R)
      (_ : ∀ i : Fin N, Real.sqrt |hM.eigenvalues i| < R), True := by
  refine ⟨1, 1, 1, 0, 0, by omega, by omega, by omega, by omega, 0,
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩,
    by simp, 1, by norm_num, ?_, trivial⟩
  intro i
  have hM : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by simp
  have h0 : hM.eigenvalues i = 0 := by
    have hspec := hM.spectral_theorem
    let O : Matrix (Fin 1) (Fin 1) ℝ := (hM.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ)
    have hOtO : Oᵀ * O = 1 := by
      simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hdiag : Oᵀ * (0 : Matrix (Fin 1) (Fin 1) ℝ) * O = Matrix.diagonal hM.eigenvalues := by
      have h1 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = O * Matrix.diagonal hM.eigenvalues * Oᵀ := by
        simpa [O, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
      calc Oᵀ * (0 : Matrix (Fin 1) (Fin 1) ℝ) * O
          = (Oᵀ * O) * Matrix.diagonal hM.eigenvalues * (Oᵀ * O) := by
            conv_lhs => rw [h1]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hM.eigenvalues := by rw [hOtO, Matrix.one_mul, Matrix.mul_one]
    have hii := congr_fun (congr_fun hdiag i) i
    simpa using hii.symm
  rw [h0]; simp

theorem nonzeroTarget_maximalRank_compact_rlct_nonvacuous :
    ∃ (p q N rPlus rMinus : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (_ : rPlus ≤ p) (_ : rMinus ≤ q)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus rMinus)
      (_ : indefSymMultBox p q N rPlus rMinus = 2)
      (W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)) (_ : IsCompact W₀)
      (WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)
      (_ : WStar ∈ interior W₀) (_ : indefSymMap WStar.1 WStar.2 = M₀)
      (_ : ∀ W ∈ W₀, indefSymMap W.1 W.2 = M₀ →
        stackedRank W = rPlus + rMinus + (q - rMinus)), True := by
  refine ⟨1, 1, 1, 0, 0, by omega, by omega, by omega, by omega, 0,
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩, by norm_num [indefSymMultBox],
    paramFrobBall (1, 1) (1 / 2), isCompact_paramFrobBall (1, 1) (1 / 2),
    (1, 1), mem_interior_paramFrobBall (1, 1) (by simp [paramDist_self]),
    by simp [indefSymMap], ?_, trivial⟩
  intro W hW hZ
  have hClass := (nonzeroTarget_zero_rank_classification (p := 1) (q := 1) (N := 1)
    (rPlus := 0) (rMinus := 0) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩).1 W hZ
  have hle : stackedRank W ≤ 1 := by simpa using hClass.2
  have hne0 : stackedRank W ≠ 0 := by
    intro h0
    have hW0 : W = (0, 0) := by
      have hst : stackedMatrix W = 0 := by
        have hker : LinearMap.range (stackedMatrix W).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        ext x j
        fin_cases j
        have hcol : (stackedMatrix W).mulVec (Pi.single 0 1) ∈ LinearMap.range (stackedMatrix W).mulVecLin :=
          ⟨Pi.single 0 1, rfl⟩
        rw [hker, Submodule.mem_bot] at hcol
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hcol x
      apply Prod.ext <;> ext i j
      · exact congr_fun (congr_fun hst (Sum.inl i)) j
      · exact congr_fun (congr_fun hst (Sum.inr i)) j
    rw [hW0] at hW
    simp only [paramFrobBall, Set.mem_ofPred_eq, paramDist, frobeniusSq] at hW
    have hsq : Real.sqrt 2 ≤ 1 / 2 := by
      simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq,
        zero_sub, neg_sq, one_pow] at hW
      norm_num at hW
      exact hW
    have : (2 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := by
      calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    norm_num at this
  omega

theorem gaussianQuadPopLoss_eq_integral_nonvacuous :
    ∃ (N : ℕ) (Δ : Matrix (Fin N) (Fin N) ℝ) (_ : Δᵀ = Δ), True :=
  ⟨1, 1, Matrix.transpose_one, trivial⟩

theorem psdGram_exact_rlct_nonvacuous :
    ∃ (p N rPlus : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ N) (_ : rPlus ≤ p)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus 0)
      (W₀ : Set (Matrix (Fin p) (Fin N) ℝ)) (_ : IsCompact W₀)
      (UStar : Matrix (Fin p) (Fin N) ℝ) (_ : UStar ∈ interior W₀)
      (_ : UStarᵀ * UStar = M₀), True :=
  ⟨1, 1, 0, by omega, by omega, by omega, 0,
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩,
    {U | ∀ i j, |U i j| ≤ 1},
    by
      have hsub : {U : Matrix (Fin 1) (Fin 1) ℝ | ∀ i j, |U i j| ≤ 1} =
          Prod.fst '' paramBox 1 0 1 1 := by
        ext U; simp [paramBox]
      rw [hsub]; exact (isCompact_paramBox 1 0 1 1).image continuous_fst,
    0,
    by
      refine mem_interior.mpr ⟨{U | ∀ i j, |U i j| < 1}, fun U hU i j => (hU i j).le, ?_, ?_⟩
      · have : {U : Matrix (Fin 1) (Fin 1) ℝ | ∀ i j, |U i j| < 1} =
            {U | |U 0 0| < 1} := by ext U; simp [Fin.forall_fin_one]
        rw [this]
        exact isOpen_lt (continuous_abs.comp ((continuous_apply 0).comp (continuous_apply 0)))
          continuous_const
      · simp,
    by simp, trivial⟩

theorem bilinearMLP_exact_rlct_nonvacuous :
    ∃ (H N : ℕ) (_ : 1 ≤ H) (_ : 1 ≤ N), True :=
  ⟨1, 1, by omega, by omega, trivial⟩

theorem fixedSignQuadNN_exact_rlct_nonvacuous :
    ∃ (p q N rPlus rMinus : ℕ) (_ : 1 ≤ p + q) (_ : 1 ≤ N) (_ : rPlus ≤ p) (_ : rMinus ≤ q)
      (M₀ : Matrix (Fin N) (Fin N) ℝ) (_ : HasRealInertiaSignature M₀ rPlus rMinus), True :=
  ⟨1, 1, 1, 0, 0, by omega, by omega, by omega, by omega, 0,
    ⟨by omega, 1, by simp, by simp [stdInertiaMatrix]⟩, trivial⟩

end IndefiniteSymmetricRlct.Sanity
