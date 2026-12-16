/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.LinearAlgebra

/-!
# Zero-Target Global RLCT and Multiplicity (`IndefiniteSymmetricRlct.ZeroTarget`)

Proves the exact two-sided Lebesgue sublevel volume scaling of `K_{p,q,0}(U, V) = ‖Uᵀ U - Vᵀ V‖_F²`
on centered cubes `[-R, R]^{(p+q) × N}` and centered Frobenius balls `B_ρ(0)` for all `p, q, N`:
- Stage 1: Base cases (`N = 0`, `p = q = 0`, and pure PSD `q = 0` via Cauchy-Schwarz, proving
  `zeroTarget_psd_base`).
- Stage 2: Strong induction on `N` via `ℓ^∞` pyramid slicing (upper bound), interior-cone slicing
  (lower bound eliminating `q = 1 < p` face pinching), fixed-fiber Householder alignment,
  unclipped Euclidean shell bounds, and the 1D radial integral resonance dichotomy, proving
  `zeroTarget_global_rlct` and `zeroTarget_origin_ball_rlct`.
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory Set
open scoped Matrix ENNReal

/-! ### 1. Zero-target sublevel volume, homogeneity, symmetry, and algebraic recurrences -/

/-- Sublevel volume of `K_{p,q,0}` on the centered coordinate cube `[-R, R]^{(p+q) × N}`. -/
noncomputable def zeroVol (p q N : ℕ) (R ε : ℝ) : ℝ≥0∞ :=
  paramVolume p q N {w ∈ paramBox p q N R |
    indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε}

instance sigmaFinite_paramVolume (p q N : ℕ) : SigmaFinite (paramVolume p q N) := by
  unfold paramVolume; infer_instance

lemma measure_prod_smul_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    μ.prod (c • ν) = c • μ.prod ν := by
  have : SigmaFinite (c • ν) := sigmaFinite_smul_of_ne_top ν hc
  ext s hs
  rw [Measure.prod_apply hs, Measure.smul_apply, Measure.prod_apply hs, smul_eq_mul]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul' c _ hc

lemma continuous_indefSymLoss {p q N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (indefSymLoss (p := p) (q := q) M₀) := by
  have hU : ∀ (k : Fin p) (i : Fin N),
      Continuous (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.1 k i) :=
    fun k i => (continuous_apply i).comp ((continuous_apply k).comp continuous_fst)
  have hV : ∀ (k : Fin q) (i : Fin N),
      Continuous (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.2 k i) :=
    fun k i => (continuous_apply i).comp ((continuous_apply k).comp continuous_snd)
  unfold indefSymLoss frobeniusSq indefSymMap
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have he : Continuous fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ =>
      (w.1ᵀ * w.1 - w.2ᵀ * w.2 - M₀) i j := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Continuous.sub (Continuous.sub ?_ ?_) continuous_const
    · exact continuous_finsetSum _ fun k _ => (hU k i).mul (hU k j)
    · exact continuous_finsetSum _ fun k _ => (hV k i).mul (hV k j)
  exact he.pow 2

lemma measurable_indefSymLoss {p q N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (indefSymLoss (p := p) (q := q) M₀) := by
  have hU : ∀ (k : Fin p) (i : Fin N),
      Measurable (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.1 k i) :=
    fun k i => (Matrix.measurable_apply (i := k) (j := i)).comp measurable_fst
  have hV : ∀ (k : Fin q) (i : Fin N),
      Measurable (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.2 k i) :=
    fun k i => (Matrix.measurable_apply (i := k) (j := i)).comp measurable_snd
  unfold indefSymLoss frobeniusSq indefSymMap
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have he : Measurable fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ =>
      (w.1ᵀ * w.1 - w.2ᵀ * w.2 - M₀) i j := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Measurable.sub (Measurable.sub ?_ ?_) measurable_const
    · exact Finset.measurable_sum _ fun k _ => (hU k i).mul (hU k j)
    · exact Finset.measurable_sum _ fun k _ => (hV k i).mul (hV k j)
  exact he.pow_const 2

lemma measurableSet_paramBox (p q N : ℕ) (R : ℝ) : MeasurableSet (paramBox p q N R) := by
  have h1 : MeasurableSet {w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ |
      ∀ i j, |w.1 i j| ≤ R} := by
    rw [show {w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ | ∀ i j, |w.1 i j| ≤ R} =
        ⋂ i, ⋂ j, {w | |w.1 i j| ≤ R} by ext; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le
        (continuous_abs.measurable.comp ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst))
        measurable_const
  have h2 : MeasurableSet {w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ |
      ∀ i j, |w.2 i j| ≤ R} := by
    rw [show {w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ | ∀ i j, |w.2 i j| ≤ R} =
        ⋂ i, ⋂ j, {w | |w.2 i j| ≤ R} by ext; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le
        (continuous_abs.measurable.comp ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd))
        measurable_const
  exact h1.inter h2

lemma indefSymLoss_zero_smul {p q N : ℕ} (r : ℝ)
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (r • w.1, r • w.2) =
      r ^ 4 * indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w := by
  have hmap : indefSymMap (r • w.1) (r • w.2) = r ^ 2 • indefSymMap w.1 w.2 := by
    simp only [indefSymMap, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sq, smul_sub]
  unfold indefSymLoss
  rw [sub_zero, sub_zero, hmap, frobeniusSq_smul]
  ring

lemma indefSymLoss_zero_swap {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (w.2, w.1) =
      indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w := by
  unfold indefSymLoss indefSymMap
  rw [sub_zero, sub_zero, ← neg_sub (w.1ᵀ * w.1), frobeniusSq_neg]

lemma zeroVol_scale (p q N : ℕ) {R ε : ℝ} (hR : 0 < R) :
    zeroVol p q N R ε = ENNReal.ofReal (R ^ ((p + q) * N)) * zeroVol p q N 1 (ε / R ^ 4) := by
  unfold zeroVol
  have hpre : {w ∈ paramBox p q N R | indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε} =
      (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ =>
        (R⁻¹ • w.1, R⁻¹ • w.2)) ⁻¹'
        {w ∈ paramBox p q N 1 | indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε / R ^ 4} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, paramBox, Matrix.smul_apply, smul_eq_mul,
      abs_mul, abs_inv, abs_of_pos hR, indefSymLoss_zero_smul]
    have hR4 : 0 < R ^ 4 := pow_pos hR 4
    have h1 : (∀ i j, |w.1 i j| ≤ R) ↔ (∀ i j, R⁻¹ * |w.1 i j| ≤ 1) := by
      refine forall₂_congr fun i j => ?_
      rw [inv_mul_le_iff₀ hR, mul_one]
    have h2 : (∀ i j, |w.2 i j| ≤ R) ↔ (∀ i j, R⁻¹ * |w.2 i j| ≤ 1) := by
      refine forall₂_congr fun i j => ?_
      rw [inv_mul_le_iff₀ hR, mul_one]
    have h3 : indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε ↔
        (R⁻¹) ^ 4 * indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε / R ^ 4 := by
      rw [inv_pow, div_eq_inv_mul]
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr hR4)).symm
    exact and_congr (and_congr h1 h2) h3
  rw [hpre, paramVolume_smul (inv_ne_zero hR.ne'), abs_inv, inv_inv, abs_of_pos hR]

lemma zeroVol_swap (p q N : ℕ) (R ε : ℝ) :
    zeroVol p q N R ε = zeroVol q p N R ε := by
  unfold zeroVol
  have hmp : MeasurePreserving
      (MeasurableEquiv.prodComm :
        (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ≃ᵐ
        (Matrix (Fin q) (Fin N) ℝ × Matrix (Fin p) (Fin N) ℝ))
      (paramVolume p q N) (paramVolume q p N) :=
    measurePreserving_paramVolume_swap p q N
  have hpre : {w ∈ paramBox p q N R | indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε} =
      MeasurableEquiv.prodComm ⁻¹'
        {w ∈ paramBox q p N R | indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε} := by
    ext ⟨U, V⟩
    change ((∀ i j, |U i j| ≤ R) ∧ (∀ i j, |V i j| ≤ R)) ∧
        indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (U, V) ≤ ε ↔
      ((∀ i j, |V i j| ≤ R) ∧ (∀ i j, |U i j| ≤ R)) ∧
        indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) (V, U) ≤ ε
    rw [indefSymLoss_zero_swap (U, V)]
    tauto
  rw [hpre]
  exact hmp.measure_preimage_equiv _

lemma indefSymRlct_zero_swap (p q N : ℕ) :
    indefSymRlct p q N 0 0 = indefSymRlct q p N 0 0 := by
  simp [indefSymRlct, max_comm, min_comm]

lemma indefSymMultBox_zero_swap (p q N : ℕ) :
    indefSymMultBox p q N 0 0 = indefSymMultBox q p N 0 0 := by
  unfold indefSymMultBox
  simp only [Nat.sub_zero]
  by_cases h : p = q
  · subst h; simp
  · have h' : q ≠ p := Ne.symm h
    simp [h, h']

lemma indefSymRlct_zero_q0 (p N : ℕ) :
    indefSymRlct p 0 N 0 0 = ((p : ℝ) * (N : ℝ)) / 4 := by
  simp [indefSymRlct]

lemma indefSymMultBox_zero_q0 (p N : ℕ) :
    indefSymMultBox p 0 N 0 0 = 1 := by
  simp [indefSymMultBox]

lemma indefSymRlct_zero_N0 (p q : ℕ) :
    indefSymRlct p q 0 0 0 = 0 := by
  simp [indefSymRlct]

lemma indefSymMultBox_zero_N0 (p q : ℕ) :
    indefSymMultBox p q 0 0 0 = 1 := by
  unfold indefSymMultBox
  simp only [Nat.sub_zero, add_zero, Nat.le_zero]
  split_ifs <;> omega

lemma indefSymRlct_zero_nonneg (p q N : ℕ) :
    0 ≤ indefSymRlct p q N 0 0 := by
  unfold indefSymRlct
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
  have h1 : ((min (min p q) N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast min_le_right _ _
  have h2 : ((min (min p q) N : ℕ) : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast le_trans (min_le_left _ _) min_le_max
  have h3 : (0 : ℝ) ≤ ((min (min p q) N : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma indefSymRlct_zero_step (p q n : ℕ) :
    indefSymRlct (p + 1) (q + 1) (n + 1) 0 0 =
      ((n + 1 : ℕ) : ℝ) / 2 + indefSymRlct p q n 0 0 := by
  unfold indefSymRlct
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
  have hmax : max (p + 1) (q + 1) = max p q + 1 := by omega
  have hk : min (min (p + 1) (q + 1)) (n + 1) = min (min p q) n + 1 := by omega
  rw [hmax, hk]
  push_cast
  ring

lemma indefSymMultBox_zero_step_zero (n : ℕ) :
    indefSymMultBox 1 1 (n + 1) 0 0 = 2 ∧ indefSymMultBox 0 0 n 0 0 = 1 := by
  simp [indefSymMultBox]

lemma indefSymMultBox_zero_step_ne {p q n : ℕ} (h : ¬ (p = 0 ∧ q = 0)) :
    indefSymMultBox (p + 1) (q + 1) (n + 1) 0 0 = indefSymMultBox p q n 0 0 := by
  unfold indefSymMultBox
  simp only [Nat.add_zero, Nat.sub_zero]
  by_cases hpq : p = q
  · subst hpq
    have hp1 : 1 ≤ p := by omega
    by_cases hpn : p ≤ n
    · have h1 : p + 1 ≤ n + 1 := by omega
      simp [hp1, hpn, h1]
    · have h1 : ¬ p + 1 ≤ n + 1 := by omega
      simp [hp1, hpn, h1]
  · simp [hpq]

lemma radial_gap_nat (p q n : ℕ) :
    ∃ α : ℕ,
      (((p + 1 + (q + 1)) * (n + 1) : ℕ) : ℝ) -
        4 * indefSymRlct (p + 1) (q + 1) (n + 1) 0 0 = (α : ℝ) ∧
      (α = 0 ↔ p = 0 ∧ q = 0) := by
  set P := max (p + 1) (q + 1)
  set Q := min (p + 1) (q + 1)
  set N := n + 1
  have hPQ : P + Q = (p + 1) + (q + 1) := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hN1 : 1 ≤ N := by omega
  by_cases hQN : Q ≤ N
  · refine ⟨Q * (P - 1), ?_, ?_⟩
    · unfold indefSymRlct
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
      have hk : min (min (p + 1) (q + 1)) (n + 1) = Q := Nat.min_eq_left hQN
      have hmax : max (p + 1) (q + 1) = P := rfl
      rw [hk, hmax]
      rw [← hPQ]
      have hP1 : 1 ≤ P := by omega
      have hcast : ((Q * (P - 1) : ℕ) : ℝ) = (Q : ℝ) * ((P : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hP1, Nat.cast_one]
      rw [hcast]
      push_cast
      ring
    · constructor
      · intro h0
        have hP1 : P - 1 = 0 := by
          rcases Nat.mul_eq_zero.mp h0 with hQ0 | hP0
          · omega
          · exact hP0
        omega
      · rintro ⟨rfl, rfl⟩; simp [P, Q]
  · refine ⟨N * (P + Q - N - 1), ?_, ?_⟩
    · unfold indefSymRlct
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
      have hk : min (min (p + 1) (q + 1)) (n + 1) = N := Nat.min_eq_right (by omega)
      have hmax : max (p + 1) (q + 1) = P := rfl
      rw [hk, hmax]
      rw [← hPQ]
      have hcast : ((N * (P + Q - N - 1) : ℕ) : ℝ) = (N : ℝ) * ((P : ℝ) + (Q : ℝ) - (N : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add P Q, Nat.cast_one]
      rw [hcast]
      push_cast
      ring
    · constructor
      · intro h0; exfalso
        have hpos : 0 < N * (P + Q - N - 1) := Nat.mul_pos hN1 (by omega)
        omega
      · rintro ⟨rfl, rfl⟩; exfalso; omega

/-! ### 2. Stage 1: Base Cases (`N = 0`, `p = q = 0`, and `q = 0` PSD Gram) -/

lemma zeroVol_N0 (p q : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    zeroVol p q 0 R ε = 1 := by
  unfold zeroVol
  have huniv : {w ∈ paramBox p q 0 R | indefSymLoss (0 : Matrix (Fin 0) (Fin 0) ℝ) w ≤ ε} =
      Set.univ := by
    ext w
    simp [paramBox, indefSymLoss, frobeniusSq, hε]
  rw [huniv, paramVolume, ← Set.univ_prod_univ, Measure.prod_prod,
    matrixVolume_univ_zero_cols, matrixVolume_univ_zero_cols, mul_one]

lemma zeroVol_p0_q0 (N : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    zeroVol 0 0 N R ε = 1 := by
  unfold zeroVol
  have huniv : {w ∈ paramBox 0 0 N R | indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε} =
      Set.univ := by
    ext w
    simp [paramBox, indefSymLoss, indefSymMap, frobeniusSq, hε]
  rw [huniv, paramVolume, ← Set.univ_prod_univ, Measure.prod_prod,
    matrixVolume_univ_zero_rows, mul_one]

/-- Euclidean ball volume in `Matrix (Fin p) (Fin N) ℝ` with respect to `frobeniusSq`. -/
lemma matrixVolume_frobeniusSq_le (p N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    matrixVolume p N {U : Matrix (Fin p) (Fin N) ℝ | frobeniusSq U ≤ r ^ 2} =
      ENNReal.ofReal (r ^ (p * N) * unitBallVolReal (p * N)) := by
  rw [matrixVolume_apply]
  let e1 : (Fin p → Fin N → ℝ) ≃ᵐ (Fin p × Fin N → ℝ) := (piCurryME (Fin p) (Fin N)).symm
  let e2 : (Fin p × Fin N → ℝ) ≃ᵐ (Fin (p * N) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (p * N) => ℝ) finProdFinEquiv
  have hmp1 : MeasurePreserving e1 volume volume := (volume_preserving_piCurry (Fin p) (Fin N)).symm
  have hmp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (p * N) => (volume : Measure ℝ))
      finProdFinEquiv
  have hmp : MeasurePreserving (e1.trans e2) volume volume := hmp2.comp hmp1
  have hpre : Matrix.of ⁻¹' {U : Matrix (Fin p) (Fin N) ℝ | frobeniusSq U ≤ r ^ 2} =
      (e1.trans e2) ⁻¹' {v : Fin (p * N) → ℝ | vecNormSq v ≤ r ^ 2} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.trans_apply]
    have hnorm : frobeniusSq (Matrix.of f) = vecNormSq (e2 (e1 f)) := by
      rw [frobeniusSq, ← Finset.sum_product', Finset.univ_product_univ]
      refine Fintype.sum_equiv finProdFinEquiv _ _ fun idx => ?_
      simp [e2, e1, piCurryME, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hnorm]
  rw [hpre, hmp.measure_preimage_equiv, volume_vecNormSq_le (p * N) hr]

/-- Cauchy-Schwarz sandwich for pure PSD Gram loss `‖Uᵀ U‖_F²`:
`‖U‖_F⁴ / N ≤ ‖Uᵀ U‖_F² ≤ ‖U‖_F⁴`. -/
lemma psd_gram_cauchy_schwarz {p N : ℕ} (U : Matrix (Fin p) (Fin N) ℝ) :
    (frobeniusSq U) ^ 2 ≤ (N : ℝ) * frobeniusSq (Uᵀ * U) ∧
    frobeniusSq (Uᵀ * U) ≤ (frobeniusSq U) ^ 2 := by
  constructor
  · have hcs : (∑ j : Fin N, vecNormSq (fun i => U i j)) ^ 2 ≤
        (N : ℝ) * ∑ j : Fin N, (vecNormSq (fun i => U i j)) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ => (1 : ℝ)) (fun j => vecNormSq (fun i => U i j))
      simpa [Finset.sum_const, Finset.card_fin] using h
    have hdiag : ∑ j : Fin N, (vecNormSq (fun i => U i j)) ^ 2 ≤ frobeniusSq (Uᵀ * U) := by
      unfold frobeniusSq
      refine Finset.sum_le_sum fun j _ => ?_
      have hjj : (Uᵀ * U) j j = vecNormSq (fun i => U i j) := by
        simp [vecNormSq, Matrix.mul_apply, sq]
      rw [← hjj]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ((Uᵀ * U) j k)) (Finset.mem_univ j)
    rw [frobeniusSq_eq_sum_cols]
    exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg N))
  · calc frobeniusSq (Uᵀ * U)
        = ∑ i : Fin N, ∑ j : Fin N, (dotProduct (fun r => U r i) (fun r => U r j)) ^ 2 := by
          simp [frobeniusSq, Matrix.mul_apply, dotProduct]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            vecNormSq (fun r => U r i) * vecNormSq (fun r => U r j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            dotProduct_sq_le_vecNormSq_mul _ _
      _ = (∑ i : Fin N, vecNormSq (fun r => U r i)) *
          (∑ j : Fin N, vecNormSq (fun r => U r j)) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (frobeniusSq U) ^ 2 := by rw [frobeniusSq_eq_sum_cols, sq]

/-- Base case (`q = 0`, `M₀ = 0`): exact volume scaling with RLCT `p N / 4` and multiplicity `1`. -/
theorem zeroTarget_psd_base {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    HasVolumeScaling (paramVolume p 0 N)
      (indefSymLoss (p := p) (q := 0) (0 : Matrix (Fin N) (Fin N) ℝ))
      (paramBox p 0 N R) (((p : ℝ) * (N : ℝ)) / 4) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let c₁ := unitBallVolReal (p * N)
  let c₂ := (N : ℝ) ^ (((p : ℝ) * (N : ℝ)) / 4) * unitBallVolReal (p * N)
  have hc₁ : 0 < c₁ := unitBallVolReal_pos (p * N)
  have hc12 : c₁ ≤ c₂ := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((p : ℝ) * (N : ℝ)) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    exact le_mul_of_one_le_left hc₁.le h1
  let ε₀ := min (1 / 4) (R ^ 4)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (pow_pos hR 4)
  have hε1 : ε₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨le_rfl, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, fun ε hε hlt => ?_⟩
  have hmp := measurePreserving_pairZero p N
  have hvol_eq : paramVolume p 0 N
      {w ∈ paramBox p 0 N R | indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε} =
      matrixVolume p N {U : Matrix (Fin p) (Fin N) ℝ |
        (∀ i j, |U i j| ≤ R) ∧ frobeniusSq (Uᵀ * U) ≤ ε} := by
    have hmeas : MeasurableSet {w ∈ paramBox p 0 N R |
        indefSymLoss (0 : Matrix (Fin N) (Fin N) ℝ) w ≤ ε} :=
      (measurableSet_paramBox p 0 N R).inter
        (measurableSet_le (measurable_indefSymLoss 0) measurable_const)
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
    congr 1
    ext U
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, paramBox, indefSymLoss, indefSymMap, sub_zero]
    have h0 : (0 : Matrix (Fin 0) (Fin N) ℝ)ᵀ * (0 : Matrix (Fin 0) (Fin N) ℝ) = 0 :=
      Matrix.mul_zero _
    rw [h0, sub_zero]
    simp
  rw [hvol_eq]
  have hεR : ε ≤ R ^ 4 := (lt_of_lt_of_le hlt (min_le_right _ _)).le
  have hr1_eq : (ε ^ ((1 : ℝ) / 4)) ^ (p * N) = ε ^ (((p : ℝ) * (N : ℝ)) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, Nat.cast_mul]; ring_nf
  have hr2_eq : ((N * ε) ^ ((1 : ℝ) / 4)) ^ (p * N) =
      (N : ℝ) ^ (((p : ℝ) * (N : ℝ)) / 4) * ε ^ (((p : ℝ) * (N : ℝ)) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul,
      Real.mul_rpow hNpos.le hε.le]
    ring_nf
  simp only [Nat.sub_self, pow_zero, mul_one]
  constructor
  · have hsub : {U : Matrix (Fin p) (Fin N) ℝ | frobeniusSq U ≤ (ε ^ ((1 : ℝ) / 4)) ^ 2} ⊆
        {U : Matrix (Fin p) (Fin N) ℝ | (∀ i j, |U i j| ≤ R) ∧ frobeniusSq (Uᵀ * U) ≤ ε} := by
      intro U hU
      have hsq2 : (ε ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ε := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
      rw [Set.mem_ofPred_eq, hsq2] at hU
      refine ⟨fun i j => ?_, ?_⟩
      · have hij : (U i j) ^ 2 ≤ Real.sqrt ε := (sq_entry_le_frobeniusSq U i j).trans hU
        have hsqrtR : Real.sqrt ε ≤ R ^ 2 := by
          rw [Real.sqrt_le_left (sq_nonneg R)]; linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring]
        nlinarith [sq_abs (U i j), abs_nonneg (U i j)]
      · calc frobeniusSq (Uᵀ * U) ≤ (frobeniusSq U) ^ 2 := (psd_gram_cauchy_schwarz U).2
          _ ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (frobeniusSq_nonneg U) hU 2
          _ = ε := Real.sq_sqrt hε.le
    calc ENNReal.ofReal (c₁ * ε ^ (((p : ℝ) * (N : ℝ)) / 4))
        = ENNReal.ofReal ((ε ^ ((1 : ℝ) / 4)) ^ (p * N) * unitBallVolReal (p * N)) := by
          rw [hr1_eq]; congr 1; ring
      _ = matrixVolume p N {U : Matrix (Fin p) (Fin N) ℝ |
            frobeniusSq U ≤ (ε ^ ((1 : ℝ) / 4)) ^ 2} :=
          (matrixVolume_frobeniusSq_le p N (Real.rpow_nonneg hε.le _)).symm
      _ ≤ matrixVolume p N {U : Matrix (Fin p) (Fin N) ℝ |
            (∀ i j, |U i j| ≤ R) ∧ frobeniusSq (Uᵀ * U) ≤ ε} := measure_mono hsub
  · have hsub : {U : Matrix (Fin p) (Fin N) ℝ |
          (∀ i j, |U i j| ≤ R) ∧ frobeniusSq (Uᵀ * U) ≤ ε} ⊆
        {U : Matrix (Fin p) (Fin N) ℝ | frobeniusSq U ≤ ((N * ε) ^ ((1 : ℝ) / 4)) ^ 2} := by
      intro U ⟨_, hK⟩
      have hsq2 : ((N * ε) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (N * ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [Set.mem_ofPred_eq, hsq2]
      have hcs := (psd_gram_cauchy_schwarz U).1
      have hle : (frobeniusSq U) ^ 2 ≤ (N : ℝ) * ε :=
        hcs.trans (mul_le_mul_of_nonneg_left hK hNpos.le)
      rw [Real.le_sqrt (frobeniusSq_nonneg U) (by positivity)]
      exact hle
    calc matrixVolume p N {U : Matrix (Fin p) (Fin N) ℝ |
            (∀ i j, |U i j| ≤ R) ∧ frobeniusSq (Uᵀ * U) ≤ ε}
        ≤ matrixVolume p N {U : Matrix (Fin p) (Fin N) ℝ |
            frobeniusSq U ≤ ((N * ε) ^ ((1 : ℝ) / 4)) ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal (((N * ε) ^ ((1 : ℝ) / 4)) ^ (p * N) * unitBallVolReal (p * N)) :=
          matrixVolume_frobeniusSq_le p N (Real.rpow_nonneg (by positivity) _)
      _ = ENNReal.ofReal (c₂ * ε ^ (((p : ℝ) * (N : ℝ)) / 4)) := by
          rw [hr2_eq]; congr 1; ring

/-! ### 3. Stage 2: Lead-Entry Coordinate Splitting & Rest-Coordinate Measure -/

/-- Remaining coordinates after splitting off `U 0 0`, grouped as
`((u', v), (U₂, V₂))` for clean Fubini peeling of outer `(u', v)` and inner `(U₂, V₂)`. -/
abbrev RestParam (p q n : ℕ) :=
  ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) ×
    (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ)

/-- Canonical product Lebesgue measure on `RestParam p q n`. -/
noncomputable def restVolume (p q n : ℕ) : Measure (RestParam p q n) :=
  ((volume : Measure (Fin p → ℝ)).prod (volume : Measure (Fin (q + 1) → ℝ))).prod
    ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))

instance sigmaFinite_restVolume (p q n : ℕ) : SigmaFinite (restVolume p q n) := by
  unfold restVolume; infer_instance

/-- Reusable measurable equivalence swapping the first two of a right-nested triple:
`α × (β × γ) ≃ᵐ β × (α × γ)`. -/
def prodSwapMidME (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    (α × (β × γ)) ≃ᵐ (β × (α × γ)) :=
  MeasurableEquiv.prodAssoc.symm.trans <|
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl γ)).trans <|
      MeasurableEquiv.prodAssoc

lemma measurePreserving_prodSwapMid {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    [SFinite μa] [SFinite μb] [SFinite μc] :
    MeasurePreserving (prodSwapMidME α β γ) (μa.prod (μb.prod μc)) (μb.prod (μa.prod μc)) :=
  (MeasureTheory.measurePreserving_prodAssoc μb μa μc).comp <|
    ((Measure.measurePreserving_swap (μ := μa) (ν := μb)).prod (MeasurePreserving.id μc)).comp
      (MeasureTheory.measurePreserving_prodAssoc μa μb μc).symm

/-- Reusable measurable equivalence rearranging `((a, b), (c, d)) ≃ᵐ ((c, a), (b, d))`. -/
def prodFourSwapME (α β γ δ : Type*)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    ((α × β) × (γ × δ)) ≃ᵐ ((γ × α) × (β × δ)) :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl α).prodCongr (prodSwapMidME β γ δ)).trans <|
      MeasurableEquiv.prodAssoc.symm.trans <|
        MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (β × δ))

lemma measurePreserving_prodFourSwap {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (prodFourSwapME α β γ δ)
      ((μa.prod μb).prod (μc.prod μd)) ((μc.prod μa).prod (μb.prod μd)) :=
  ((Measure.measurePreserving_swap (μ := μa) (ν := μc)).prod (MeasurePreserving.id _)).comp <|
    (MeasureTheory.measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp <|
      ((MeasurePreserving.id μa).prod (measurePreserving_prodSwapMid μb μc μd)).comp
        (MeasureTheory.measurePreserving_prodAssoc μa μb (μc.prod μd))

/-- Measure-preserving equivalence splitting `(U, V)` into `(U 0 0, ((u', v), (U₂, V₂)))`. -/
def splitLeadEntryEquiv (p q n : ℕ) :
    (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) ≃ᵐ
      ℝ × RestParam p q n :=
  let e1 := (splitFirstColEquiv (p + 1) n).prodCongr (splitFirstColEquiv (q + 1) n)
  let e2 := (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).prodCongr
      (MeasurableEquiv.refl (Matrix (Fin (p + 1)) (Fin n) ℝ))).prodCongr
    (MeasurableEquiv.refl ((Fin (q + 1) → ℝ) × Matrix (Fin (q + 1)) (Fin n) ℝ)))
  let e3 : ((ℝ × (Fin p → ℝ)) × Matrix (Fin (p + 1)) (Fin n) ℝ) ×
        ((Fin (q + 1) → ℝ) × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
      (ℝ × (Fin p → ℝ)) × (Matrix (Fin (p + 1)) (Fin n) ℝ ×
        ((Fin (q + 1) → ℝ) × Matrix (Fin (q + 1)) (Fin n) ℝ)) :=
    MeasurableEquiv.prodAssoc
  let e4 : (ℝ × (Fin p → ℝ)) × (Matrix (Fin (p + 1)) (Fin n) ℝ ×
        ((Fin (q + 1) → ℝ) × Matrix (Fin (q + 1)) (Fin n) ℝ)) ≃ᵐ
      ℝ × ((Fin p → ℝ) × (Matrix (Fin (p + 1)) (Fin n) ℝ ×
        ((Fin (q + 1) → ℝ) × Matrix (Fin (q + 1)) (Fin n) ℝ))) :=
    MeasurableEquiv.prodAssoc
  let e5 := (MeasurableEquiv.refl ℝ).prodCongr <|
    ((MeasurableEquiv.refl (Fin p → ℝ)).prodCongr
      (prodSwapMidME (Matrix (Fin (p + 1)) (Fin n) ℝ) (Fin (q + 1) → ℝ)
        (Matrix (Fin (q + 1)) (Fin n) ℝ))).trans
      MeasurableEquiv.prodAssoc.symm
  e1.trans (e2.trans (e3.trans (e4.trans e5)))

lemma splitLeadEntryEquiv_apply {p q n : ℕ}
    (w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) :
    splitLeadEntryEquiv p q n w =
      (w.1 0 0,
        ((fun i : Fin p => w.1 i.succ 0, fun i : Fin (q + 1) => w.2 i 0),
          (Matrix.of fun i j => w.1 i j.succ, Matrix.of fun i j => w.2 i j.succ))) := by
  rfl

lemma splitLeadEntryEquiv_symm_apply {p q n : ℕ} (r : ℝ) (z : RestParam p q n) :
    (splitLeadEntryEquiv p q n).symm (r, z) =
      ((splitFirstColEquiv (p + 1) n).symm (Fin.cons r z.1.1, z.2.1),
       (splitFirstColEquiv (q + 1) n).symm (z.1.2, z.2.2)) := by
  apply (splitLeadEntryEquiv p q n).injective
  rw [MeasurableEquiv.apply_symm_apply, splitLeadEntryEquiv_apply]
  simp only [splitFirstColEquiv_symm_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext <;> ext i j <;> rfl

lemma measurePreserving_splitLeadEntry (p q n : ℕ) :
    MeasurePreserving (splitLeadEntryEquiv p q n)
      (paramVolume (p + 1) (q + 1) (n + 1)) (volume.prod (restVolume p q n)) := by
  have h1 := (measurePreserving_splitFirstCol (p + 1) n).prod
    (measurePreserving_splitFirstCol (q + 1) n)
  have h2 := ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).prod
    (MeasurePreserving.id (matrixVolume (p + 1) n))).prod
    (MeasurePreserving.id ((volume : Measure (Fin (q + 1) → ℝ)).prod (matrixVolume (q + 1) n)))
  have h3 := MeasureTheory.measurePreserving_prodAssoc
    ((volume : Measure ℝ).prod (volume : Measure (Fin p → ℝ)))
    (matrixVolume (p + 1) n)
    ((volume : Measure (Fin (q + 1) → ℝ)).prod (matrixVolume (q + 1) n))
  have h4 := MeasureTheory.measurePreserving_prodAssoc
    (volume : Measure ℝ)
    (volume : Measure (Fin p → ℝ))
    ((matrixVolume (p + 1) n).prod
      ((volume : Measure (Fin (q + 1) → ℝ)).prod (matrixVolume (q + 1) n)))
  have hSwapMid := measurePreserving_prodSwapMid
    (matrixVolume (p + 1) n)
    (volume : Measure (Fin (q + 1) → ℝ))
    (matrixVolume (q + 1) n)
  have h5 := (MeasurePreserving.id (volume : Measure ℝ)).prod <|
    (MeasureTheory.measurePreserving_prodAssoc
      (volume : Measure (Fin p → ℝ))
      (volume : Measure (Fin (q + 1) → ℝ))
      ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))).symm.comp
      ((MeasurePreserving.id (volume : Measure (Fin p → ℝ))).prod hSwapMid)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Scalar dilation on `RestParam p q n`. -/
def smulRest {p q n : ℕ} (r : ℝ) (z : RestParam p q n) : RestParam p q n :=
  ((r • z.1.1, r • z.1.2), (r • z.2.1, r • z.2.2))

lemma splitLeadEntryEquiv_symm_smul {p q n : ℕ} (r : ℝ) (z : RestParam p q n) :
    (splitLeadEntryEquiv p q n).symm (r, smulRest r z) =
      (r • ((splitLeadEntryEquiv p q n).symm (1, z)).1,
       r • ((splitLeadEntryEquiv p q n).symm (1, z)).2) := by
  apply (splitLeadEntryEquiv p q n).injective
  rw [MeasurableEquiv.apply_symm_apply, splitLeadEntryEquiv_apply]
  apply Prod.ext
  · simp [splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply]
  · apply Prod.ext
    · apply Prod.ext <;> funext i <;>
        simp [splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply, smulRest]
    · apply Prod.ext <;> ext i j <;>
        simp [splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply, smulRest]

lemma volume_preimage_smul_vec (m : ℕ) {r : ℝ} (hr : r ≠ 0) (s : Set (Fin m → ℝ)) :
    volume ((fun v : Fin m → ℝ => r • v) ⁻¹' s) =
      ENNReal.ofReal (|r|⁻¹ ^ m) * volume s := by
  let f : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := r • LinearMap.id
  have hdet : LinearMap.det f = r ^ m := by
    simp [f, LinearMap.det_smul]
  have hne : LinearMap.det f ≠ 0 := by rw [hdet]; exact pow_ne_zero m hr
  have hpre : (fun v : Fin m → ℝ => r • v) ⁻¹' s = (f : (Fin m → ℝ) → (Fin m → ℝ)) ⁻¹' s := rfl
  rw [hpre]
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (Fin m → ℝ)) hne s
  simpa [hdet, abs_inv, abs_pow, inv_pow] using h

lemma restVolume_preimage_smul (p q n : ℕ) {r : ℝ} (hr : 0 < r) (s : Set (RestParam p q n)) :
    restVolume p q n (smulRest r⁻¹ ⁻¹' s) =
      ENNReal.ofReal (r ^ ((p + 1 + (q + 1)) * (n + 1) - 1)) * restVolume p q n s := by
  have hdim : p + (q + 1) + ((p + 1) * n + (q + 1) * n) =
      (p + 1 + (q + 1)) * (n + 1) - 1 := by
    have hge : 1 ≤ (p + 1 + (q + 1)) * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
    zify [hge]
    ring
  -- Construct the measurable map scaling each factor and push forward `restVolume`
  have hmap_vec : ∀ m : ℕ,
      Measure.map (fun v : Fin m → ℝ => r⁻¹ • v) (volume : Measure (Fin m → ℝ)) =
        ENNReal.ofReal (r ^ m) • (volume : Measure (Fin m → ℝ)) := by
    intro m
    ext t ht
    rw [Measure.map_apply (continuous_const_smul r⁻¹).measurable ht, Measure.smul_apply,
      smul_eq_mul, volume_preimage_smul_vec m (inv_ne_zero hr.ne'), abs_inv, inv_inv, abs_of_pos hr]
  have hmap_mat : ∀ m k : ℕ,
      Measure.map (fun M : Matrix (Fin m) (Fin k) ℝ => r⁻¹ • M) (matrixVolume m k) =
        ENNReal.ofReal (r ^ (m * k)) • matrixVolume m k := by
    intro m k
    ext t ht
    rw [Measure.map_apply (continuous_const_smul r⁻¹).measurable ht, Measure.smul_apply,
      smul_eq_mul, matrixVolume_smul (inv_ne_zero hr.ne'), abs_inv, inv_inv, abs_of_pos hr]
  let f1 : (Fin p → ℝ) × (Fin (q + 1) → ℝ) → (Fin p → ℝ) × (Fin (q + 1) → ℝ) :=
    Prod.map (fun v => r⁻¹ • v) (fun v => r⁻¹ • v)
  let f2 : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ →
      Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ :=
    Prod.map (fun M => r⁻¹ • M) (fun M => r⁻¹ • M)
  have hmeas_smul : Measurable (smulRest (p := p) (q := q) (n := n) r⁻¹) := by
    have h1 : Measurable f1 := (continuous_const_smul r⁻¹).measurable.prodMap
      (continuous_const_smul r⁻¹).measurable
    have h2 : Measurable f2 := (continuous_const_smul r⁻¹).measurable.prodMap
      (continuous_const_smul r⁻¹).measurable
    exact h1.prodMap h2
  have hmap1 : Measure.map f1
      ((volume : Measure (Fin p → ℝ)).prod (volume : Measure (Fin (q + 1) → ℝ))) =
      ENNReal.ofReal (r ^ (p + (q + 1))) •
        ((volume : Measure (Fin p → ℝ)).prod (volume : Measure (Fin (q + 1) → ℝ))) := by
    have : SigmaFinite (ENNReal.ofReal (r ^ p) • (volume : Measure (Fin p → ℝ))) :=
      sigmaFinite_smul_of_ne_top _ ENNReal.ofReal_ne_top
    rw [← Measure.map_prod_map _ _ (continuous_const_smul r⁻¹).measurable
      (continuous_const_smul r⁻¹).measurable, hmap_vec p, hmap_vec (q + 1),
      measure_prod_smul_right _ _ ENNReal.ofReal_ne_top, Measure.prod_smul_left, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← pow_add, add_comm (q + 1) p]
  have hmap2 : Measure.map f2
      ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n)) =
      ENNReal.ofReal (r ^ ((p + 1) * n + (q + 1) * n)) •
        ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n)) := by
    have : SigmaFinite (ENNReal.ofReal (r ^ ((p + 1) * n)) • matrixVolume (p + 1) n) :=
      sigmaFinite_smul_of_ne_top _ ENNReal.ofReal_ne_top
    rw [← Measure.map_prod_map _ _ (continuous_const_smul r⁻¹).measurable
      (continuous_const_smul r⁻¹).measurable, hmap_mat (p + 1) n, hmap_mat (q + 1) n,
      measure_prod_smul_right _ _ ENNReal.ofReal_ne_top, Measure.prod_smul_left, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_comm (r ^ ((q + 1) * n)), ← pow_add]
  have hmap_all : Measure.map (smulRest (p := p) (q := q) (n := n) r⁻¹) (restVolume p q n) =
      ENNReal.ofReal (r ^ ((p + 1 + (q + 1)) * (n + 1) - 1)) • restVolume p q n := by
    have hf : (smulRest (p := p) (q := q) (n := n) r⁻¹) = Prod.map f1 f2 := rfl
    have hf1 : Measurable f1 := (continuous_const_smul r⁻¹).measurable.prodMap
      (continuous_const_smul r⁻¹).measurable
    have hf2 : Measurable f2 := (continuous_const_smul r⁻¹).measurable.prodMap
      (continuous_const_smul r⁻¹).measurable
    have : SigmaFinite (ENNReal.ofReal (r ^ (p + (q + 1))) •
        ((volume : Measure (Fin p → ℝ)).prod (volume : Measure (Fin (q + 1) → ℝ)))) :=
      sigmaFinite_smul_of_ne_top _ ENNReal.ofReal_ne_top
    unfold restVolume
    rw [hf, ← Measure.map_prod_map _ _ hf1 hf2, hmap1, hmap2,
      measure_prod_smul_right _ _ ENNReal.ofReal_ne_top, Measure.prod_smul_left, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_comm (r ^ ((p + 1) * n + (q + 1) * n)),
      ← pow_add, hdim]
  -- Evaluate on arbitrary `s` using `MeasurableEquiv` for `smulRest r⁻¹`
  let e : RestParam p q n ≃ᵐ RestParam p q n := {
    toFun := smulRest r⁻¹
    invFun := smulRest r
    left_inv := fun z => by
      simp [smulRest, smul_smul, hr.ne']
    right_inv := fun z => by
      simp [smulRest, smul_smul, hr.ne']
    measurable_toFun := hmeas_smul
    measurable_invFun :=
      ((continuous_const_smul r).measurable.prodMap (continuous_const_smul r).measurable).prodMap
        ((continuous_const_smul r).measurable.prodMap (continuous_const_smul r).measurable)
  }
  have h1 : restVolume p q n (smulRest r⁻¹ ⁻¹' s) = Measure.map e (restVolume p q n) s :=
    (e.map_apply s).symm
  rw [h1]
  change Measure.map (smulRest r⁻¹) (restVolume p q n) s = _
  rw [hmap_all, Measure.smul_apply, smul_eq_mul]

/-! ### 4. Face Upper Bound and Lower Cone Face Bound -/

/-- Upper face set on `U 0 0 = 1` with all remaining entries in `[-1, 1]` and loss `≤ δ`. -/
def upperFaceSet (p q n : ℕ) (δ : ℝ) : Set (RestParam p q n) :=
  {z | (∀ i, |z.1.1 i| ≤ 1) ∧ (∀ i, |z.1.2 i| ≤ 1) ∧
    (∀ i j, |z.2.1 i j| ≤ 1) ∧ (∀ i j, |z.2.2 i j| ≤ 1) ∧
    indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      ((splitLeadEntryEquiv p q n).symm (1, z)) ≤ δ}

lemma measurableSet_upperFaceSet (p q n : ℕ) (δ : ℝ) :
    MeasurableSet (upperFaceSet p q n δ) := by
  have hm1 : MeasurableSet {z : RestParam p q n | ∀ i, |z.1.1 i| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i, |z.1.1 i| ≤ 1} = ⋂ i, {z | |z.1.1 i| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))
        measurable_const
  have hm2 : MeasurableSet {z : RestParam p q n | ∀ i, |z.1.2 i| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i, |z.1.2 i| ≤ 1} = ⋂ i, {z | |z.1.2 i| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
        measurable_const
  have hm3 : MeasurableSet {z : RestParam p q n | ∀ i j, |z.2.1 i j| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i j, |z.2.1 i j| ≤ 1} =
        ⋂ i, ⋂ j, {z | |z.2.1 i j| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le
        (continuous_abs.measurable.comp
          ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_fst.comp measurable_snd)))
        measurable_const
  have hm4 : MeasurableSet {z : RestParam p q n | ∀ i j, |z.2.2 i j| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i j, |z.2.2 i j| ≤ 1} =
        ⋂ i, ⋂ j, {z | |z.2.2 i j| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le
        (continuous_abs.measurable.comp
          ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_snd.comp measurable_snd)))
        measurable_const
  have hm5 : MeasurableSet {z : RestParam p q n |
      indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        ((splitLeadEntryEquiv p q n).symm (1, z)) ≤ δ} := by
    have hm : Measurable (fun z : RestParam p q n =>
        indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          ((splitLeadEntryEquiv p q n).symm (1, z))) :=
      (measurable_indefSymLoss 0).comp
        ((splitLeadEntryEquiv p q n).symm.measurable.comp (measurable_const.prodMk measurable_id))
    exact measurableSet_le hm measurable_const
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter hm5)))

/-- Repaired upper face bound: for all `p, q, n : ℕ`, there exist constants
`C_face > 0` and `C_res > 0` such that for all `0 < δ ≤ 1 / 4`,
`restVolume (upperFaceSet p q n δ) ≤ C_face * δ^{(n+1)/2} * zeroVol p q n 1 (C_res * δ)`. -/
lemma upperFaceVol_le (p q n : ℕ) :
    ∃ C_face C_res : ℝ, 0 < C_face ∧ 0 < C_res ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        restVolume p q n (upperFaceSet p q n δ) ≤
          ENNReal.ofReal (C_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            zeroVol p q n 1 (C_res * δ) := by
  let L : ℝ := max (Real.sqrt ((p + 1 : ℕ) : ℝ)) (Real.sqrt ((q + 1 : ℕ) : ℝ))
  have hL1 : 1 ≤ L := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos p)
      _ ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let C₁ : ℝ := (Real.sqrt (((p + 1) * n : ℕ) : ℝ) + Real.sqrt (((q + 1) * n : ℕ) : ℝ)) *
      (1 + Real.sqrt (((q + 1) * n : ℕ) : ℝ))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let C_res : ℝ := (1 + C₁) ^ 2 / L ^ 4
  have hCres_pos : 0 < C_res := div_pos (sq_pos_of_pos (by linarith)) (pow_pos hL_pos 4)
  -- Unclipped shell bound on `[1/2, (p + 1) + 1/2]` in dimension `q + 1`
  obtain ⟨cSh1, cSh2, hcSh1, hcSh12, hSh⟩ := volume_vecNormSq_shell_bounds (q := q + 1)
    (Nat.succ_pos q) (A := 1 / 2) (B := ((p + 1 : ℕ) : ℝ) + 1 / 2)
    (by norm_num) (by have : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have hcSh2_pos : 0 < cSh2 := hcSh1.trans_le hcSh12
  let C_fiber : ℝ := (2 * Real.sqrt ((q + 1 : ℕ) : ℝ)) ^ n * unitBallVolReal n * L ^ ((p + q) * n)
  have hCfib_pos : 0 < C_fiber :=
    mul_pos (mul_pos (pow_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))) n)
      (unitBallVolReal_pos n)) (pow_pos hL_pos _)
  let C_face : ℝ := (2 : ℝ) ^ p * (2 * cSh2) * C_fiber
  have hCface_pos : 0 < C_face :=
    mul_pos (mul_pos (pow_pos two_pos p) (mul_pos two_pos hcSh2_pos)) hCfib_pos
  refine ⟨C_face, C_res, hCface_pos, hCres_pos, fun δ hδ hδ4 => ?_⟩
  set t := Real.sqrt δ
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hδ
  have ht_half : t ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; exact hδ4
  have ht_sq : t ^ 2 = δ := Real.sq_sqrt hδ.le
  have ht_pow : t * t ^ n = δ ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    simp only [t]
    rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    ring_nf
  -- Apply Tonelli (`Measure.prod_apply`) separating outer `(u', v)` and inner `(U₂, V₂)`
  unfold restVolume
  rw [Measure.prod_apply (measurableSet_upperFaceSet p q n δ)]
  -- For each fixed `(u', v)`, bound the fiber volume
  have hfiber : ∀ uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ),
      ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
        (Prod.mk uv ⁻¹' upperFaceSet p q n δ) ≤
        if (∀ i, |uv.1 i| ≤ 1) ∧
            vecNormSq (Fin.cons 1 uv.1) - t ≤ vecNormSq uv.2 ∧
            vecNormSq uv.2 ≤ vecNormSq (Fin.cons 1 uv.1) + t then
          ENNReal.ofReal (t ^ n * C_fiber) * zeroVol p q n 1 (C_res * δ)
        else 0 := by
    intro ⟨u', v⟩
    set u : Fin (p + 1) → ℝ := Fin.cons 1 u'
    set a := Real.sqrt (vecNormSq u)
    set b := Real.sqrt (vecNormSq v)
    have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
    have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
    split_ifs with hadm
    · rcases hadm with ⟨hu', hsh_lo, hsh_hi⟩
      have ha_ge1 : 1 ≤ a := by
        have h1 : 1 ≤ vecNormSq u := by
          have := sq_apply_le_vecNormSq u 0
          simpa [u, Fin.cons_zero] using this
        rw [Real.le_sqrt (by norm_num) (vecNormSq_nonneg u)]; norm_num; exact h1
      have ha_le : a ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := by
        apply Real.sqrt_le_sqrt
        have hsum : vecNormSq u ≤ ((p + 1 : ℕ) : ℝ) := by
          simp only [vecNormSq, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
          have hrest : ∑ i : Fin p, (u' i) ^ 2 ≤ (p : ℝ) := by
            calc ∑ i : Fin p, (u' i) ^ 2 ≤ ∑ _i : Fin p, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  nlinarith [sq_abs (u' i), hu' i, abs_nonneg (u' i)]
              _ = (p : ℝ) := by simp
          push_cast; linarith
        exact hsum
      have hb_pos : 0 < b := by
        have h1 : 1 / 2 ≤ vecNormSq v := by
          have : 1 ≤ vecNormSq u := by nlinarith [ha_ge1, ha2]
          linarith
        exact Real.sqrt_pos.mpr (by linarith)
      have hab_diff : |b - a| ≤ t := by
        have hsq_diff : |b ^ 2 - a ^ 2| ≤ t := by
          rw [hb2, ha2, abs_le]; constructor <;> linarith
        have hfac : |b ^ 2 - a ^ 2| = |b - a| * (b + a) := by
          have hba : 0 < b + a := by linarith
          rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_of_pos hba]
        have h1 : 1 ≤ b + a := by linarith
        nlinarith [abs_nonneg (b - a)]
      -- Fixed orthogonal alignment `Q_u = householderMat u`, `Q_v = householderMat v`
      set Qu := householderMat u
      set Qv := householderMat v
      have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
      have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v
      -- Measure-preserving equivalence `(U₂, V₂) ↦ ((x, T), (y, S))`
      let eRow : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
          (((Fin n → ℝ) × Matrix (Fin p) (Fin n) ℝ) ×
           ((Fin n → ℝ) × Matrix (Fin q) (Fin n) ℝ)) :=
        (splitFirstRowEquiv p n).prodCongr (splitFirstRowEquiv q n)
      have hmp_row : MeasurePreserving eRow
          ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
          ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n))) :=
        (measurePreserving_splitFirstRow p n).prod (measurePreserving_splitFirstRow q n)
      -- First apply fixed orthogonal matrices `(Qu * ·, Qv * ·)` (measure-preserving!)
      have horth_eq : ∀ s : Set (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ),
          ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
            ((fun UV => (Qu * UV.1, Qv * UV.2)) ⁻¹' s) =
          ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n)) s := by
        intro s
        have hmpU : MeasurePreserving (fun U₂ => Qu * U₂) (matrixVolume (p + 1) n) (matrixVolume (p + 1) n) := by
          have hmeas : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
            rw [Matrix.measurable_iff]
            intro i j
            simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
          refine ⟨hmeas, ?_⟩
          ext A hA
          rw [Measure.map_apply hmeas hA, matrixVolume_preimage_orth_left Qu hQu]
        have hmpV : MeasurePreserving (fun V₂ => Qv * V₂) (matrixVolume (q + 1) n) (matrixVolume (q + 1) n) := by
          have hmeas : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂) := by
            rw [Matrix.measurable_iff]
            intro i j
            simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
          refine ⟨hmeas, ?_⟩
          ext A hA
          rw [Measure.map_apply hmeas hA, matrixVolume_preimage_orth_left Qv hQv]
        -- Build the `MeasurableEquiv` for `(Qu * ·, Qv * ·)` so `measure_preimage_equiv` applies to all `s`
        have hQuQt : Qu * Quᵀ = 1 := householderMat_mul_transpose_self u
        have hQvQt : Qv * Qvᵀ = 1 := householderMat_mul_transpose_self v
        let eQ : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
            (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) := {
          toFun := fun UV => (Qu * UV.1, Qv * UV.2)
          invFun := fun UV => (Quᵀ * UV.1, Qvᵀ * UV.2)
          left_inv := fun UV => by simp [← Matrix.mul_assoc, hQu, hQv]
          right_inv := fun UV => by simp [← Matrix.mul_assoc, hQuQt, hQvQt]
          measurable_toFun := hmpU.measurable.prodMap hmpV.measurable
          measurable_invFun := by
            have hm1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Quᵀ * U₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            have hm2 : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qvᵀ * V₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            exact hm1.prodMap hm2
        }
        have hmp_eQ : MeasurePreserving eQ
            ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
            ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n)) :=
          hmpU.prod hmpV
        exact hmp_eQ.measure_preimage_equiv s
      -- Target decoupled set in `((x, T), (y, S))` coordinates:
      let targetSet : Set (((Fin n → ℝ) × Matrix (Fin p) (Fin n) ℝ) ×
          ((Fin n → ℝ) × Matrix (Fin q) (Fin n) ℝ)) :=
        {p' | (∀ j, |p'.2.1 j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)) ∧
              vecNormSq (a • p'.1.1 - b • p'.2.1) ≤ t ^ 2 ∧
              (p'.1.2, p'.2.2) ∈ paramBox p q n L ∧
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) (p'.1.2, p'.2.2) ≤ (1 + C₁) ^ 2 * δ}
      -- Show the original fiber is contained in the preimage of `targetSet` under `eRow ∘ (Qu, Qv)`
      have hsub : Prod.mk (u', v) ⁻¹' upperFaceSet p q n δ ⊆
          (fun UV => (Qu * UV.1, Qv * UV.2)) ⁻¹' (eRow ⁻¹' targetSet) := by
        rintro ⟨U₂, V₂⟩ hmem
        rcases hmem with ⟨_, _, hU₂, hV₂, hloss⟩
        change (∀ j, |(splitFirstRowEquiv q n (Qv * V₂)).1 j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)) ∧
          vecNormSq (a • (splitFirstRowEquiv p n (Qu * U₂)).1 -
            b • (splitFirstRowEquiv q n (Qv * V₂)).1) ≤ t ^ 2 ∧
          ((splitFirstRowEquiv p n (Qu * U₂)).2, (splitFirstRowEquiv q n (Qv * V₂)).2) ∈
            paramBox p q n L ∧
          indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ)
            ((splitFirstRowEquiv p n (Qu * U₂)).2, (splitFirstRowEquiv q n (Qv * V₂)).2) ≤
            (1 + C₁) ^ 2 * δ
        set x := (splitFirstRowEquiv p n (Qu * U₂)).1
        set T := (splitFirstRowEquiv p n (Qu * U₂)).2
        set y := (splitFirstRowEquiv q n (Qv * V₂)).1
        set S := (splitFirstRowEquiv q n (Qv * V₂)).2
        -- Column norm bounds preserved by `Qu, Qv`
        have hcolU : ∀ j : Fin n, vecNormSq (fun i => (Qu * U₂) i j) ≤ ((p + 1 : ℕ) : ℝ) := by
          intro j
          have h1 : (fun i => (Qu * U₂) i j) = Qu.mulVec (fun i => U₂ i j) := by
            funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [h1, vecNormSq_orth_mulVec Qu hQu]
          calc vecNormSq (fun i => U₂ i j) ≤ ∑ _i : Fin (p + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                nlinarith [sq_abs (U₂ i j), hU₂ i j, abs_nonneg (U₂ i j)]
            _ = ((p + 1 : ℕ) : ℝ) := by simp
        have hcolV : ∀ j : Fin n, vecNormSq (fun i => (Qv * V₂) i j) ≤ ((q + 1 : ℕ) : ℝ) := by
          intro j
          have h1 : (fun i => (Qv * V₂) i j) = Qv.mulVec (fun i => V₂ i j) := by
            funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [h1, vecNormSq_orth_mulVec Qv hQv]
          calc vecNormSq (fun i => V₂ i j) ≤ ∑ _i : Fin (q + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                nlinarith [sq_abs (V₂ i j), hV₂ i j, abs_nonneg (V₂ i j)]
            _ = ((q + 1 : ℕ) : ℝ) := by simp
        have hx_le : ∀ j : Fin n, |x j| ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := by
          intro j
          have h1 : (x j) ^ 2 ≤ ((p + 1 : ℕ) : ℝ) := by
            have := sq_apply_le_vecNormSq (fun i => (Qu * U₂) i j) 0
            exact this.trans (hcolU j)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        have hy_le : ∀ j : Fin n, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ) := by
          intro j
          have h1 : (y j) ^ 2 ≤ ((q + 1 : ℕ) : ℝ) := by
            have := sq_apply_le_vecNormSq (fun i => (Qv * V₂) i j) 0
            exact this.trans (hcolV j)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        have hTS_box : (T, S) ∈ paramBox p q n L := by
          refine ⟨fun i j => ?_, fun i j => ?_⟩
          · have h1 : (T i j) ^ 2 ≤ ((p + 1 : ℕ) : ℝ) := by
              have := sq_apply_le_vecNormSq (fun r => (Qu * U₂) r j) i.succ
              simpa [T, splitFirstRowEquiv_apply] using this.trans (hcolU j)
            calc |T i j| = Real.sqrt ((T i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
              _ ≤ L := le_max_left _ _
          · have h1 : (S i j) ^ 2 ≤ ((q + 1 : ℕ) : ℝ) := by
              have := sq_apply_le_vecNormSq (fun r => (Qv * V₂) r j) i.succ
              simpa [S, splitFirstRowEquiv_apply] using this.trans (hcolV j)
            calc |S i j| = Real.sqrt ((S i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((q + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
              _ ≤ L := le_max_right _ _
        -- Use `indefSymLoss_zero_aligned`
        have haligned := indefSymLoss_zero_aligned u U₂ v V₂
        rw [splitLeadEntryEquiv_symm_apply] at hloss
        change indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          ((splitFirstColEquiv (p + 1) n).symm (u, U₂),
           (splitFirstColEquiv (q + 1) n).symm (v, V₂)) ≤ δ at hloss
        rw [haligned] at hloss
        have hxy_sq : vecNormSq (a • x - b • y) ≤ t ^ 2 := by
          have h1 : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) :=
            frobeniusSq_nonneg _
          have h3 : 0 ≤ vecNormSq (a • x - b • y) := vecNormSq_nonneg _
          linarith
        have hblock_sq : frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) ≤ t ^ 2 := by
          have h1 : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ vecNormSq (a • x - b • y) := vecNormSq_nonneg _
          linarith
        have hx_norm : Real.sqrt (vecNormSq x) ≤ Real.sqrt (((p + 1) * n : ℕ) : ℝ) := by
          apply Real.sqrt_le_sqrt
          calc vecNormSq x ≤ ∑ _j : Fin n, ((p + 1 : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 := sq_apply_le_vecNormSq (fun r => (Qu * U₂) r j) 0
                exact h1.trans (hcolU j)
            _ = (((p + 1) * n : ℕ) : ℝ) := by simp; ring
        have hy_norm : Real.sqrt (vecNormSq y) ≤ Real.sqrt (((q + 1) * n : ℕ) : ℝ) := by
          apply Real.sqrt_le_sqrt
          calc vecNormSq y ≤ ∑ _j : Fin n, ((q + 1 : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 := sq_apply_le_vecNormSq (fun r => (Qv * V₂) r j) 0
                exact h1.trans (hcolV j)
            _ = (((q + 1) * n : ℕ) : ℝ) := by simp; ring
        have hxy_diff : Real.sqrt (vecNormSq (x - y)) ≤
            t * (1 + Real.sqrt (((q + 1) * n : ℕ) : ℝ)) := by
          have hident : a • (x - y) = (a • x - b • y) + (b - a) • y := by
            ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
          have ha_mul : a * Real.sqrt (vecNormSq (x - y)) = Real.sqrt (vecNormSq (a • (x - y))) := by
            rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (by linarith)]
          have htri : Real.sqrt (vecNormSq (a • (x - y))) ≤
              Real.sqrt (vecNormSq (a • x - b • y)) + Real.sqrt (vecNormSq ((b - a) • y)) := by
            rw [hident]; exact sqrt_vecNormSq_add_le _ _
          have h1 : Real.sqrt (vecNormSq (a • x - b • y)) ≤ t :=
            Real.sqrt_le_iff.mpr ⟨ht_pos.le, hxy_sq⟩
          have h2 : Real.sqrt (vecNormSq ((b - a) • y)) ≤ t * Real.sqrt (((q + 1) * n : ℕ) : ℝ) := by
            rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
            exact mul_le_mul hab_diff hy_norm (Real.sqrt_nonneg _) ht_pos.le
          have h3 : 1 * Real.sqrt (vecNormSq (x - y)) ≤ a * Real.sqrt (vecNormSq (x - y)) :=
            mul_le_mul_of_nonneg_right ha_ge1 (Real.sqrt_nonneg _)
          linarith
        have hrank1 : Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤ C₁ * t := by
          calc Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y))
              ≤ (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) :=
                frobeniusSq_vecMulVec_sub_le x y
            _ ≤ (Real.sqrt (((p + 1) * n : ℕ) : ℝ) + Real.sqrt (((q + 1) * n : ℕ) : ℝ)) *
                  (t * (1 + Real.sqrt (((q + 1) * n : ℕ) : ℝ))) :=
                mul_le_mul (add_le_add hx_norm hy_norm) hxy_diff (Real.sqrt_nonneg _) (by positivity)
            _ = C₁ * t := by simp only [C₁]; ring
        have hres_loss : indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) (T, S) ≤ (1 + C₁) ^ 2 * δ := by
          have hdecomp : Tᵀ * T - Sᵀ * S =
              (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) -
              (Matrix.vecMulVec x x - Matrix.vecMulVec y y) := by abel
          have hsqrt : Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S)) ≤ (1 + C₁) * t := by
            rw [hdecomp]
            have h1 : Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤ t :=
              Real.sqrt_le_iff.mpr ⟨ht_pos.le, hblock_sq⟩
            linarith [sqrt_frobeniusSq_sub_le
              (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y)
              (Matrix.vecMulVec x x - Matrix.vecMulVec y y)]
          unfold indefSymLoss indefSymMap
          rw [sub_zero]
          calc frobeniusSq (Tᵀ * T - Sᵀ * S)
              = (Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S))) ^ 2 :=
                (Real.sq_sqrt (frobeniusSq_nonneg _)).symm
            _ ≤ ((1 + C₁) * t) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
            _ = (1 + C₁) ^ 2 * δ := by rw [mul_pow, ht_sq]
        exact ⟨hy_le, hxy_sq, hTS_box, hres_loss⟩
      -- Now measure `targetSet` by reordering `((x, T), (y, S))` into `((y, x), (T, S))`
      let eXYTS := prodFourSwapME (Fin n → ℝ) (Matrix (Fin p) (Fin n) ℝ)
        (Fin n → ℝ) (Matrix (Fin q) (Fin n) ℝ)
      have hmp_XYTS : MeasurePreserving eXYTS
          ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n)))
          ((volume.prod volume).prod (paramVolume p q n)) :=
        measurePreserving_prodFourSwap volume (matrixVolume p n) volume (matrixVolume q n)
      let xySet : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        {yx | (∀ j, |yx.1 j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)) ∧
              vecNormSq (a • yx.2 - b • yx.1) ≤ t ^ 2}
      let tsSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
        {ts ∈ paramBox p q n L | indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) ts ≤ (1 + C₁) ^ 2 * δ}
      have htarget_eq : targetSet = eXYTS ⁻¹' (xySet ×ˢ tsSet) := by
        ext ⟨⟨x, T⟩, ⟨y, S⟩⟩
        change ((∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)) ∧
          vecNormSq (a • x - b • y) ≤ t ^ 2 ∧
          (T, S) ∈ paramBox p q n L ∧
          indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) (T, S) ≤ (1 + C₁) ^ 2 * δ) ↔
          (((∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)) ∧
            vecNormSq (a • x - b • y) ≤ t ^ 2) ∧
           ((T, S) ∈ paramBox p q n L ∧
            indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) (T, S) ≤ (1 + C₁) ^ 2 * δ))
        tauto
      have hxy_meas : MeasurableSet xySet := by
        have hc1 : IsClosed {yx : (Fin n → ℝ) × (Fin n → ℝ) |
            ∀ j, |yx.1 j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} := by
          rw [show {yx : (Fin n → ℝ) × (Fin n → ℝ) | ∀ j, |yx.1 j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} =
              ⋂ j, {yx | |yx.1 j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} by ext; simp]
          exact isClosed_iInter fun j =>
            isClosed_le (continuous_abs.comp ((continuous_apply j).comp continuous_fst))
              continuous_const
        have hc2 : IsClosed {yx : (Fin n → ℝ) × (Fin n → ℝ) |
            vecNormSq (a • yx.2 - b • yx.1) ≤ t ^ 2} := by
          have hcont : Continuous fun yx : (Fin n → ℝ) × (Fin n → ℝ) =>
              vecNormSq (a • yx.2 - b • yx.1) := by
            unfold vecNormSq
            exact continuous_finsetSum _ fun j _ =>
              (((continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
                (continuous_const.mul ((continuous_apply j).comp continuous_fst))).pow 2)
          exact isClosed_le hcont continuous_const
        exact (hc1.inter hc2).measurableSet
      have hxy_vol : (volume.prod volume) xySet ≤
          ENNReal.ofReal ((2 * Real.sqrt ((q + 1 : ℕ) : ℝ)) ^ n * (t ^ n * unitBallVolReal n)) := by
        rw [Measure.prod_apply hxy_meas]
        have hfib_y : ∀ y : Fin n → ℝ,
            volume (Prod.mk y ⁻¹' xySet) ≤
              Set.indicator {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)}
                (fun _ => ENNReal.ofReal (t ^ n * unitBallVolReal n)) y := by
          intro y
          by_cases hy : ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)
          · have hy' : y ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} := hy
            simp only [Set.indicator_of_mem hy']
            have heq : Prod.mk y ⁻¹' xySet = {x : Fin n → ℝ | vecNormSq (a • x - b • y) ≤ t ^ 2} := by
              ext x; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
            rw [heq, volume_vecNormSq_shifted_le n (by linarith) ht_pos.le (b • y)]
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_right ?_ (unitBallVolReal_pos n).le
            exact pow_le_pow_left₀ (div_nonneg ht_pos.le (by linarith))
              (div_le_self ht_pos.le ha_ge1) n
          · have hy' : y ∉ {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} := hy
            simp only [Set.indicator_of_notMem hy']
            have hemp : Prod.mk y ⁻¹' xySet = ∅ := by
              ext x; exact ⟨fun h => hy h.1, False.elim⟩
            rw [hemp, measure_empty]
        have hy_box_meas : MeasurableSet {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} := by
          rw [show {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} =
              ⋂ j, {y | |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} by ext; simp]
          exact MeasurableSet.iInter fun j =>
            (isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const).measurableSet
        have hy_box_vol : volume {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} =
            ENNReal.ofReal ((2 * Real.sqrt ((q + 1 : ℕ) : ℝ)) ^ n) := by
          have hset : {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} =
              Set.univ.pi fun _ : Fin n =>
                Set.Icc (-Real.sqrt ((q + 1 : ℕ) : ℝ)) (Real.sqrt ((q + 1 : ℕ) : ℝ)) := by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
          rw [hset]
          change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = _
          rw [Measure.pi_pi]
          simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]
        calc ∫⁻ y, volume (Prod.mk y ⁻¹' xySet)
            ≤ ∫⁻ y, Set.indicator {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)}
                (fun _ => ENNReal.ofReal (t ^ n * unitBallVolReal n)) y := lintegral_mono hfib_y
          _ = ENNReal.ofReal (t ^ n * unitBallVolReal n) *
                volume {y : Fin n → ℝ | ∀ j, |y j| ≤ Real.sqrt ((q + 1 : ℕ) : ℝ)} :=
              lintegral_indicator_const hy_box_meas _
          _ = ENNReal.ofReal ((2 * Real.sqrt ((q + 1 : ℕ) : ℝ)) ^ n * (t ^ n * unitBallVolReal n)) := by
              have hnn : 0 ≤ t ^ n * unitBallVolReal n :=
                mul_nonneg (pow_nonneg ht_pos.le n) (unitBallVolReal_pos n).le
              rw [hy_box_vol, ← ENNReal.ofReal_mul hnn, mul_comm]
      calc ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
            (Prod.mk (u', v) ⁻¹' upperFaceSet p q n δ)
          ≤ ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
              ((fun UV => (Qu * UV.1, Qv * UV.2)) ⁻¹' (eRow ⁻¹' targetSet)) :=
            measure_mono hsub
        _ = ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n)) (eRow ⁻¹' targetSet) :=
            horth_eq _
        _ = ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n))) targetSet :=
            hmp_row.measure_preimage_equiv targetSet
        _ = ((volume.prod volume).prod (paramVolume p q n)) (xySet ×ˢ tsSet) := by
            rw [htarget_eq]; exact hmp_XYTS.measure_preimage_equiv _
        _ = (volume.prod volume) xySet * zeroVol p q n L ((1 + C₁) ^ 2 * δ) :=
            Measure.prod_prod xySet tsSet
        _ ≤ ENNReal.ofReal ((2 * Real.sqrt ((q + 1 : ℕ) : ℝ)) ^ n * (t ^ n * unitBallVolReal n)) *
              (ENNReal.ofReal (L ^ ((p + q) * n)) * zeroVol p q n 1 (C_res * δ)) := by
            rw [zeroVol_scale p q n hL_pos, show (1 + C₁) ^ 2 * δ / L ^ 4 = C_res * δ by
              simp only [C_res]; ring]
            gcongr
        _ = ENNReal.ofReal (t ^ n * C_fiber) * zeroVol p q n 1 (C_res * δ) := by
            have hnn : 0 ≤ (2 * Real.sqrt ((q + 1 : ℕ) : ℝ)) ^ n * (t ^ n * unitBallVolReal n) :=
              mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht_pos.le n) (unitBallVolReal_pos n).le)
            rw [← mul_assoc, ← ENNReal.ofReal_mul hnn]
            congr 2; simp only [C_fiber]; ring
    · -- Inadmissible `(u', v)`: fiber is empty!
      have hemp : Prod.mk (u', v) ⁻¹' upperFaceSet p q n δ = ∅ := by
        ext ⟨U₂, V₂⟩
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hu', _, _, _, hloss⟩
        apply hadm
        have haligned := indefSymLoss_zero_aligned u U₂ v V₂
        rw [splitLeadEntryEquiv_symm_apply] at hloss
        change indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          ((splitFirstColEquiv (p + 1) n).symm (u, U₂),
           (splitFirstColEquiv (q + 1) n).symm (v, V₂)) ≤ δ at hloss
        rw [haligned] at hloss
        have h1 := vecNormSq_nonneg (a • (splitFirstRowEquiv p n (householderMat u * U₂)).1 -
          b • (splitFirstRowEquiv q n (householderMat v * V₂)).1)
        have h2 := frobeniusSq_nonneg ((splitFirstRowEquiv p n (householderMat u * U₂)).2ᵀ *
          (splitFirstRowEquiv p n (householderMat u * U₂)).2 -
          (splitFirstRowEquiv q n (householderMat v * V₂)).2ᵀ *
          (splitFirstRowEquiv q n (householderMat v * V₂)).2 +
          Matrix.vecMulVec (splitFirstRowEquiv p n (householderMat u * U₂)).1
            (splitFirstRowEquiv p n (householderMat u * U₂)).1 -
          Matrix.vecMulVec (splitFirstRowEquiv q n (householderMat v * V₂)).1
            (splitFirstRowEquiv q n (householderMat v * V₂)).1)
        have hsq : (a ^ 2 - b ^ 2) ^ 2 ≤ t ^ 2 := by linarith [hloss, h1, h2, ht_sq]
        have habs : |a ^ 2 - b ^ 2| ≤ t := by
          rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left ht_pos.le]; exact hsq
        rw [ha2, hb2, abs_le] at habs
        exact ⟨hu', by linarith [habs.2], by linarith [habs.1]⟩
      rw [hemp, measure_empty]
  -- Now integrate the outer indicator over `(u', v)`!
  let admSet : Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) :=
    {uv | (∀ i, |uv.1 i| ≤ 1) ∧
          vecNormSq (Fin.cons 1 uv.1) - t ≤ vecNormSq uv.2 ∧
          vecNormSq uv.2 ≤ vecNormSq (Fin.cons 1 uv.1) + t}
  have hadm_meas : MeasurableSet admSet := by
    have hc1 : IsClosed {uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) | ∀ i, |uv.1 i| ≤ 1} := by
      rw [show {uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) | ∀ i, |uv.1 i| ≤ 1} =
          ⋂ i, {uv | |uv.1 i| ≤ 1} by ext; simp]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_fst)) continuous_const
    have hcont_u : Continuous fun uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) =>
        vecNormSq (Fin.cons (1 : ℝ) uv.1) := by
      have heq : (fun uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq (Fin.cons (1 : ℝ) uv.1)) =
          fun uv => 1 + ∑ i : Fin p, (uv.1 i) ^ 2 := by
        funext uv; simp [vecNormSq, Fin.sum_univ_succ]
      rw [heq]
      exact continuous_const.add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).pow 2)
    have hcont_v : Continuous fun uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq uv.2 := by
      unfold vecNormSq
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
    exact (hc1.inter ((isClosed_le (hcont_u.sub continuous_const) hcont_v).inter
      (isClosed_le hcont_v (hcont_u.add continuous_const)))).measurableSet
  have hadm_vol : (volume.prod volume) admSet ≤ ENNReal.ofReal ((2 : ℝ) ^ p * (2 * cSh2 * t)) := by
    rw [Measure.prod_apply hadm_meas]
    have hfib_u : ∀ u' : Fin p → ℝ,
        volume (Prod.mk u' ⁻¹' admSet) ≤
          Set.indicator {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1}
            (fun _ => ENNReal.ofReal (2 * cSh2 * t)) u' := by
      intro u'
      by_cases hu' : ∀ i, |u' i| ≤ 1
      · have hu'' : u' ∈ {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} := hu'
        simp only [Set.indicator_of_mem hu'']
        have heq : Prod.mk u' ⁻¹' admSet =
            {v : Fin (q + 1) → ℝ | vecNormSq (Fin.cons 1 u') - t ≤ vecNormSq v ∧
              vecNormSq v ≤ vecNormSq (Fin.cons 1 u') + t} := by
          ext v; simp [admSet, hu']
        rw [heq]
        have ha2_lo : (1 : ℝ) ≤ vecNormSq (Fin.cons 1 u') := by
          have := sq_apply_le_vecNormSq (Fin.cons (1 : ℝ) u') 0
          simpa using this
        have ha2_hi : vecNormSq (Fin.cons 1 u') ≤ ((p + 1 : ℕ) : ℝ) := by
          simp only [vecNormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have hrest : ∑ i : Fin p, (u' i) ^ 2 ≤ (p : ℝ) := by
            calc ∑ i : Fin p, (u' i) ^ 2 ≤ ∑ _i : Fin p, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => by nlinarith [sq_abs (u' i), hu' i, abs_nonneg (u' i)]
              _ = (p : ℝ) := by simp
          push_cast; linarith
        have hbd := (hSh (vecNormSq (Fin.cons 1 u') - t) (vecNormSq (Fin.cons 1 u') + t)
          (by linarith) (by linarith) (by linarith)).2
        refine hbd.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
      · have hu'' : u' ∉ {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} := hu'
        simp only [Set.indicator_of_notMem hu'']
        have hemp : Prod.mk u' ⁻¹' admSet = ∅ := by ext v; simp [admSet, hu']
        rw [hemp, measure_empty]
    have hu'_meas : MeasurableSet {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} := by
      rw [show {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} = ⋂ i, {u' | |u' i| ≤ 1} by ext; simp]
      exact MeasurableSet.iInter fun i =>
        (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet
    have hu'_vol : volume {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} = ENNReal.ofReal ((2 : ℝ) ^ p) := by
      have hset : {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} =
          Set.univ.pi fun _ : Fin p => Set.Icc (-1 : ℝ) 1 := by
        ext u'; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      rw [hset]
      change (Measure.pi fun _ : Fin p => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num)]
    calc ∫⁻ u', volume (Prod.mk u' ⁻¹' admSet)
        ≤ ∫⁻ u', Set.indicator {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1}
            (fun _ => ENNReal.ofReal (2 * cSh2 * t)) u' := lintegral_mono hfib_u
      _ = ENNReal.ofReal (2 * cSh2 * t) * volume {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} :=
          lintegral_indicator_const hu'_meas _
      _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 * cSh2 * t)) := by
          rw [hu'_vol, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  calc ∫⁻ uv, ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
          (Prod.mk uv ⁻¹' upperFaceSet p q n δ)
      ≤ ∫⁻ uv, Set.indicator admSet
          (fun _ => ENNReal.ofReal (t ^ n * C_fiber) * zeroVol p q n 1 (C_res * δ)) uv := by
        refine lintegral_mono fun uv => ?_
        have h := hfiber uv
        change _ ≤ if uv ∈ admSet then
          ENNReal.ofReal (t ^ n * C_fiber) * zeroVol p q n 1 (C_res * δ) else 0 at h
        by_cases hm : uv ∈ admSet
        · rw [Set.indicator_of_mem hm]; simp only [hm, ↓reduceIte] at h; exact h
        · rw [Set.indicator_of_notMem hm]; simp only [hm, ↓reduceIte] at h; exact h
    _ = (ENNReal.ofReal (t ^ n * C_fiber) * zeroVol p q n 1 (C_res * δ)) *
          (volume.prod volume) admSet := lintegral_indicator_const hadm_meas _
    _ ≤ (ENNReal.ofReal (t ^ n * C_fiber) * zeroVol p q n 1 (C_res * δ)) *
          ENNReal.ofReal ((2 : ℝ) ^ p * (2 * cSh2 * t)) := by gcongr
    _ = ENNReal.ofReal (C_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) * zeroVol p q n 1 (C_res * δ) := by
        rw [mul_comm (ENNReal.ofReal (t ^ n * C_fiber) * _), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← ht_pow]; simp only [C_face]; ring

/-- Lower cone face set on `U 0 0 = 1` with `|u'| ≤ 1`, `|v| ≤ 5/4`, `|U₂| ≤ 1`, `|V₂| ≤ 1`
and loss `≤ δ`. For any `r ∈ (0, 1/2]`, scaling by `r` maps this set strictly inside the unit cube. -/
def lowerFaceSet (p q n : ℕ) (δ : ℝ) : Set (RestParam p q n) :=
  {z | (∀ i, |z.1.1 i| ≤ 1) ∧ (∀ i, |z.1.2 i| ≤ 5 / 4) ∧
    (∀ i j, |z.2.1 i j| ≤ 1) ∧ (∀ i j, |z.2.2 i j| ≤ 1) ∧
    indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      ((splitLeadEntryEquiv p q n).symm (1, z)) ≤ δ}

lemma measurableSet_lowerFaceSet (p q n : ℕ) (δ : ℝ) :
    MeasurableSet (lowerFaceSet p q n δ) := by
  have hm1 : MeasurableSet {z : RestParam p q n | ∀ i, |z.1.1 i| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i, |z.1.1 i| ≤ 1} = ⋂ i, {z | |z.1.1 i| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))
        measurable_const
  have hm2 : MeasurableSet {z : RestParam p q n | ∀ i, |z.1.2 i| ≤ 5 / 4} := by
    rw [show {z : RestParam p q n | ∀ i, |z.1.2 i| ≤ 5 / 4} =
        ⋂ i, {z | |z.1.2 i| ≤ 5 / 4} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
        measurable_const
  have hm3 : MeasurableSet {z : RestParam p q n | ∀ i j, |z.2.1 i j| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i j, |z.2.1 i j| ≤ 1} =
        ⋂ i, ⋂ j, {z | |z.2.1 i j| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le
        (continuous_abs.measurable.comp
          ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_fst.comp measurable_snd)))
        measurable_const
  have hm4 : MeasurableSet {z : RestParam p q n | ∀ i j, |z.2.2 i j| ≤ 1} := by
    rw [show {z : RestParam p q n | ∀ i j, |z.2.2 i j| ≤ 1} =
        ⋂ i, ⋂ j, {z | |z.2.2 i j| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le
        (continuous_abs.measurable.comp
          ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_snd.comp measurable_snd)))
        measurable_const
  have hm5 : MeasurableSet {z : RestParam p q n |
      indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        ((splitLeadEntryEquiv p q n).symm (1, z)) ≤ δ} := by
    have hm : Measurable (fun z : RestParam p q n =>
        indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          ((splitLeadEntryEquiv p q n).symm (1, z))) :=
      (measurable_indefSymLoss 0).comp
        ((splitLeadEntryEquiv p q n).symm.measurable.comp (measurable_const.prodMk measurable_id))
    exact measurableSet_le hm measurable_const
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter hm5)))

private lemma lowerFace_fiber_sub {p q n : ℕ}
    {u' : Fin p → ℝ} {v : Fin (q + 1) → ℝ} {δ c₀ ℓ d : ℝ}
    (hδ : 0 < δ) (hd_pos : 0 < d) (hd_le8 : d ≤ 1 / 8)
    (hd_eq : d = c₀ * Real.sqrt δ)
    (hc₀_sq : (3 + (1 + (3 * Real.sqrt (n : ℝ) / 4) * (1 + Real.sqrt (n : ℝ) / 4)) ^ 2) * c₀ ^ 2 ≤ 1)
    (hℓ_eq : ℓ = (2 * Real.sqrt ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹)
    (hu'_1 : ∀ i : Fin p, |u' i| ≤ 1)
    (hv_54 : ∀ i : Fin (q + 1), |v i| ≤ 5 / 4)
    (ha_ge1 : 1 ≤ Real.sqrt (vecNormSq (Fin.cons 1 u')))
    (hb_pos : 0 < Real.sqrt (vecNormSq v))
    (hb_le : Real.sqrt (vecNormSq v) ≤ 5 / 4)
    (hsh_lo : vecNormSq (Fin.cons 1 u') - d ≤ vecNormSq v)
    (hsh_hi : vecNormSq v ≤ vecNormSq (Fin.cons 1 u') + d)
    (hab_diff : |Real.sqrt (vecNormSq v) - Real.sqrt (vecNormSq (Fin.cons 1 u'))| ≤ d) :
    (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ =>
        (householderMat (Fin.cons 1 u') * UV.1, householderMat v * UV.2)) ⁻¹'
      (((splitFirstRowEquiv p n).prodCongr (splitFirstRowEquiv q n)) ⁻¹'
        ((prodFourSwapME (Fin n → ℝ) (Matrix (Fin p) (Fin n) ℝ)
          (Fin n → ℝ) (Matrix (Fin q) (Fin n) ℝ)) ⁻¹'
          ({yx : (Fin n → ℝ) × (Fin n → ℝ) |
              (∀ j, |yx.1 j| ≤ 1 / 4) ∧
              vecNormSq (Real.sqrt (vecNormSq (Fin.cons 1 u')) • yx.2 -
                Real.sqrt (vecNormSq v) • yx.1) ≤ d ^ 2} ×ˢ
           {ts ∈ paramBox p q n ℓ |
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) ts ≤ d ^ 2}))) ⊆
      Prod.mk (u', v) ⁻¹' lowerFaceSet p q n δ := by
  set u : Fin (p + 1) → ℝ := Fin.cons 1 u'
  set a := Real.sqrt (vecNormSq u)
  set b := Real.sqrt (vecNormSq v)
  set Qu := householderMat u
  set Qv := householderMat v
  set Ln : ℝ := (3 * Real.sqrt (n : ℝ) / 4) * (1 + Real.sqrt (n : ℝ) / 4)
  have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
  have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
  have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
  have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v
  have ht_sq : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ.le
  rintro ⟨U₂, V₂⟩ hmem
  have hmem' : ((∀ j, |(splitFirstRowEquiv q n (Qv * V₂)).1 j| ≤ 1 / 4) ∧
      vecNormSq (a • (splitFirstRowEquiv p n (Qu * U₂)).1 -
        b • (splitFirstRowEquiv q n (Qv * V₂)).1) ≤ d ^ 2) ∧
      (((∀ i j, |(splitFirstRowEquiv p n (Qu * U₂)).2 i j| ≤ ℓ) ∧
        (∀ i j, |(splitFirstRowEquiv q n (Qv * V₂)).2 i j| ≤ ℓ)) ∧
        indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ)
          ((splitFirstRowEquiv p n (Qu * U₂)).2, (splitFirstRowEquiv q n (Qv * V₂)).2) ≤ d ^ 2) :=
    hmem
  rcases hmem' with ⟨⟨hy_le, hxy_sq⟩, ⟨⟨hT_box, hS_box⟩, hTS_loss⟩⟩
  set x := (splitFirstRowEquiv p n (Qu * U₂)).1
  set T := (splitFirstRowEquiv p n (Qu * U₂)).2
  set y := (splitFirstRowEquiv q n (Qv * V₂)).1
  set S := (splitFirstRowEquiv q n (Qv * V₂)).2
  have hx_le : ∀ j : Fin n, |x j| ≤ 1 / 2 := by
    intro j
    have hdiff_j : |a * x j - b * y j| ≤ d := by
      have := abs_apply_le_sqrt_vecNormSq (a • x - b • y) j
      have h1 : Real.sqrt (vecNormSq (a • x - b • y)) ≤ d :=
        Real.sqrt_le_iff.mpr ⟨hd_pos.le, hxy_sq⟩
      exact this.trans h1
    have ha_pos : 0 < a := by linarith
    have hax : a * |x j| ≤ b * (1 / 4) + d := by
      have h1 : |a * x j| ≤ |a * x j - b * y j| + |b * y j| := by
        have := abs_add_le (a * x j - b * y j) (b * y j)
        simpa using this
      rw [abs_mul, abs_of_pos ha_pos, abs_mul, abs_of_pos hb_pos] at h1
      have h2 : b * |y j| ≤ b * (1 / 4) := mul_le_mul_of_nonneg_left (hy_le j) hb_pos.le
      linarith [h1, h2, hdiff_j]
    have h3 : 1 * |x j| ≤ a * |x j| := mul_le_mul_of_nonneg_right ha_ge1 (abs_nonneg (x j))
    linarith [h3, hax, hb_le, hd_le8]
  have hℓ_sq : ℓ ^ 2 = (4 * ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹ := by
    rw [hℓ_eq, inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hU₂_1 : ∀ i j, |U₂ i j| ≤ 1 := by
    intro i j
    have hcol_norm : vecNormSq (fun r => U₂ r j) = vecNormSq (fun r => (Qu * U₂) r j) := by
      have h1 : (fun r => (Qu * U₂) r j) = Qu.mulVec (fun r => U₂ r j) := by
        funext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [h1, vecNormSq_orth_mulVec Qu hQu]
    have hcol_le : vecNormSq (fun r => (Qu * U₂) r j) ≤ 1 := by
      simp only [vecNormSq, Fin.sum_univ_succ]
      have h0 : ((Qu * U₂) 0 j) ^ 2 ≤ 1 / 4 := by
        have hxj : |((Qu * U₂) 0 j)| ≤ 1 / 2 := hx_le j
        rw [← sq_abs]
        calc |((Qu * U₂) 0 j)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hxj 2
          _ = 1 / 4 := by norm_num
      have hrest : ∑ r : Fin p, ((Qu * U₂) r.succ j) ^ 2 ≤ 1 / 4 := by
        calc ∑ r : Fin p, ((Qu * U₂) r.succ j) ^ 2
            ≤ ∑ _r : Fin p, ℓ ^ 2 := Finset.sum_le_sum fun r _ => by
              have hrj : |((Qu * U₂) r.succ j)| ≤ ℓ := hT_box r j
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hrj 2
          _ = (p : ℝ) * (4 * ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹ := by simp [hℓ_sq]
          _ ≤ 1 / 4 := by
              have hmpos : (0 : ℝ) < ((max (p + 1) (q + 1) : ℕ) : ℝ) := by positivity
              have hple : (p : ℝ) ≤ ((max (p + 1) (q + 1) : ℕ) : ℝ) := by
                exact_mod_cast le_trans (Nat.le_succ p) (le_max_left _ _)
              rw [show (1 / 4 : ℝ) = ((max (p + 1) (q + 1) : ℕ) : ℝ) *
                  (4 * ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹ by field_simp [hmpos.ne']]
              exact mul_le_mul_of_nonneg_right hple (by positivity)
      linarith
    have hij : (U₂ i j) ^ 2 ≤ 1 :=
      (sq_apply_le_vecNormSq (fun r => U₂ r j) i).trans (hcol_norm.symm ▸ hcol_le)
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hij).trans (by norm_num)
  have hV₂_1 : ∀ i j, |V₂ i j| ≤ 1 := by
    intro i j
    have hcol_norm : vecNormSq (fun r => V₂ r j) = vecNormSq (fun r => (Qv * V₂) r j) := by
      have h1 : (fun r => (Qv * V₂) r j) = Qv.mulVec (fun r => V₂ r j) := by
        funext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [h1, vecNormSq_orth_mulVec Qv hQv]
    have hcol_le : vecNormSq (fun r => (Qv * V₂) r j) ≤ 1 := by
      simp only [vecNormSq, Fin.sum_univ_succ]
      have h0 : ((Qv * V₂) 0 j) ^ 2 ≤ 1 / 16 := by
        have hyj : |((Qv * V₂) 0 j)| ≤ 1 / 4 := hy_le j
        rw [← sq_abs]
        calc |((Qv * V₂) 0 j)| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hyj 2
          _ = 1 / 16 := by norm_num
      have hrest : ∑ r : Fin q, ((Qv * V₂) r.succ j) ^ 2 ≤ 1 / 4 := by
        calc ∑ r : Fin q, ((Qv * V₂) r.succ j) ^ 2
            ≤ ∑ _r : Fin q, ℓ ^ 2 := Finset.sum_le_sum fun r _ => by
              have hrj : |((Qv * V₂) r.succ j)| ≤ ℓ := hS_box r j
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hrj 2
          _ = (q : ℝ) * (4 * ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹ := by simp [hℓ_sq]
          _ ≤ 1 / 4 := by
              have hmpos : (0 : ℝ) < ((max (p + 1) (q + 1) : ℕ) : ℝ) := by positivity
              have hqle : (q : ℝ) ≤ ((max (p + 1) (q + 1) : ℕ) : ℝ) := by
                exact_mod_cast le_trans (Nat.le_succ q) (le_max_right _ _)
              rw [show (1 / 4 : ℝ) = ((max (p + 1) (q + 1) : ℕ) : ℝ) *
                  (4 * ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹ by field_simp [hmpos.ne']]
              exact mul_le_mul_of_nonneg_right hqle (by positivity)
      linarith
    have hij : (V₂ i j) ^ 2 ≤ 1 :=
      (sq_apply_le_vecNormSq (fun r => V₂ r j) i).trans (hcol_norm.symm ▸ hcol_le)
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hij).trans (by norm_num)
  have hloss_le : indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      ((splitLeadEntryEquiv p q n).symm (1, ((u', v), (U₂, V₂)))) ≤ δ := by
    rw [splitLeadEntryEquiv_symm_apply]
    change indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      ((splitFirstColEquiv (p + 1) n).symm (u, U₂),
       (splitFirstColEquiv (q + 1) n).symm (v, V₂)) ≤ δ
    rw [indefSymLoss_zero_aligned u U₂ v V₂]
    have hx_norm : Real.sqrt (vecNormSq x) ≤ Real.sqrt (n : ℝ) / 2 := by
      have h1 : vecNormSq x ≤ (n : ℝ) / 4 := by
        calc vecNormSq x ≤ ∑ _j : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]
              calc |x j| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hx_le j) 2
                _ = 1 / 4 := by norm_num
          _ = (n : ℝ) / 4 := by simp; ring
      calc Real.sqrt (vecNormSq x) ≤ Real.sqrt ((n : ℝ) / 4) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (n : ℝ) / 2 := by
            rw [Real.sqrt_div (Nat.cast_nonneg n),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hy_norm : Real.sqrt (vecNormSq y) ≤ Real.sqrt (n : ℝ) / 4 := by
      have h1 : vecNormSq y ≤ (n : ℝ) / 16 := by
        calc vecNormSq y ≤ ∑ _j : Fin n, (1 / 16 : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]
              calc |y j| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_le j) 2
                _ = 1 / 16 := by norm_num
          _ = (n : ℝ) / 16 := by simp; ring
      calc Real.sqrt (vecNormSq y) ≤ Real.sqrt ((n : ℝ) / 16) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (n : ℝ) / 4 := by
            rw [Real.sqrt_div (Nat.cast_nonneg n),
              show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hxy_diff : Real.sqrt (vecNormSq (x - y)) ≤ d * (1 + Real.sqrt (n : ℝ) / 4) := by
      have hident : a • (x - y) = (a • x - b • y) + (b - a) • y := by
        ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
      have ha_mul : a * Real.sqrt (vecNormSq (x - y)) = Real.sqrt (vecNormSq (a • (x - y))) := by
        rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (by linarith)]
      have htri : Real.sqrt (vecNormSq (a • (x - y))) ≤
          Real.sqrt (vecNormSq (a • x - b • y)) + Real.sqrt (vecNormSq ((b - a) • y)) := by
        rw [hident]; exact sqrt_vecNormSq_add_le _ _
      have h1 : Real.sqrt (vecNormSq (a • x - b • y)) ≤ d :=
        Real.sqrt_le_iff.mpr ⟨hd_pos.le, hxy_sq⟩
      have h2 : Real.sqrt (vecNormSq ((b - a) • y)) ≤ d * (Real.sqrt (n : ℝ) / 4) := by
        rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        exact mul_le_mul hab_diff hy_norm (Real.sqrt_nonneg _) hd_pos.le
      have h3 : 1 * Real.sqrt (vecNormSq (x - y)) ≤ a * Real.sqrt (vecNormSq (x - y)) :=
        mul_le_mul_of_nonneg_right ha_ge1 (Real.sqrt_nonneg _)
      linarith
    have hrank1 : Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤ Ln * d := by
      calc Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y))
          ≤ (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) :=
            frobeniusSq_vecMulVec_sub_le x y
        _ ≤ (Real.sqrt (n : ℝ) / 2 + Real.sqrt (n : ℝ) / 4) *
              (d * (1 + Real.sqrt (n : ℝ) / 4)) :=
            mul_le_mul (add_le_add hx_norm hy_norm) hxy_diff (Real.sqrt_nonneg _) (by positivity)
        _ = Ln * d := by simp only [Ln]; ring
    have hblock_le : frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) ≤
        (1 + Ln) ^ 2 * d ^ 2 := by
      have hdecomp : Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y =
          (Tᵀ * T - Sᵀ * S) + (Matrix.vecMulVec x x - Matrix.vecMulVec y y) := by abel
      have hTS_sqrt : Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S)) ≤ d := by
        unfold indefSymLoss indefSymMap at hTS_loss
        rw [sub_zero] at hTS_loss
        exact Real.sqrt_le_iff.mpr ⟨hd_pos.le, hTS_loss⟩
      have hsqrt : Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤
          (1 + Ln) * d := by
        rw [hdecomp]
        linarith [sqrt_frobeniusSq_add_le (Tᵀ * T - Sᵀ * S)
          (Matrix.vecMulVec x x - Matrix.vecMulVec y y)]
      calc frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y)
          = (Real.sqrt (frobeniusSq _)) ^ 2 := (Real.sq_sqrt (frobeniusSq_nonneg _)).symm
        _ ≤ ((1 + Ln) * d) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        _ = (1 + Ln) ^ 2 * d ^ 2 := by ring
    have ha2b2_sq : (a ^ 2 - b ^ 2) ^ 2 ≤ d ^ 2 := by
      have habs : |a ^ 2 - b ^ 2| ≤ d := by rw [ha2, hb2, abs_le]; constructor <;> linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : (a ^ 2 - b ^ 2) ^ 2 + 2 * vecNormSq (a • x - b • y) +
        frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) ≤
        (3 + (1 + Ln) ^ 2) * d ^ 2 := by linarith
    calc (a ^ 2 - b ^ 2) ^ 2 + 2 * vecNormSq (a • x - b • y) +
          frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y)
        ≤ (3 + (1 + Ln) ^ 2) * d ^ 2 := hsum
      _ = ((3 + (1 + Ln) ^ 2) * c₀ ^ 2) * δ := by rw [hd_eq, mul_pow, ht_sq]; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc₀_sq hδ.le
      _ = δ := one_mul δ
  exact ⟨hu'_1, hv_54, hU₂_1, hV₂_1, hloss_le⟩

private lemma lowerFace_admVol_ge (p q : ℕ) {upRad d cSh1 : ℝ}
    (hupRad_eq : upRad = (2 * Real.sqrt ((p + 1 : ℕ) : ℝ))⁻¹)
    (hd_pos : 0 < d) (hd_le8 : d ≤ 1 / 8) (hcSh1_pos : 0 < cSh1)
    (hSh_lo : ∀ s₁ s₂ : ℝ, 7 / 8 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 11 / 8 →
      ENNReal.ofReal (cSh1 * (s₂ - s₁)) ≤
        volume {v : Fin (q + 1) → ℝ | s₁ ≤ vecNormSq v ∧ vecNormSq v ≤ s₂})
    (hadm_meas : MeasurableSet {uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) |
      (∀ i, |uv.1 i| ≤ upRad) ∧
      vecNormSq (Fin.cons 1 uv.1) - d ≤ vecNormSq uv.2 ∧
      vecNormSq uv.2 ≤ vecNormSq (Fin.cons 1 uv.1) + d}) :
    ENNReal.ofReal ((2 * upRad) ^ p * (2 * cSh1 * d)) ≤
      (volume.prod volume) {uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) |
        (∀ i, |uv.1 i| ≤ upRad) ∧
        vecNormSq (Fin.cons 1 uv.1) - d ≤ vecNormSq uv.2 ∧
        vecNormSq uv.2 ≤ vecNormSq (Fin.cons 1 uv.1) + d} := by
  have hupRad_pos : 0 < upRad := by
    rw [hupRad_eq]; exact inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  let admSet : Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) :=
    {uv | (∀ i, |uv.1 i| ≤ upRad) ∧
          vecNormSq (Fin.cons 1 uv.1) - d ≤ vecNormSq uv.2 ∧
          vecNormSq uv.2 ≤ vecNormSq (Fin.cons 1 uv.1) + d}
  rw [Measure.prod_apply hadm_meas]
  have hfib_u : ∀ u' : Fin p → ℝ,
      Set.indicator {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad}
        (fun _ => ENNReal.ofReal (2 * cSh1 * d)) u' ≤
        volume (Prod.mk u' ⁻¹' admSet) := by
    intro u'
    by_cases hu' : ∀ i, |u' i| ≤ upRad
    · have hu'' : u' ∈ {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} := hu'
      rw [Set.indicator_of_mem hu'']
      have heq : Prod.mk u' ⁻¹' admSet =
          {v : Fin (q + 1) → ℝ | vecNormSq (Fin.cons 1 u') - d ≤ vecNormSq v ∧
            vecNormSq v ≤ vecNormSq (Fin.cons 1 u') + d} := by
        ext v; exact ⟨fun h => h.2, fun h => ⟨hu', h⟩⟩
      rw [heq]
      have ha2_ge : (1 : ℝ) ≤ vecNormSq (Fin.cons 1 u') := by
        have := sq_apply_le_vecNormSq (Fin.cons (1 : ℝ) u') 0; simpa using this
      have ha2_le : vecNormSq (Fin.cons 1 u') ≤ 5 / 4 := by
        simp only [vecNormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hsq_up : upRad ^ 2 = (4 * ((p + 1 : ℕ) : ℝ))⁻¹ := by
          rw [hupRad_eq, inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (p + 1))]; ring
        have hrest : ∑ i : Fin p, (u' i) ^ 2 ≤ 1 / 4 := by
          calc ∑ i : Fin p, (u' i) ^ 2 ≤ ∑ _i : Fin p, upRad ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu' i) 2
            _ = (p : ℝ) * (4 * ((p + 1 : ℕ) : ℝ))⁻¹ := by simp [hsq_up]
            _ ≤ 1 / 4 := by
                have hp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
                have hp_le : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
                rw [show (1 / 4 : ℝ) = ((p + 1 : ℕ) : ℝ) * (4 * ((p + 1 : ℕ) : ℝ))⁻¹ by
                  field_simp [hp1.ne']]
                exact mul_le_mul_of_nonneg_right hp_le (by positivity)
        linarith
      have hbd := hSh_lo (vecNormSq (Fin.cons 1 u') - d) (vecNormSq (Fin.cons 1 u') + d)
        (by linarith) (by linarith) (by linarith)
      refine (ENNReal.ofReal_le_ofReal (by ring_nf; rfl)).trans hbd
    · have hu'' : u' ∉ {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} := hu'
      rw [Set.indicator_of_notMem hu'']
      exact bot_le
  have hu'_meas : MeasurableSet {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} := by
    rw [show {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} = ⋂ i, {u' | |u' i| ≤ upRad} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet
  have hu'_vol : volume {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} =
      ENNReal.ofReal ((2 * upRad) ^ p) := by
    have hset : {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} =
        Set.univ.pi fun _ : Fin p => Set.Icc (-upRad) upRad := by
      ext u'; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [hset]
    change (Measure.pi fun _ : Fin p => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  calc ENNReal.ofReal ((2 * upRad) ^ p * (2 * cSh1 * d))
      = ENNReal.ofReal (2 * cSh1 * d) * volume {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad} := by
        rw [hu'_vol, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    _ = ∫⁻ u', Set.indicator {u' : Fin p → ℝ | ∀ i, |u' i| ≤ upRad}
          (fun _ => ENNReal.ofReal (2 * cSh1 * d)) u' :=
        (lintegral_indicator_const hu'_meas _).symm
    _ ≤ ∫⁻ u', volume (Prod.mk u' ⁻¹' admSet) := lintegral_mono hfib_u

/-- Interior-cone lower face bound: eliminates `q = 1 < p` cube pinching by
restricting `|u'| ≤ (2√(p+1))⁻¹` and allowing `‖v‖ ≤ 5/4` (which scales inside `[-5/8, 5/8]` for
`r ≤ 1/2`). Valid for ALL `p, q, n : ℕ` and `0 < δ ≤ 1 / 4`. -/
lemma lowerFaceVol_ge (p q n : ℕ) :
    ∃ c_face c_res : ℝ, 0 < c_face ∧ 0 < c_res ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        ENNReal.ofReal (c_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          zeroVol p q n 1 (c_res * δ) ≤
        restVolume p q n (lowerFaceSet p q n δ) := by
  let Ln : ℝ := (3 * Real.sqrt (n : ℝ) / 4) * (1 + Real.sqrt (n : ℝ) / 4)
  have hLn_nn : 0 ≤ Ln := by positivity
  let c₀ : ℝ := min (1 / 4) ((Real.sqrt (3 + (1 + Ln) ^ 2))⁻¹)
  have hc₀_pos : 0 < c₀ :=
    lt_min (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hc₀_le4 : c₀ ≤ 1 / 4 := min_le_left _ _
  have hc₀_sq : (3 + (1 + Ln) ^ 2) * c₀ ^ 2 ≤ 1 := by
    have h1 : c₀ ≤ (Real.sqrt (3 + (1 + Ln) ^ 2))⁻¹ := min_le_right _ _
    have hsq : c₀ ^ 2 ≤ (3 + (1 + Ln) ^ 2)⁻¹ := by
      calc c₀ ^ 2 ≤ ((Real.sqrt (3 + (1 + Ln) ^ 2))⁻¹) ^ 2 :=
            pow_le_pow_left₀ hc₀_pos.le h1 2
        _ = (3 + (1 + Ln) ^ 2)⁻¹ := by
            rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hpos : 0 < 3 + (1 + Ln) ^ 2 := by positivity
    calc (3 + (1 + Ln) ^ 2) * c₀ ^ 2
        ≤ (3 + (1 + Ln) ^ 2) * (3 + (1 + Ln) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsq hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  let ℓ : ℝ := (2 * Real.sqrt ((max (p + 1) (q + 1) : ℕ) : ℝ))⁻¹
  have hℓ_pos : 0 < ℓ :=
    inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  let c_res : ℝ := c₀ ^ 2 / ℓ ^ 4
  have hcres_pos : 0 < c_res := div_pos (sq_pos_of_pos hc₀_pos) (pow_pos hℓ_pos 4)
  -- Unclipped shell lower bound on `[7/8, 11/8]` in dimension `q + 1`
  obtain ⟨cSh1, _, hcSh1_pos, _, hSh⟩ := volume_vecNormSq_shell_bounds (q := q + 1)
    (Nat.succ_pos q) (A := 7 / 8) (B := 11 / 8) (by norm_num) (by norm_num)
  let upRad : ℝ := (2 * Real.sqrt ((p + 1 : ℕ) : ℝ))⁻¹
  have hupRad_pos : 0 < upRad :=
    inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  let c_fiber : ℝ := (1 / 2 : ℝ) ^ n * (c₀ / (5 / 4 : ℝ)) ^ n * unitBallVolReal n * ℓ ^ ((p + q) * n)
  have hcfib_pos : 0 < c_fiber :=
    mul_pos (mul_pos (mul_pos (pow_pos (by norm_num) n) (pow_pos (div_pos hc₀_pos (by norm_num)) n))
      (unitBallVolReal_pos n)) (pow_pos hℓ_pos _)
  let c_face : ℝ := (2 * upRad) ^ p * (2 * cSh1 * c₀) * c_fiber
  have hcface_pos : 0 < c_face :=
    mul_pos (mul_pos (pow_pos (mul_pos two_pos hupRad_pos) p)
      (mul_pos (mul_pos two_pos hcSh1_pos) hc₀_pos)) hcfib_pos
  refine ⟨c_face, c_res, hcface_pos, hcres_pos, fun δ hδ hδ4 => ?_⟩
  set t := Real.sqrt δ
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hδ
  have ht_half : t ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num; exact hδ4
  have ht_sq : t ^ 2 = δ := Real.sq_sqrt hδ.le
  set d := c₀ * t
  have hd_pos : 0 < d := mul_pos hc₀_pos ht_pos
  have hd_le8 : d ≤ 1 / 8 := by nlinarith
  have ht_pow : t * t ^ n = δ ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    simp only [t]
    rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; ring_nf
  unfold restVolume
  rw [Measure.prod_apply (measurableSet_lowerFaceSet p q n δ)]
  let admSet : Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) :=
    {uv | (∀ i, |uv.1 i| ≤ upRad) ∧
          vecNormSq (Fin.cons 1 uv.1) - d ≤ vecNormSq uv.2 ∧
          vecNormSq uv.2 ≤ vecNormSq (Fin.cons 1 uv.1) + d}
  have hadm_meas : MeasurableSet admSet := by
    have hc1 : IsClosed {uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) | ∀ i, |uv.1 i| ≤ upRad} := by
      rw [show {uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) | ∀ i, |uv.1 i| ≤ upRad} =
          ⋂ i, {uv | |uv.1 i| ≤ upRad} by ext; simp]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_fst)) continuous_const
    have hcont_u : Continuous fun uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) =>
        vecNormSq (Fin.cons (1 : ℝ) uv.1) := by
      have heq : (fun uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq (Fin.cons (1 : ℝ) uv.1)) =
          fun uv => 1 + ∑ i : Fin p, (uv.1 i) ^ 2 := by
        funext uv; simp [vecNormSq, Fin.sum_univ_succ]
      rw [heq]
      exact continuous_const.add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).pow 2)
    have hcont_v : Continuous fun uv : (Fin p → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq uv.2 := by
      unfold vecNormSq
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
    exact (hc1.inter ((isClosed_le (hcont_u.sub continuous_const) hcont_v).inter
      (isClosed_le hcont_v (hcont_u.add continuous_const)))).measurableSet
  -- Lower bound on each admissible fiber `(u', v) ∈ admSet`
  have hfiber : ∀ uv ∈ admSet,
      ENNReal.ofReal (t ^ n * c_fiber) * zeroVol p q n 1 (c_res * δ) ≤
        ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
          (Prod.mk uv ⁻¹' lowerFaceSet p q n δ) := by
    rintro ⟨u', v⟩ ⟨hu', hsh_lo, hsh_hi⟩
    set u : Fin (p + 1) → ℝ := Fin.cons 1 u'
    set a := Real.sqrt (vecNormSq u)
    set b := Real.sqrt (vecNormSq v)
    have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
    have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
    have ha2_ge : (1 : ℝ) ≤ vecNormSq u := by
      have := sq_apply_le_vecNormSq u 0; simpa [u] using this
    have ha2_le : vecNormSq u ≤ 5 / 4 := by
      simp only [vecNormSq, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
      have hsq_up : upRad ^ 2 = (4 * ((p + 1 : ℕ) : ℝ))⁻¹ := by
        simp only [upRad, inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (p + 1))]; ring
      have hrest : ∑ i : Fin p, (u' i) ^ 2 ≤ 1 / 4 := by
        calc ∑ i : Fin p, (u' i) ^ 2 ≤ ∑ _i : Fin p, upRad ^ 2 :=
              Finset.sum_le_sum fun i _ => by nlinarith [sq_abs (u' i), hu' i, abs_nonneg (u' i)]
          _ = (p : ℝ) * (4 * ((p + 1 : ℕ) : ℝ))⁻¹ := by simp [hsq_up]
          _ ≤ 1 / 4 := by
              have hp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
              have hp_le : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
              rw [show (1 / 4 : ℝ) = ((p + 1 : ℕ) : ℝ) * (4 * ((p + 1 : ℕ) : ℝ))⁻¹ by
                field_simp [hp1.ne']]
              exact mul_le_mul_of_nonneg_right hp_le (by positivity)
      linarith
    have ha_ge1 : 1 ≤ a := by rw [Real.le_sqrt (by norm_num) (vecNormSq_nonneg u)]; linarith
    have ha_le : a ≤ 5 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hb2_ge : 7 / 8 ≤ vecNormSq v := by linarith
    have hb2_le : vecNormSq v ≤ 11 / 8 := by linarith
    have hb_ge : 1 / 2 ≤ b := by rw [Real.le_sqrt (by norm_num) (vecNormSq_nonneg v)]; linarith
    have hb_le : b ≤ 5 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hu'_1 : ∀ i : Fin p, |u' i| ≤ 1 := by
      intro i
      have hup_le : upRad ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 2 * Real.sqrt ((p + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast Nat.succ_pos p
          linarith
        exact inv_le_one_of_one_le₀ h1
      exact (hu' i).trans hup_le
    have hv_54 : ∀ i : Fin (q + 1), |v i| ≤ 5 / 4 := fun i =>
      (abs_apply_le_sqrt_vecNormSq v i).trans hb_le
    have hab_diff : |b - a| ≤ d := by
      have hsq_diff : |b ^ 2 - a ^ 2| ≤ d := by rw [hb2, ha2, abs_le]; constructor <;> linarith
      have hba : 0 < b + a := by linarith
      have hfac : |b ^ 2 - a ^ 2| = |b - a| * (b + a) := by
        rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_of_pos hba]
      have h1 : 1 ≤ b + a := by linarith
      nlinarith [abs_nonneg (b - a)]
    set Qu := householderMat u
    set Qv := householderMat v
    have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
    have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v
    have hQuQt : Qu * Quᵀ = 1 := householderMat_mul_transpose_self u
    have hQvQt : Qv * Qvᵀ = 1 := householderMat_mul_transpose_self v
    -- Build the witness set in `((y, x), (T, S))` coordinates
    let xySet : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      {yx | (∀ j, |yx.1 j| ≤ 1 / 4) ∧ vecNormSq (a • yx.2 - b • yx.1) ≤ d ^ 2}
    let tsSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
      {ts ∈ paramBox p q n ℓ | indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) ts ≤ d ^ 2}
    let eRow : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
        (((Fin n → ℝ) × Matrix (Fin p) (Fin n) ℝ) ×
         ((Fin n → ℝ) × Matrix (Fin q) (Fin n) ℝ)) :=
      (splitFirstRowEquiv p n).prodCongr (splitFirstRowEquiv q n)
    let eXYTS := prodFourSwapME (Fin n → ℝ) (Matrix (Fin p) (Fin n) ℝ)
      (Fin n → ℝ) (Matrix (Fin q) (Fin n) ℝ)
    -- Inclusion: preimage of `xySet ×ˢ tsSet` sits inside `Prod.mk (u', v) ⁻¹' lowerFaceSet`!
    have hsub : (fun UV => (Qu * UV.1, Qv * UV.2)) ⁻¹' (eRow ⁻¹' (eXYTS ⁻¹' (xySet ×ˢ tsSet))) ⊆
        Prod.mk (u', v) ⁻¹' lowerFaceSet p q n δ :=
      lowerFace_fiber_sub hδ hd_pos hd_le8 rfl hc₀_sq rfl hu'_1 hv_54 ha_ge1 (by linarith) hb_le
        hsh_lo hsh_hi hab_diff
    -- Compute measure of `xySet ×ˢ tsSet` via measure-preserving equivalences
    have hxy_meas : MeasurableSet xySet := by
      have hc1 : IsClosed {yx : (Fin n → ℝ) × (Fin n → ℝ) | ∀ j, |yx.1 j| ≤ 1 / 4} := by
        rw [show {yx : (Fin n → ℝ) × (Fin n → ℝ) | ∀ j, |yx.1 j| ≤ 1 / 4} =
            ⋂ j, {yx | |yx.1 j| ≤ 1 / 4} by ext; simp]
        exact isClosed_iInter fun j =>
          isClosed_le (continuous_abs.comp ((continuous_apply j).comp continuous_fst)) continuous_const
      have hc2 : IsClosed {yx : (Fin n → ℝ) × (Fin n → ℝ) |
          vecNormSq (a • yx.2 - b • yx.1) ≤ d ^ 2} := by
        have hcont : Continuous fun yx : (Fin n → ℝ) × (Fin n → ℝ) =>
            vecNormSq (a • yx.2 - b • yx.1) := by
          unfold vecNormSq
          exact continuous_finsetSum _ fun j _ =>
            (((continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
              (continuous_const.mul ((continuous_apply j).comp continuous_fst))).pow 2)
        exact isClosed_le hcont continuous_const
      exact (hc1.inter hc2).measurableSet
    have hxy_vol : ENNReal.ofReal ((1 / 2 : ℝ) ^ n * ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n)) ≤
        (volume.prod volume) xySet := by
      rw [Measure.prod_apply hxy_meas]
      have hfib_y : ∀ y : Fin n → ℝ,
          Set.indicator {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4}
            (fun _ => ENNReal.ofReal ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n)) y ≤
            volume (Prod.mk y ⁻¹' xySet) := by
        intro y
        by_cases hy : ∀ j, |y j| ≤ 1 / 4
        · have hy' : y ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} := hy
          simp only [Set.indicator_of_mem hy']
          have heq : Prod.mk y ⁻¹' xySet = {x : Fin n → ℝ | vecNormSq (a • x - b • y) ≤ d ^ 2} := by
            ext x; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
          rw [heq, volume_vecNormSq_shifted_le n (by linarith) hd_pos.le (b • y)]
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_right ?_ (unitBallVolReal_pos n).le
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left hd_pos.le (by linarith) ha_le) n
        · have hy' : y ∉ {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} := hy
          rw [Set.indicator_of_notMem hy']
          exact bot_le
      have hy_meas : MeasurableSet {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} := by
        rw [show {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} = ⋂ j, {y | |y j| ≤ 1 / 4} by ext; simp]
        exact MeasurableSet.iInter fun j =>
          (isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const).measurableSet
      have hy_vol : volume {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        have hset : {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} =
            Set.univ.pi fun _ : Fin n => Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
        rw [hset]
        change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
        simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
        rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num)]
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ n * ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n))
          = ENNReal.ofReal ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n) *
              volume {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4} := by
            have hnn : 0 ≤ (d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n :=
              mul_nonneg (pow_nonneg (div_nonneg hd_pos.le (by norm_num)) n) (unitBallVolReal_pos n).le
            rw [hy_vol, ← ENNReal.ofReal_mul hnn, mul_comm]
        _ = ∫⁻ y, Set.indicator {y : Fin n → ℝ | ∀ j, |y j| ≤ 1 / 4}
              (fun _ => ENNReal.ofReal ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n)) y :=
            (lintegral_indicator_const hy_meas _).symm
        _ ≤ ∫⁻ y, volume (Prod.mk y ⁻¹' xySet) := lintegral_mono hfib_y
    -- Measure-preserving orthogonal & row-split chain
    have hmpU : MeasurePreserving (fun U₂ => Qu * U₂) (matrixVolume (p + 1) n) (matrixVolume (p + 1) n) := by
      have hmeas : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
        rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ =>
          measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
      refine ⟨hmeas, ?_⟩; ext A hA
      rw [Measure.map_apply hmeas hA, matrixVolume_preimage_orth_left Qu hQu]
    have hmpV : MeasurePreserving (fun V₂ => Qv * V₂) (matrixVolume (q + 1) n) (matrixVolume (q + 1) n) := by
      have hmeas : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂) := by
        rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ =>
          measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
      refine ⟨hmeas, ?_⟩; ext A hA
      rw [Measure.map_apply hmeas hA, matrixVolume_preimage_orth_left Qv hQv]
    let eQ : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
        (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) := {
      toFun := fun UV => (Qu * UV.1, Qv * UV.2)
      invFun := fun UV => (Quᵀ * UV.1, Qvᵀ * UV.2)
      left_inv := fun UV => by simp [← Matrix.mul_assoc, hQu, hQv]
      right_inv := fun UV => by simp [← Matrix.mul_assoc, hQuQt, hQvQt]
      measurable_toFun := hmpU.measurable.prodMap hmpV.measurable
      measurable_invFun := by
        have hm1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Quᵀ * U₂) := by
          rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
          exact Finset.measurable_sum _ fun k _ =>
            measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
        have hm2 : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qvᵀ * V₂) := by
          rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
          exact Finset.measurable_sum _ fun k _ =>
            measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
        exact hm1.prodMap hm2
    }
    have hmp_row : MeasurePreserving eRow
        ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
        ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n))) :=
      (measurePreserving_splitFirstRow p n).prod (measurePreserving_splitFirstRow q n)
    have hmp_XYTS : MeasurePreserving eXYTS
        ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n)))
        ((volume.prod volume).prod (paramVolume p q n)) :=
      measurePreserving_prodFourSwap volume (matrixVolume p n) volume (matrixVolume q n)
    have hmp_eQ : MeasurePreserving eQ
        ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
        ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n)) :=
      hmpU.prod hmpV
    calc ENNReal.ofReal (t ^ n * c_fiber) * zeroVol p q n 1 (c_res * δ)
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n)) *
            (ENNReal.ofReal (ℓ ^ ((p + q) * n)) * zeroVol p q n 1 (c_res * δ)) := by
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ n * ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n) :=
            mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg (div_nonneg hd_pos.le (by norm_num)) n) (unitBallVolReal_pos n).le)
          conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul hnn]
          congr 2
          simp only [c_fiber, d]
          rw [mul_div_right_comm, mul_pow]
          ring
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * ((d / (5 / 4 : ℝ)) ^ n * unitBallVolReal n)) *
            zeroVol p q n ℓ (d ^ 2) := by
          rw [zeroVol_scale p q n hℓ_pos, show d ^ 2 / ℓ ^ 4 = c_res * δ by
            simp only [d, c_res]; rw [mul_pow, ht_sq]; ring]
      _ ≤ (volume.prod volume) xySet * zeroVol p q n ℓ (d ^ 2) := by gcongr
      _ = ((volume.prod volume).prod (paramVolume p q n)) (xySet ×ˢ tsSet) :=
          (Measure.prod_prod xySet tsSet).symm
      _ = ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
            (eQ ⁻¹' (eRow ⁻¹' (eXYTS ⁻¹' (xySet ×ˢ tsSet)))) := by
          rw [hmp_eQ.measure_preimage_equiv, hmp_row.measure_preimage_equiv,
            hmp_XYTS.measure_preimage_equiv]
      _ ≤ ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
            (Prod.mk (u', v) ⁻¹' lowerFaceSet p q n δ) := measure_mono hsub
  -- Lower bound the outer `admSet` volume
  have hadm_vol : ENNReal.ofReal ((2 * upRad) ^ p * (2 * cSh1 * d)) ≤ (volume.prod volume) admSet :=
    lowerFace_admVol_ge p q rfl hd_pos hd_le8 hcSh1_pos
      (fun s₁ s₂ h1 h2 h3 => (hSh s₁ s₂ h1 h2 h3).1) hadm_meas
  calc ENNReal.ofReal (c_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) * zeroVol p q n 1 (c_res * δ)
      = (ENNReal.ofReal (t ^ n * c_fiber) * zeroVol p q n 1 (c_res * δ)) *
          ENNReal.ofReal ((2 * upRad) ^ p * (2 * cSh1 * d)) := by
        conv_rhs =>
          rw [mul_comm (ENNReal.ofReal (t ^ n * c_fiber) * _), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [← ht_pow]; simp only [c_face, d]; ring
    _ ≤ (ENNReal.ofReal (t ^ n * c_fiber) * zeroVol p q n 1 (c_res * δ)) *
          (volume.prod volume) admSet := by gcongr
    _ = ∫⁻ uv, Set.indicator admSet
          (fun _ => ENNReal.ofReal (t ^ n * c_fiber) * zeroVol p q n 1 (c_res * δ)) uv :=
        (lintegral_indicator_const hadm_meas _).symm
    _ ≤ ∫⁻ uv, ((matrixVolume (p + 1) n).prod (matrixVolume (q + 1) n))
          (Prod.mk uv ⁻¹' lowerFaceSet p q n δ) := by
        refine lintegral_mono fun uv => ?_
        by_cases hm : uv ∈ admSet
        · rw [Set.indicator_of_mem hm]; exact hfiber uv hm
        · rw [Set.indicator_of_notMem hm]; exact bot_le

/-! ### 5. Pyramid Slicing & Cone Slicing Radial Integrals -/

/-- Canonical positive-leading pyramid `P₀ = {w ∈ box 1 | 0 < w.1 0 0, |all entries| ≤ w.1 0 0}`. -/
def leadPyramid (p q n : ℕ) :
    Set (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) :=
  {w ∈ paramBox (p + 1) (q + 1) (n + 1) 1 |
    0 < w.1 0 0 ∧ (∀ i j, |w.1 i j| ≤ w.1 0 0) ∧ (∀ i j, |w.2 i j| ≤ w.1 0 0)}

/-- Exact radial slicing formula for the canonical pyramid `leadPyramid p q n`. -/
lemma leadPyramid_sublevel_vol (p q n : ℕ) (ε : ℝ) :
    paramVolume (p + 1) (q + 1) (n + 1)
      {w ∈ leadPyramid p q n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} =
    ∫⁻ r in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (r ^ ((p + 1 + (q + 1)) * (n + 1) - 1)) *
        restVolume p q n (upperFaceSet p q n (ε / r ^ 4)) := by
  set S : Set (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) :=
    {w ∈ leadPyramid p q n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε}
  have hS_meas : MeasurableSet S := by
    have hm1 : MeasurableSet (paramBox (p + 1) (q + 1) (n + 1) 1) :=
      measurableSet_paramBox (p + 1) (q + 1) (n + 1) 1
    have h00 : Measurable (fun w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ ×
        Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ => w.1 0 0) :=
      (Matrix.measurable_apply (i := (0 : Fin (p + 1))) (j := (0 : Fin (n + 1)))).comp measurable_fst
    have hm_pos : MeasurableSet {w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ ×
        Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ | 0 < w.1 0 0} :=
      measurableSet_lt measurable_const h00
    have hm2 : MeasurableSet {w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ ×
        Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ | ∀ i j, |w.1 i j| ≤ w.1 0 0} := by
      rw [show {w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ |
          ∀ i j, |w.1 i j| ≤ w.1 0 0} = ⋂ i, ⋂ j, {w | |w.1 i j| ≤ w.1 0 0} by ext; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le
          (continuous_abs.measurable.comp
            ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst))
          h00
    have hm3 : MeasurableSet {w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ ×
        Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ | ∀ i j, |w.2 i j| ≤ w.1 0 0} := by
      rw [show {w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ |
          ∀ i j, |w.2 i j| ≤ w.1 0 0} = ⋂ i, ⋂ j, {w | |w.2 i j| ≤ w.1 0 0} by ext; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le
          (continuous_abs.measurable.comp
            ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd))
          h00
    have hm4 : MeasurableSet {w : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ ×
        Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ |
        indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} :=
      measurableSet_le (measurable_indefSymLoss 0) measurable_const
    exact (hm1.inter (hm_pos.inter (hm2.inter hm3))).inter hm4
  have hmp := measurePreserving_splitLeadEntry p q n
  let e := splitLeadEntryEquiv p q n
  have himg_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
  rw [← hmp.symm.measure_preimage_equiv S, Measure.prod_apply himg_meas]
  have hfib : ∀ r : ℝ,
      restVolume p q n (Prod.mk r ⁻¹' (e.symm ⁻¹' S)) =
        Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun r => ENNReal.ofReal (r ^ ((p + 1 + (q + 1)) * (n + 1) - 1)) *
            restVolume p q n (upperFaceSet p q n (ε / r ^ 4))) r := by
    intro r
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hr]
      have hr0 : 0 < r := hr.1
      have hr1 : r ≤ 1 := hr.2
      have hpre : Prod.mk r ⁻¹' (e.symm ⁻¹' S) = smulRest r⁻¹ ⁻¹' upperFaceSet p q n (ε / r ^ 4) := by
        ext z
        simp only [Set.mem_preimage, S, leadPyramid, paramBox, upperFaceSet, Set.mem_ofPred_eq,
          smulRest]
        have hsmul : e.symm (r, z) =
            (r • (e.symm (1, smulRest r⁻¹ z)).1, r • (e.symm (1, smulRest r⁻¹ z)).2) := by
          have h := splitLeadEntryEquiv_symm_smul r (smulRest r⁻¹ z)
          simpa [e, smulRest, smul_smul, hr0.ne'] using h
        have hloss_iff : indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (e.symm (r, z)) ≤ ε ↔
            indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (e.symm (1, smulRest r⁻¹ z)) ≤
              ε / r ^ 4 := by
          rw [hsmul, indefSymLoss_zero_smul]
          have hr4 : 0 < r ^ 4 := pow_pos hr0 4
          rw [le_div_iff₀ hr4, mul_comm]
        have hu00 : (e.symm (r, z)).1 0 0 = r := by
          simp [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply]
        have hle_iff : ∀ x : ℝ, r⁻¹ * |x| ≤ 1 ↔ |x| ≤ r := fun x => by
          rw [inv_mul_le_iff₀ hr0, mul_one]
        constructor
        · rintro ⟨⟨_, _, hUle, hVle⟩, hloss⟩
          refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, hloss_iff.mp hloss⟩
          · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff]
            have := hUle i.succ 0
            simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply, hu00] using this
          · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff]
            have := hVle i 0
            simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply, hu00] using this
          · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff]
            have := hUle i j.succ
            simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply, hu00] using this
          · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff]
            have := hVle i j.succ
            simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply, hu00] using this
        · rintro ⟨h1, h2, h3, h4, hloss⟩
          have hUle : ∀ i j, |(e.symm (r, z)).1 i j| ≤ r := by
            intro i j
            refine Fin.cases ?_ (fun j' => ?_) j
            · refine Fin.cases ?_ (fun i' => ?_) i
              · simp [hu00, abs_of_pos hr0]
              · have := h1 i'
                rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff] at this
                simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply] using this
            · have := h3 i j'
              rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff] at this
              simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply] using this
          have hVle : ∀ i j, |(e.symm (r, z)).2 i j| ≤ r := by
            intro i j
            refine Fin.cases ?_ (fun j' => ?_) j
            · have := h2 i
              rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff] at this
              simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply] using this
            · have := h4 i j'
              rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, hle_iff] at this
              simpa [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply] using this
          exact ⟨⟨⟨fun i j => (hUle i j).trans hr1, fun i j => (hVle i j).trans hr1⟩,
            hu00.symm ▸ hr0, fun i j => hu00.symm ▸ hUle i j, fun i j => hu00.symm ▸ hVle i j⟩,
            hloss_iff.mpr hloss⟩
      rw [hpre, restVolume_preimage_smul p q n hr0]
    · simp only [Set.indicator_of_notMem hr]
      have hemp : Prod.mk r ⁻¹' (e.symm ⁻¹' S) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨hU1, _⟩, hr0, _, _⟩, _⟩
        have hu00 : (e.symm (r, z)).1 0 0 = r := by
          simp [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply]
        rw [hu00] at hr0
        have hle1 : |r| ≤ 1 := by simpa [hu00] using hU1 0 0
        exact hr ⟨hr0, (abs_of_pos hr0) ▸ hle1⟩
      rw [hemp, measure_empty]
  simp_rw [hfib]
  rw [lintegral_indicator measurableSet_Ioc]

/-- Pyramid covering upper bound on `zeroVol (p + 1) (q + 1) (n + 1) 1 ε`. -/
lemma zeroVol_le_pyramids (p q n : ℕ) (ε : ℝ) :
    zeroVol (p + 1) (q + 1) (n + 1) 1 ε ≤
      ENNReal.ofReal ((2 * ((p + 1) * (n + 1)) : ℕ) : ℝ) *
        paramVolume (p + 1) (q + 1) (n + 1)
          {w ∈ leadPyramid p q n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} +
      ENNReal.ofReal ((2 * ((q + 1) * (n + 1)) : ℕ) : ℝ) *
        paramVolume (q + 1) (p + 1) (n + 1)
          {w ∈ leadPyramid q p n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
  set S := {w ∈ paramBox (p + 1) (q + 1) (n + 1) 1 |
    indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε}
  let P_U : (Fin (p + 1) × Fin (n + 1) × Bool) →
      Set (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) :=
    fun ⟨i₀, j₀, sgn⟩ =>
      {w ∈ S | (if sgn then w.1 i₀ j₀ else -w.1 i₀ j₀) > 0 ∧
        (∀ i j, |w.1 i j| ≤ if sgn then w.1 i₀ j₀ else -w.1 i₀ j₀) ∧
        (∀ i j, |w.2 i j| ≤ if sgn then w.1 i₀ j₀ else -w.1 i₀ j₀)}
  let P_V : (Fin (q + 1) × Fin (n + 1) × Bool) →
      Set (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) :=
    fun ⟨i₀, j₀, sgn⟩ =>
      {w ∈ S | (if sgn then w.2 i₀ j₀ else -w.2 i₀ j₀) > 0 ∧
        (∀ i j, |w.1 i j| ≤ if sgn then w.2 i₀ j₀ else -w.2 i₀ j₀) ∧
        (∀ i j, |w.2 i j| ≤ if sgn then w.2 i₀ j₀ else -w.2 i₀ j₀)}
  -- Every nonzero `w ∈ S` achieves its maximum absolute entry in some `P_U` or `P_V`
  have hcover : S ⊆ {((0 : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ),
        (0 : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ))} ∪
      (⋃ idx : Fin (p + 1) × Fin (n + 1) × Bool, P_U idx) ∪
      (⋃ idx : Fin (q + 1) × Fin (n + 1) × Bool, P_V idx) := by
    intro w hw
    by_cases h0 : w = (0, 0)
    · exact Or.inl (Or.inl h0)
    · -- Find the maximum of `|entry|` over the finite nonempty set `(Fin (p+1) ⊕ Fin (q+1)) × Fin (n+1)`
      let f : (Fin (p + 1) ⊕ Fin (q + 1)) × Fin (n + 1) → ℝ := fun idx =>
        match idx.1 with
        | Sum.inl i => |w.1 i idx.2|
        | Sum.inr i => |w.2 i idx.2|
      have hne : (Finset.univ : Finset ((Fin (p + 1) ⊕ Fin (q + 1)) × Fin (n + 1))).Nonempty :=
        ⟨(Sum.inl 0, 0), Finset.mem_univ _⟩
      obtain ⟨⟨r₀, j₀⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
      have hpos : 0 < f (r₀, j₀) := by
        by_contra hle
        push Not at hle
        apply h0
        apply Prod.ext <;> ext i j
        · have h1 := hmax (Sum.inl i, j) (Finset.mem_univ _)
          have h2 : |w.1 i j| ≤ 0 := h1.trans hle
          exact abs_nonpos_iff.mp h2
        · have h1 := hmax (Sum.inr i, j) (Finset.mem_univ _)
          have h2 : |w.2 i j| ≤ 0 := h1.trans hle
          exact abs_nonpos_iff.mp h2
      rcases r₀ with i₀ | i₀
      · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ?_))
        by_cases hsign : 0 ≤ w.1 i₀ j₀
        · refine ⟨(i₀, j₀, true), hw, ?_, fun i j => ?_, fun i j => ?_⟩
          · simpa [f, abs_of_nonneg hsign] using hpos
          · simpa [f, abs_of_nonneg hsign] using hmax (Sum.inl i, j) (Finset.mem_univ _)
          · simpa [f, abs_of_nonneg hsign] using hmax (Sum.inr i, j) (Finset.mem_univ _)
        · refine ⟨(i₀, j₀, false), hw, ?_, fun i j => ?_, fun i j => ?_⟩
          · simpa [f, abs_of_neg (not_le.mp hsign)] using hpos
          · simpa [f, abs_of_neg (not_le.mp hsign)] using hmax (Sum.inl i, j) (Finset.mem_univ _)
          · simpa [f, abs_of_neg (not_le.mp hsign)] using hmax (Sum.inr i, j) (Finset.mem_univ _)
      · refine Or.inr (Set.mem_iUnion.mpr ?_)
        by_cases hsign : 0 ≤ w.2 i₀ j₀
        · refine ⟨(i₀, j₀, true), hw, ?_, fun i j => ?_, fun i j => ?_⟩
          · simpa [f, abs_of_nonneg hsign] using hpos
          · simpa [f, abs_of_nonneg hsign] using hmax (Sum.inl i, j) (Finset.mem_univ _)
          · simpa [f, abs_of_nonneg hsign] using hmax (Sum.inr i, j) (Finset.mem_univ _)
        · refine ⟨(i₀, j₀, false), hw, ?_, fun i j => ?_, fun i j => ?_⟩
          · simpa [f, abs_of_neg (not_le.mp hsign)] using hpos
          · simpa [f, abs_of_neg (not_le.mp hsign)] using hmax (Sum.inl i, j) (Finset.mem_univ _)
          · simpa [f, abs_of_neg (not_le.mp hsign)] using hmax (Sum.inr i, j) (Finset.mem_univ _)
  -- Measure of singleton `{(0, 0)}` is 0 (dimension ≥ 2)
  have hzero_vol : paramVolume (p + 1) (q + 1) (n + 1)
      {((0 : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ),
        (0 : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ))} = 0 := by
    have hsub : {((0 : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ),
        (0 : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ))} ⊆
        paramBox (p + 1) (q + 1) (n + 1) 0 := by
      rintro w rfl; simp [paramBox]
    have hbox0 := paramVolume_box (p + 1) (q + 1) (n + 1) (R := 0) le_rfl
    have hpos_dim : 0 < (p + 1 + (q + 1)) * (n + 1) := by positivity
    rw [mul_zero, zero_pow hpos_dim.ne', ENNReal.ofReal_zero] at hbox0
    exact le_antisymm ((measure_mono hsub).trans_eq hbox0) bot_le
  -- Every `P_U (i₀, j₀, sgn)` has the exact same measure as `leadPyramid p q n ∩ {K ≤ ε}`
  have hPU_eq : ∀ idx : Fin (p + 1) × Fin (n + 1) × Bool,
      paramVolume (p + 1) (q + 1) (n + 1) (P_U idx) =
        paramVolume (p + 1) (q + 1) (n + 1)
          {w ∈ leadPyramid p q n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
    rintro ⟨i₀, j₀, sgn⟩
    let σ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 i₀
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let c : ℝ := if sgn then 1 else -1
    have hc_sq : c ^ 2 = 1 := by cases sgn <;> norm_num [c]
    have hc_abs : |c| = 1 := by cases sgn <;> norm_num [c]
    let gU : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ :=
      fun U => Matrix.of fun i j => c * U (σ i) (τ j)
    let gV : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ :=
      fun V => Matrix.of fun i j => V i (τ j)
    -- `gU` and `gV` are measure-preserving `MeasurableEquiv`s!
    have hgU_vol : ∀ A, matrixVolume (p + 1) (n + 1) (gU ⁻¹' A) = matrixVolume (p + 1) (n + 1) A := by
      intro A
      have hcomp : gU ⁻¹' A =
          (fun U : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ => Matrix.of fun i j => U (σ i) j) ⁻¹'
            ((fun U : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ => Matrix.of fun i j => U i (τ j)) ⁻¹'
              ((fun U : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ => c • U) ⁻¹' A)) := rfl
      rw [hcomp, matrixVolume_preimage_permRows, matrixVolume_preimage_permCols,
        matrixVolume_smul (by cases sgn <;> norm_num [c]), hc_abs, inv_one, one_pow,
        ENNReal.ofReal_one, one_mul]
    have hgV_vol : ∀ B, matrixVolume (q + 1) (n + 1) (gV ⁻¹' B) = matrixVolume (q + 1) (n + 1) B :=
      matrixVolume_preimage_permCols τ
    have hgU_meas : Measurable gU := by
      rw [Matrix.measurable_iff]; intro i j
      exact measurable_const.mul (Matrix.measurable_apply (i := σ i) (j := τ j))
    have hgV_meas : Measurable gV := by
      rw [Matrix.measurable_iff]; intro i j
      exact Matrix.measurable_apply (i := i) (j := τ j)
    have hmpU : MeasurePreserving gU (matrixVolume (p + 1) (n + 1)) (matrixVolume (p + 1) (n + 1)) :=
      ⟨hgU_meas, by ext A hA; rw [Measure.map_apply hgU_meas hA, hgU_vol]⟩
    have hmpV : MeasurePreserving gV (matrixVolume (q + 1) (n + 1)) (matrixVolume (q + 1) (n + 1)) :=
      ⟨hgV_meas, by ext B hB; rw [Measure.map_apply hgV_meas hB, hgV_vol]⟩
    let eG : (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) ≃ᵐ
        (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) := {
      toFun := Prod.map gU gV
      invFun := Prod.map gU gV
      left_inv := fun ⟨U, V⟩ => by
        apply Prod.ext <;> ext i j
        · simp only [Prod.map_apply, gU, Matrix.of_apply, σ, τ]
          rw [← mul_assoc, ← sq, hc_sq, one_mul, Equiv.swap_apply_self, Equiv.swap_apply_self]
        · simp [gV, τ]
      right_inv := fun ⟨U, V⟩ => by
        apply Prod.ext <;> ext i j
        · simp only [Prod.map_apply, gU, Matrix.of_apply, σ, τ]
          rw [← mul_assoc, ← sq, hc_sq, one_mul, Equiv.swap_apply_self, Equiv.swap_apply_self]
        · simp [gV, τ]
      measurable_toFun := hgU_meas.prodMap hgV_meas
      measurable_invFun := hgU_meas.prodMap hgV_meas
    }
    have hpre : P_U (i₀, j₀, sgn) =
        eG ⁻¹' {w ∈ leadPyramid p q n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
      ext ⟨U, V⟩
      simp only [Set.mem_preimage, P_U, S, leadPyramid, paramBox, Set.mem_ofPred_eq, eG,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Prod.map_apply]
      have hloss_eq : indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (gU U, gV V) =
          indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (U, V) := by
        unfold indefSymLoss frobeniusSq indefSymMap
        simp only [sub_zero]
        have hmap_entry : ∀ a b : Fin (n + 1),
            ((gU U)ᵀ * gU U - (gV V)ᵀ * gV V) a b = (Uᵀ * U - Vᵀ * V) (τ a) (τ b) := by
          intro a b
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, gU, gV,
            Matrix.of_apply]
          congr 1
          calc ∑ r : Fin (p + 1), c * U (σ r) (τ a) * (c * U (σ r) (τ b))
              = ∑ r : Fin (p + 1), U (σ r) (τ a) * U (σ r) (τ b) :=
                Finset.sum_congr rfl fun r _ => by
                  calc c * U (σ r) (τ a) * (c * U (σ r) (τ b))
                      = c ^ 2 * (U (σ r) (τ a) * U (σ r) (τ b)) := by ring
                    _ = U (σ r) (τ a) * U (σ r) (τ b) := by rw [hc_sq, one_mul]
            _ = ∑ r : Fin (p + 1), U r (τ a) * U r (τ b) :=
                Equiv.sum_comp σ fun r => U r (τ a) * U r (τ b)
        simp_rw [hmap_entry]
        calc ∑ a, ∑ b, ((Uᵀ * U - Vᵀ * V) (τ a) (τ b)) ^ 2
            = ∑ a, ∑ b, ((Uᵀ * U - Vᵀ * V) (τ a) b) ^ 2 :=
              Finset.sum_congr rfl fun a _ => Equiv.sum_comp τ fun b => ((Uᵀ * U - Vᵀ * V) (τ a) b) ^ 2
          _ = ∑ a, ∑ b, ((Uᵀ * U - Vᵀ * V) a b) ^ 2 :=
              Equiv.sum_comp τ fun a => ∑ b, ((Uᵀ * U - Vᵀ * V) a b) ^ 2
      have hlead : gU U 0 0 = if sgn then U i₀ j₀ else -U i₀ j₀ := by
        simp only [gU, Matrix.of_apply, σ, τ, Equiv.swap_apply_left, c]
        cases sgn <;> simp
      have hU_all : ∀ B : ℝ, (∀ i j, |gU U i j| ≤ B) ↔ (∀ i j, |U i j| ≤ B) := by
        intro B
        constructor
        · intro h i j
          have := h (σ i) (τ j)
          simpa [gU, abs_mul, hc_abs, σ, τ] using this
        · intro h i j
          simpa [gU, abs_mul, hc_abs] using h (σ i) (τ j)
      have hV_all : ∀ B : ℝ, (∀ i j, |gV V i j| ≤ B) ↔ (∀ i j, |V i j| ≤ B) := by
        intro B
        constructor
        · intro h i j
          have := h i (τ j)
          simpa [gV, τ] using this
        · intro h i j
          simpa [gV] using h i (τ j)
      rw [hloss_eq, hlead, hU_all 1, hV_all 1, hU_all, hV_all]
      tauto
    rw [hpre]
    have hmp_eG : MeasurePreserving eG
        (paramVolume (p + 1) (q + 1) (n + 1)) (paramVolume (p + 1) (q + 1) (n + 1)) :=
      hmpU.prod hmpV
    exact hmp_eG.measure_preimage_equiv _
  -- Every `P_V (i₀, j₀, sgn)` has the exact same measure as `leadPyramid q p n ∩ {K ≤ ε}` via swap!
  have hPV_eq : ∀ idx : Fin (q + 1) × Fin (n + 1) × Bool,
      paramVolume (p + 1) (q + 1) (n + 1) (P_V idx) =
        paramVolume (q + 1) (p + 1) (n + 1)
          {w ∈ leadPyramid q p n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
    rintro ⟨i₀, j₀, sgn⟩
    have hmp := measurePreserving_paramVolume_swap (p + 1) (q + 1) (n + 1)
    -- Swap `(U, V) ↦ (V, U)` maps `P_V` to the analogous `P_U` in `(q + 1, p + 1, n + 1)`
    let σ : Equiv.Perm (Fin (q + 1)) := Equiv.swap 0 i₀
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let c : ℝ := if sgn then 1 else -1
    have hc_sq : c ^ 2 = 1 := by cases sgn <;> norm_num [c]
    have hc_abs : |c| = 1 := by cases sgn <;> norm_num [c]
    let gV : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ :=
      fun V => Matrix.of fun i j => c * V (σ i) (τ j)
    let gU : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ :=
      fun U => Matrix.of fun i j => U i (τ j)
    have hgV_vol : ∀ A, matrixVolume (q + 1) (n + 1) (gV ⁻¹' A) = matrixVolume (q + 1) (n + 1) A := by
      intro A
      have hcomp : gV ⁻¹' A =
          (fun V : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ => Matrix.of fun i j => V (σ i) j) ⁻¹'
            ((fun V : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ => Matrix.of fun i j => V i (τ j)) ⁻¹'
              ((fun V : Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ => c • V) ⁻¹' A)) := rfl
      rw [hcomp, matrixVolume_preimage_permRows, matrixVolume_preimage_permCols,
        matrixVolume_smul (by cases sgn <;> norm_num [c]), hc_abs, inv_one, one_pow,
        ENNReal.ofReal_one, one_mul]
    have hgU_vol : ∀ B, matrixVolume (p + 1) (n + 1) (gU ⁻¹' B) = matrixVolume (p + 1) (n + 1) B :=
      matrixVolume_preimage_permCols τ
    have hgV_meas : Measurable gV := by
      rw [Matrix.measurable_iff]; intro i j
      exact measurable_const.mul (Matrix.measurable_apply (i := σ i) (j := τ j))
    have hgU_meas : Measurable gU := by
      rw [Matrix.measurable_iff]; intro i j
      exact Matrix.measurable_apply (i := i) (j := τ j)
    have hmpV : MeasurePreserving gV (matrixVolume (q + 1) (n + 1)) (matrixVolume (q + 1) (n + 1)) :=
      ⟨hgV_meas, by ext A hA; rw [Measure.map_apply hgV_meas hA, hgV_vol]⟩
    have hmpU : MeasurePreserving gU (matrixVolume (p + 1) (n + 1)) (matrixVolume (p + 1) (n + 1)) :=
      ⟨hgU_meas, by ext B hB; rw [Measure.map_apply hgU_meas hB, hgU_vol]⟩
    let eG : (Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) ≃ᵐ
        (Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ × Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ) := {
      toFun := fun w => (gV w.2, gU w.1)
      invFun := fun w => (gU w.2, gV w.1)
      left_inv := fun ⟨U, V⟩ => by
        apply Prod.ext <;> ext i j
        · simp [gU, τ]
        · simp only [gV, Matrix.of_apply, σ, τ]
          rw [← mul_assoc, ← sq, hc_sq, one_mul, Equiv.swap_apply_self, Equiv.swap_apply_self]
      right_inv := fun ⟨V, U⟩ => by
        apply Prod.ext <;> ext i j
        · simp only [gV, Matrix.of_apply, σ, τ]
          rw [← mul_assoc, ← sq, hc_sq, one_mul, Equiv.swap_apply_self, Equiv.swap_apply_self]
        · simp [gU, τ]
      measurable_toFun := (hgV_meas.comp measurable_snd).prodMk (hgU_meas.comp measurable_fst)
      measurable_invFun := (hgU_meas.comp measurable_snd).prodMk (hgV_meas.comp measurable_fst)
    }
    have hmp_eG : MeasurePreserving eG (paramVolume (p + 1) (q + 1) (n + 1))
        (paramVolume (q + 1) (p + 1) (n + 1)) :=
      (hmpV.prod hmpU).comp hmp
    have hpre : P_V (i₀, j₀, sgn) =
        eG ⁻¹' {w ∈ leadPyramid q p n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
      ext ⟨U, V⟩
      simp only [Set.mem_preimage, P_V, S, leadPyramid, paramBox, Set.mem_ofPred_eq, eG,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hloss_eq : indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (gV V, gU U) =
          indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (U, V) := by
        rw [← indefSymLoss_zero_swap (U, V)]
        unfold indefSymLoss frobeniusSq indefSymMap
        simp only [sub_zero]
        have hmap_entry : ∀ a b : Fin (n + 1),
            ((gV V)ᵀ * gV V - (gU U)ᵀ * gU U) a b = (Vᵀ * V - Uᵀ * U) (τ a) (τ b) := by
          intro a b
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, gU, gV,
            Matrix.of_apply]
          congr 1
          calc ∑ r : Fin (q + 1), c * V (σ r) (τ a) * (c * V (σ r) (τ b))
              = ∑ r : Fin (q + 1), V (σ r) (τ a) * V (σ r) (τ b) :=
                Finset.sum_congr rfl fun r _ => by
                  calc c * V (σ r) (τ a) * (c * V (σ r) (τ b))
                      = c ^ 2 * (V (σ r) (τ a) * V (σ r) (τ b)) := by ring
                    _ = V (σ r) (τ a) * V (σ r) (τ b) := by rw [hc_sq, one_mul]
            _ = ∑ r : Fin (q + 1), V r (τ a) * V r (τ b) :=
                Equiv.sum_comp σ fun r => V r (τ a) * V r (τ b)
        simp_rw [hmap_entry]
        calc ∑ a, ∑ b, ((Vᵀ * V - Uᵀ * U) (τ a) (τ b)) ^ 2
            = ∑ a, ∑ b, ((Vᵀ * V - Uᵀ * U) (τ a) b) ^ 2 :=
              Finset.sum_congr rfl fun a _ => Equiv.sum_comp τ fun b => ((Vᵀ * V - Uᵀ * U) (τ a) b) ^ 2
          _ = ∑ a, ∑ b, ((Vᵀ * V - Uᵀ * U) a b) ^ 2 :=
              Equiv.sum_comp τ fun a => ∑ b, ((Vᵀ * V - Uᵀ * U) a b) ^ 2
      have hlead : gV V 0 0 = if sgn then V i₀ j₀ else -V i₀ j₀ := by
        simp only [gV, Matrix.of_apply, σ, τ, Equiv.swap_apply_left, c]
        cases sgn <;> simp
      have hV_all : ∀ B : ℝ, (∀ i j, |gV V i j| ≤ B) ↔ (∀ i j, |V i j| ≤ B) := by
        intro B; constructor
        · intro h i j; simpa [gV, abs_mul, hc_abs, σ, τ] using h (σ i) (τ j)
        · intro h i j; simpa [gV, abs_mul, hc_abs] using h (σ i) (τ j)
      have hU_all : ∀ B : ℝ, (∀ i j, |gU U i j| ≤ B) ↔ (∀ i j, |U i j| ≤ B) := by
        intro B; constructor
        · intro h i j; simpa [gU, τ] using h i (τ j)
        · intro h i j; simpa [gU] using h i (τ j)
      rw [hloss_eq, hlead, hV_all 1, hU_all 1, hV_all, hU_all]
      tauto
    rw [hpre]
    exact hmp_eG.measure_preimage_equiv _
  -- Sum over all pyramids
  unfold zeroVol
  calc paramVolume (p + 1) (q + 1) (n + 1) S
      ≤ paramVolume (p + 1) (q + 1) (n + 1)
          ({(0, 0)} ∪ (⋃ idx, P_U idx) ∪ (⋃ idx, P_V idx)) := measure_mono hcover
    _ ≤ paramVolume (p + 1) (q + 1) (n + 1) {(0, 0)} +
        paramVolume (p + 1) (q + 1) (n + 1) (⋃ idx, P_U idx) +
        paramVolume (p + 1) (q + 1) (n + 1) (⋃ idx, P_V idx) := by
        calc paramVolume (p + 1) (q + 1) (n + 1)
              ({(0, 0)} ∪ (⋃ idx, P_U idx) ∪ (⋃ idx, P_V idx))
            ≤ paramVolume (p + 1) (q + 1) (n + 1) ({(0, 0)} ∪ (⋃ idx, P_U idx)) +
              paramVolume (p + 1) (q + 1) (n + 1) (⋃ idx, P_V idx) := measure_union_le _ _
          _ ≤ _ := by gcongr; exact measure_union_le _ _
    _ ≤ 0 + (∑ idx : Fin (p + 1) × Fin (n + 1) × Bool, paramVolume (p + 1) (q + 1) (n + 1) (P_U idx)) +
        (∑ idx : Fin (q + 1) × Fin (n + 1) × Bool, paramVolume (p + 1) (q + 1) (n + 1) (P_V idx)) := by
        rw [hzero_vol]
        gcongr <;> exact measure_iUnion_fintype_le _ _
    _ = ENNReal.ofReal ((2 * ((p + 1) * (n + 1)) : ℕ) : ℝ) *
          paramVolume (p + 1) (q + 1) (n + 1)
            {w ∈ leadPyramid p q n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} +
        ENNReal.ofReal ((2 * ((q + 1) * (n + 1)) : ℕ) : ℝ) *
          paramVolume (q + 1) (p + 1) (n + 1)
            {w ∈ leadPyramid q p n | indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
        simp_rw [hPU_eq, hPV_eq, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        congr 2 <;> [rw [ENNReal.ofReal_natCast]; rw [ENNReal.ofReal_natCast]] <;> push_cast <;> ring

/-- Lower cone radial slicing inequality inside `paramBox (p + 1) (q + 1) (n + 1) 1`. -/
lemma lowerCone_le_zeroVol (p q n : ℕ) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hr12 : r₀ ≤ 1 / 2) :
    ∫⁻ r in Set.Ioc r₀ (1 / 2),
      ENNReal.ofReal (r ^ ((p + 1 + (q + 1)) * (n + 1) - 1)) *
        restVolume p q n (lowerFaceSet p q n (ε / r ^ 4)) ≤
    zeroVol (p + 1) (q + 1) (n + 1) 1 ε := by
  set S := {w ∈ paramBox (p + 1) (q + 1) (n + 1) 1 |
    indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε}
  have hS_meas : MeasurableSet S :=
    (measurableSet_paramBox (p + 1) (q + 1) (n + 1) 1).inter
      (measurableSet_le (measurable_indefSymLoss 0) measurable_const)
  have hmp := measurePreserving_splitLeadEntry p q n
  let e := splitLeadEntryEquiv p q n
  unfold zeroVol
  rw [← hmp.symm.measure_preimage_equiv S, Measure.prod_apply (e.symm.measurable hS_meas),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Set.Ioc r₀ (1 / 2)
  · simp only [Set.indicator_of_mem hr]
    have hr0 : 0 < r := hr₀.trans hr.1
    have hr2 : r ≤ 1 / 2 := hr.2
    rw [← restVolume_preimage_smul p q n hr0]
    refine measure_mono fun z hz => ?_
    simp only [Set.mem_preimage, lowerFaceSet, Set.mem_ofPred_eq, smulRest] at hz
    rcases hz with ⟨h1, h2, h3, h4, hloss⟩
    have hsmul : e.symm (r, z) =
        (r • (e.symm (1, smulRest r⁻¹ z)).1, r • (e.symm (1, smulRest r⁻¹ z)).2) := by
      have h := splitLeadEntryEquiv_symm_smul r (smulRest r⁻¹ z)
      simpa [e, smulRest, smul_smul, hr0.ne'] using h
    have hle_r : ∀ x : ℝ, ∀ B : ℝ, r⁻¹ * |x| ≤ B → |x| ≤ r * B := fun x B h => by
      rwa [inv_mul_le_iff₀ hr0] at h
    refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
    · refine Fin.cases ?_ (fun j' => ?_) j
      · refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply,
            Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, abs_of_pos hr0]
          linarith
        · have hx := h1 i'
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0] at hx
          have := hle_r _ 1 hx
          simp only [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply,
            Matrix.of_apply, Fin.cases_zero, Fin.cons_succ]
          linarith
      · have hx := h3 i j'
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0] at hx
        have := hle_r _ 1 hx
        simp only [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply,
          Matrix.of_apply, Fin.cases_succ]
        linarith
    · refine Fin.cases ?_ (fun j' => ?_) j
      · have hx := h2 i
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0] at hx
        have := hle_r _ (5 / 4) hx
        simp only [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply,
          Matrix.of_apply, Fin.cases_zero]
        linarith
      · have hx := h4 i j'
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0] at hx
        have := hle_r _ 1 hx
        simp only [e, splitLeadEntryEquiv_symm_apply, splitFirstColEquiv_symm_apply,
          Matrix.of_apply, Fin.cases_succ]
        linarith
    · rw [hsmul, indefSymLoss_zero_smul]
      have hr4 : 0 < r ^ 4 := pow_pos hr0 4
      have hle := (le_div_iff₀ hr4).mp hloss
      change indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (e.symm (1, smulRest r⁻¹ z)) * r ^ 4 ≤ ε at hle
      linarith
  · simp only [Set.indicator_of_notMem hr, zero_le]

/-! ### 6. Strong Induction Assembly for `zeroTarget_box_one_rlct` and `zeroTarget_global_rlct` -/

/-- Helper bounding the radial pyramid integral given inductive upper scaling on `(p, q, n)`. -/
lemma pyramid_radial_upper {p q n : ℕ}
    (hIH : HasVolumeScaling (paramVolume p q n)
      (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin n) (Fin n) ℝ))
      (paramBox p q n 1) (indefSymRlct p q n 0 0) (indefSymMultBox p q n 0 0)) :
    HasVolumeUpper (paramVolume (p + 1) (q + 1) (n + 1))
      (indefSymLoss (p := p + 1) (q := q + 1) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (leadPyramid p q n)
      (indefSymRlct (p + 1) (q + 1) (n + 1) 0 0)
      (indefSymMultBox (p + 1) (q + 1) (n + 1) 0 0) := by
  set D := (p + 1 + (q + 1)) * (n + 1)
  set lam_s := indefSymRlct (p + 1) (q + 1) (n + 1) 0 0
  set m_s := indefSymMultBox p q n 0 0
  set m_new := indefSymMultBox (p + 1) (q + 1) (n + 1) 0 0
  obtain ⟨α, hα_eq, hα_zero⟩ := radial_gap_nat p q n
  obtain ⟨C_face, C_res, hCface, hCres, hFace⟩ := upperFaceVol_le p q n
  rcases hIH with ⟨hm_s, _, c₂, ε_ih, hc₁_ih, hc12_ih, hε_ih, hε_ih_half, hvol_ih⟩
  have hc₂ : 0 < c₂ := hc₁_ih.trans_le hc12_ih
  obtain ⟨_, k₂, ε_sc, hk₁, hk12, hε_sc, _, hscale⟩ := log_scale_equiv
    (c := C_res) (lam := indefSymRlct p q n 0 0) hCres m_s
  have hk₂ : 0 < k₂ := hk₁.trans_le hk12
  let δ₀ : ℝ := min (1 / 4) (min ε_sc (ε_ih / C_res))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (by norm_num) (lt_min hε_sc (div_pos hε_ih hCres))
  have hδ₀_le4 : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀_sc : δ₀ ≤ ε_sc := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_ih : C_res * δ₀ ≤ ε_ih := by
    have h : δ₀ ≤ ε_ih / C_res := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀' hCres).mp h
  -- Upper bound on `upperFaceSet p q n δ` for `0 < δ < δ₀`
  have hface_small : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      restVolume p q n (upperFaceSet p q n δ) ≤
        ENNReal.ofReal (C_face * c₂ * k₂ * δ ^ lam_s * (-Real.log δ) ^ (m_s - 1)) := by
    intro δ hδ hδ_lt
    have hδ4 : δ ≤ 1 / 4 := hδ_lt.le.trans hδ₀_le4
    have hCδ_lt : C_res * δ < ε_ih :=
      (mul_lt_mul_of_pos_left hδ_lt hCres).trans_le hδ₀_ih
    have hsc := (hscale δ hδ (hδ_lt.trans_le hδ₀_sc)).2.2
    have hih := (hvol_ih (C_res * δ) (mul_pos hCres hδ) hCδ_lt).2
    have hlog_nn : 0 ≤ -Real.log δ := by
      have : δ < 1 := hδ4.trans_lt (by norm_num); linarith [Real.log_neg hδ this]
    calc restVolume p q n (upperFaceSet p q n δ)
        ≤ ENNReal.ofReal (C_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            zeroVol p q n 1 (C_res * δ) := hFace δ hδ hδ4
      _ ≤ ENNReal.ofReal (C_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (c₂ * (C_res * δ) ^ indefSymRlct p q n 0 0 *
              (-Real.log (C_res * δ)) ^ (m_s - 1)) := mul_le_mul' le_rfl hih
      _ ≤ ENNReal.ofReal (C_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (c₂ * k₂ * (δ ^ indefSymRlct p q n 0 0 * (-Real.log δ) ^ (m_s - 1))) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left hsc hc₂.le
            linarith))
      _ = ENNReal.ofReal (C_face * c₂ * k₂ * δ ^ lam_s * (-Real.log δ) ^ (m_s - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : δ ^ (((n + 1 : ℕ) : ℝ) / 2) * δ ^ indefSymRlct p q n 0 0 = δ ^ lam_s := by
            rw [← Real.rpow_add hδ, ← indefSymRlct_zero_step]
          calc C_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2) *
                (c₂ * k₂ * (δ ^ indefSymRlct p q n 0 0 * (-Real.log δ) ^ (m_s - 1)))
              = C_face * c₂ * k₂ * (δ ^ (((n + 1 : ℕ) : ℝ) / 2) * δ ^ indefSymRlct p q n 0 0) *
                  (-Real.log δ) ^ (m_s - 1) := by ring
            _ = _ := by rw [hpow]
  -- Choose `ε₁` small enough that `r₀ = (ε / (δ₀/2))^{1/4} < 1/4` and `-log ε` dominates constants
  let δ₁ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < δ₀ := half_lt_self hδ₀_pos
  have hδ₁_lt1 : δ₁ < 1 := hδ₁_lt.trans_le (hδ₀_le4.trans (by norm_num))
  have hlogδ₁_pos : 0 < -Real.log δ₁ := by linarith [Real.log_neg hδ₁_pos hδ₁_lt1]
  -- Trivial upper bound on `restVolume (upperFaceSet p q n _)` for the inner region `[0, r₀]`
  have hrest_box_vol : restVolume p q n {z : RestParam p q n |
      (∀ i, |z.1.1 i| ≤ 1) ∧ (∀ i, |z.1.2 i| ≤ 1) ∧
      (∀ i j, |z.2.1 i j| ≤ 1) ∧ (∀ i j, |z.2.2 i j| ≤ 1)} =
      ENNReal.ofReal ((2 : ℝ) ^ (D - 1)) := by
    have h1 : volume {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} = ENNReal.ofReal ((2 : ℝ) ^ p) := by
      have hset : {u' : Fin p → ℝ | ∀ i, |u' i| ≤ 1} = Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
        ext u'; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      rw [hset]; change (Measure.pi fun _ : Fin p => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]; simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num)]
    have h2 : volume {v : Fin (q + 1) → ℝ | ∀ i, |v i| ≤ 1} = ENNReal.ofReal ((2 : ℝ) ^ (q + 1)) := by
      have hset : {v : Fin (q + 1) → ℝ | ∀ i, |v i| ≤ 1} = Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      rw [hset]; change (Measure.pi fun _ : Fin (q + 1) => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]; simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num)]
    have h3 : matrixVolume (p + 1) n {U₂ | ∀ i j, |U₂ i j| ≤ 1} =
        ENNReal.ofReal ((2 : ℝ) ^ ((p + 1) * n)) := by
      simpa using matrixVolume_box (p + 1) n (R := 1) zero_le_one
    have h4 : matrixVolume (q + 1) n {V₂ | ∀ i j, |V₂ i j| ≤ 1} =
        ENNReal.ofReal ((2 : ℝ) ^ ((q + 1) * n)) := by
      simpa using matrixVolume_box (q + 1) n (R := 1) zero_le_one
    have hprod : {z : RestParam p q n |
        (∀ i, |z.1.1 i| ≤ 1) ∧ (∀ i, |z.1.2 i| ≤ 1) ∧
        (∀ i j, |z.2.1 i j| ≤ 1) ∧ (∀ i j, |z.2.2 i j| ≤ 1)} =
        ({u' | ∀ i, |u' i| ≤ 1} ×ˢ {v | ∀ i, |v i| ≤ 1}) ×ˢ
        ({U₂ | ∀ i j, |U₂ i j| ≤ 1} ×ˢ {V₂ | ∀ i j, |V₂ i j| ≤ 1}) := by
      ext ⟨⟨u', v⟩, ⟨U₂, V₂⟩⟩
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
             fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
    unfold restVolume
    rw [hprod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, h1, h2, h3, h4,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← pow_add, ← pow_add, ← pow_add]
    congr 2
    have hD1 : 1 ≤ D := Nat.mul_pos (by omega) (Nat.succ_pos n)
    zify [hD1]; simp only [D]; push_cast; ring
  have hface_triv : ∀ δ : ℝ, restVolume p q n (upperFaceSet p q n δ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (D - 1)) := by
    intro δ
    rw [← hrest_box_vol]
    exact measure_mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hD_ge : 4 * lam_s ≤ (D : ℝ) := by linarith
  have hD_pos : 1 ≤ D := Nat.mul_pos (by omega) (Nat.succ_pos n)
  -- Split by `α = 0` (`p = 0 ∧ q = 0`, `m_s = 1`, `m_new = 2`) vs `α ≥ 1` (`m_new = m_s`)
  by_cases hα0 : α = 0
  · obtain ⟨rfl, rfl⟩ := hα_zero.mp hα0
    have hm1 : m_s = 1 := (indefSymMultBox_zero_step_zero n).2
    have hm2 : m_new = 2 := (indefSymMultBox_zero_step_zero n).1
    have hD4lam : (D : ℝ) = 4 * lam_s := by
      simp only [D, lam_s]; rw [hα0] at hα_eq; push_cast at hα_eq ⊢; linarith
    let C_in : ℝ := (2 : ℝ) ^ (D - 1) / (δ₁ ^ ((D : ℝ) / 4))
    let C_out : ℝ := C_face * c₂ * k₂
    let ε_cut := min (δ₁ / 256) (Real.exp (-max 2 (2 * |Real.log δ₁|)))
    have hε_cut_pos : 0 < ε_cut := lt_min (by positivity) (Real.exp_pos _)
    have hε_cut_half : ε_cut < 1 / 2 :=
      (min_le_left _ _).trans_lt (by have : δ₁ ≤ 1 / 4 := hδ₁_lt.le.trans hδ₀_le4; linarith)
    refine ⟨by omega, C_in + C_out, ε_cut, by positivity, hε_cut_pos, hε_cut_half, fun ε hε hlt => ?_⟩
    rw [leadPyramid_sublevel_vol]
    set r₀ := (ε / δ₁) ^ ((1 : ℝ) / 4)
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hε hδ₁_pos) _
    have hr₀_4 : r₀ ^ 4 = ε / δ₁ := by
      simp only [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hδ₁_pos).le]; norm_num
    have hr₀_le4 : r₀ ≤ 1 / 4 := by
      have h1 : ε / δ₁ ≤ (1 / 4 : ℝ) ^ 4 := by
        have := (lt_of_lt_of_le hlt (min_le_left _ _)).le
        rw [div_le_iff₀ hδ₁_pos]; norm_num at this ⊢; linarith
      calc r₀ = (ε / δ₁) ^ ((1 : ℝ) / 4) := rfl
        _ ≤ ((1 / 4 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 1 / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hr₀_le1 : r₀ ≤ 1 := hr₀_le4.trans (by norm_num)
    have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 r₀ ∪ Set.Ioc r₀ 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hr₀_pos.le hr₀_le1).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r₀) (Set.Ioc r₀ 1) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hlog_big : max 2 (2 * |Real.log δ₁|) ≤ -Real.log ε := by
      have h1 : ε ≤ Real.exp (-max 2 (2 * |Real.log δ₁|)) :=
        (lt_of_lt_of_le hlt (min_le_right _ _)).le
      have := Real.log_le_log hε h1; rw [Real.log_exp] at this; linarith
    have hlog_ge1 : 1 ≤ -Real.log ε := le_trans (by norm_num) ((le_max_left _ _).trans hlog_big)
    -- Inner integral `[0, r₀]`: `≤ 2^(D-1) * r₀^D = C_in * ε^lam_s ≤ C_in * ε^lam_s * (-log ε)`
    have hinner : ∫⁻ r in Set.Ioc (0 : ℝ) r₀,
        ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4)) ≤
        ENNReal.ofReal (C_in * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) := by
      have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
          ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4)) ≤
            ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) := by
        intro r hr
        calc ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4))
            ≤ ENNReal.ofReal (r₀ ^ (D - 1)) * ENNReal.ofReal ((2 : ℝ) ^ (D - 1)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2 _)) (hface_triv _)
          _ = ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) :=
              (ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le _)).symm
      calc ∫⁻ r in Set.Ioc (0 : ℝ) r₀,
            ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4))
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) r₀, ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) * ENNReal.ofReal r₀ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (D - 1) * r₀ ^ D) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : r₀ ^ D = r₀ ^ (D - 1) * r₀ := by
              have hD1 : D = (D - 1) + 1 := (Nat.sub_add_cancel hD_pos).symm
              conv_lhs => rw [hD1]
              rw [pow_succ]
            rw [hpow]; ring
        _ ≤ ENNReal.ofReal (C_in * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) := by
            apply ENNReal.ofReal_le_ofReal
            have hrD : r₀ ^ D = ε ^ lam_s / δ₁ ^ ((D : ℝ) / 4) := by
              simp only [r₀]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hδ₁_pos).le,
                Real.div_rpow hε.le hδ₁_pos.le]
              have h4 : (1 / 4 : ℝ) * (D : ℝ) = lam_s := by linarith
              have h4' : (1 / 4 : ℝ) * (D : ℝ) = (D : ℝ) / 4 := by ring
              rw [h4']
              congr 1
              rw [← h4', h4]
            rw [hrD, hm2]
            simp only [Nat.reduceSub, pow_one]
            have h1 : (2 : ℝ) ^ (D - 1) * (ε ^ lam_s / δ₁ ^ ((D : ℝ) / 4)) = C_in * ε ^ lam_s := by
              simp only [C_in]; ring
            rw [h1]
            exact le_mul_of_one_le_right (by positivity) hlog_ge1
    -- Outer integral `[r₀, 1]`: `r^(D-1) * (ε/r^4)^lam_s = ε^lam_s * r⁻¹`, integrates to `log(1/r₀)`!
    have houter : ∫⁻ r in Set.Ioc r₀ 1,
        ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4)) ≤
        ENNReal.ofReal (C_out * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) := by
      have hpt : ∀ r ∈ Set.Ioc r₀ 1,
          ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4)) ≤
            ENNReal.ofReal (C_out * ε ^ lam_s) * ENNReal.ofReal r⁻¹ := by
        intro r hr
        have hr_pos : 0 < r := hr₀_pos.trans hr.1
        have hδ_lt : ε / r ^ 4 < δ₀ := by
          have hr4_ge : r₀ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hr₀_pos.le hr.1.le 4
          have : ε / r ^ 4 ≤ ε / r₀ ^ 4 := div_le_div_of_nonneg_left hε.le (pow_pos hr₀_pos 4) hr4_ge
          rw [hr₀_4, div_div_cancel₀ hε.ne'] at this
          exact this.trans_lt hδ₁_lt
        have hf := hface_small (ε / r ^ 4) (div_pos hε (pow_pos hr_pos 4)) hδ_lt
        rw [hm1] at hf
        simp only [Nat.sub_self, pow_zero, mul_one] at hf
        calc ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4))
            ≤ ENNReal.ofReal (r ^ (D - 1)) * ENNReal.ofReal (C_out * (ε / r ^ 4) ^ lam_s) := by
              gcongr
          _ = ENNReal.ofReal (C_out * ε ^ lam_s) * ENNReal.ofReal r⁻¹ := by
              rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hr4 : (ε / r ^ 4) ^ lam_s = ε ^ lam_s / r ^ (4 * lam_s) := by
                rw [Real.div_rpow hε.le (pow_nonneg hr_pos.le 4),
                  ← Real.rpow_natCast r 4, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
              rw [hr4, show (4 : ℝ) * lam_s = (D : ℝ) by linarith, Real.rpow_natCast]
              have hD1 : r ^ D = r ^ (D - 1) * r := by
                have : D = (D - 1) + 1 := (Nat.sub_add_cancel hD_pos).symm
                conv_lhs => rw [this, pow_succ]
              rw [hD1]
              have hr_ne : r ≠ 0 := hr_pos.ne'
              have hrD_ne : r ^ (D - 1) ≠ 0 := pow_ne_zero _ hr_ne
              field_simp [hr_ne, hrD_ne]
      calc ∫⁻ r in Set.Ioc r₀ 1,
            ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (upperFaceSet 0 0 n (ε / r ^ 4))
          ≤ ∫⁻ r in Set.Ioc r₀ 1, ENNReal.ofReal (C_out * ε ^ lam_s) * ENNReal.ofReal r⁻¹ :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = ENNReal.ofReal (C_out * ε ^ lam_s) * ∫⁻ r in Set.Ioc r₀ 1, ENNReal.ofReal r⁻¹ :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_inv)
        _ = ENNReal.ofReal (C_out * ε ^ lam_s) * ENNReal.ofReal (Real.log (1 / r₀)) := by
            rw [radial_lintegral_upper_zero hr₀_pos hr₀_le1]
        _ ≤ ENNReal.ofReal (C_out * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), hm2]
            simp only [Nat.reduceSub, pow_one]
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlog_eq : Real.log (1 / r₀) = (1 / 4 : ℝ) * (-Real.log ε + Real.log δ₁) := by
              simp only [r₀]
              rw [one_div, Real.log_inv, Real.log_rpow (div_pos hε hδ₁_pos),
                Real.log_div hε.ne' hδ₁_pos.ne']
              ring
            rw [hlog_eq]
            have h1 : Real.log δ₁ ≤ |Real.log δ₁| := le_abs_self _
            have h2 : 2 * |Real.log δ₁| ≤ -Real.log ε := (le_max_right _ _).trans hlog_big
            linarith
    calc _ ≤ ENNReal.ofReal (C_in * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) +
              ENNReal.ofReal (C_out * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) :=
          add_le_add hinner houter
      _ = ENNReal.ofReal ((C_in + C_out) * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · -- Case `α ≥ 1`: radial integral converges at `0` and preserves `m_new = m_s`!
    have hα1 : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hα0
    have hm_eq : m_new = m_s := indefSymMultBox_zero_step_ne (mt hα_zero.mpr hα0)
    let C_in : ℝ := (2 : ℝ) ^ (D - 1) / (δ₁ ^ ((D : ℝ) / 4))
    let C_out : ℝ := C_face * c₂ * k₂ * (2 : ℝ) ^ (m_s - 1)
    let ε_cut := min (δ₁ / 256) (Real.exp (-max 2 (2 * (1 + |Real.log δ₁|))))
    have hε_cut_pos : 0 < ε_cut := lt_min (by positivity) (Real.exp_pos _)
    have hε_cut_half : ε_cut < 1 / 2 :=
      (min_le_left _ _).trans_lt (by have : δ₁ ≤ 1 / 4 := hδ₁_lt.le.trans hδ₀_le4; linarith)
    refine ⟨hm_eq ▸ hm_s, C_in + C_out, ε_cut, by positivity, hε_cut_pos, hε_cut_half,
      fun ε hε hlt => ?_⟩
    rw [leadPyramid_sublevel_vol, hm_eq]
    set r₀ := (ε / δ₁) ^ ((1 : ℝ) / 4)
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hε hδ₁_pos) _
    have hr₀_4 : r₀ ^ 4 = ε / δ₁ := by
      simp only [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hδ₁_pos).le]; norm_num
    have hr₀_le4 : r₀ ≤ 1 / 4 := by
      have h1 : ε / δ₁ ≤ (1 / 4 : ℝ) ^ 4 := by
        have := (lt_of_lt_of_le hlt (min_le_left _ _)).le
        rw [div_le_iff₀ hδ₁_pos]; norm_num at this ⊢; linarith
      calc r₀ = (ε / δ₁) ^ ((1 : ℝ) / 4) := rfl
        _ ≤ ((1 / 4 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 1 / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hr₀_le1 : r₀ ≤ 1 := hr₀_le4.trans (by norm_num)
    have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 r₀ ∪ Set.Ioc r₀ 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hr₀_pos.le hr₀_le1).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r₀) (Set.Ioc r₀ 1) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hlog_big : max 2 (2 * (1 + |Real.log δ₁|)) ≤ -Real.log ε := by
      have h1 : ε ≤ Real.exp (-max 2 (2 * (1 + |Real.log δ₁|))) :=
        (lt_of_lt_of_le hlt (min_le_right _ _)).le
      have := Real.log_le_log hε h1; rw [Real.log_exp] at this; linarith
    have hlog_ge1 : 1 ≤ -Real.log ε := le_trans (by norm_num) ((le_max_left _ _).trans hlog_big)
    -- Inner integral `[0, r₀]`: `r₀^D = (ε/δ₁)^{D/4} ≤ ε^lam_s / δ₁^{D/4}` (since `ε < 1`, `D/4 ≥ lam_s`)
    have hinner : ∫⁻ r in Set.Ioc (0 : ℝ) r₀,
        ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4)) ≤
        ENNReal.ofReal (C_in * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
      have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
          ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4)) ≤
            ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) := by
        intro r hr
        calc ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4))
            ≤ ENNReal.ofReal (r₀ ^ (D - 1)) * ENNReal.ofReal ((2 : ℝ) ^ (D - 1)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2 _)) (hface_triv _)
          _ = ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) :=
              (ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le _)).symm
      calc ∫⁻ r in Set.Ioc (0 : ℝ) r₀,
            ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4))
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) r₀, ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = ENNReal.ofReal (r₀ ^ (D - 1) * (2 : ℝ) ^ (D - 1)) * ENNReal.ofReal r₀ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (D - 1) * r₀ ^ D) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : r₀ ^ D = r₀ ^ (D - 1) * r₀ := by
              have hD1 : D = (D - 1) + 1 := (Nat.sub_add_cancel hD_pos).symm
              conv_lhs => rw [hD1]
              rw [pow_succ]
            rw [hpow]; ring
        _ ≤ ENNReal.ofReal (C_in * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
            apply ENNReal.ofReal_le_ofReal
            have hrD : r₀ ^ D = ε ^ ((D : ℝ) / 4) / δ₁ ^ ((D : ℝ) / 4) := by
              simp only [r₀]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hδ₁_pos).le,
                Real.div_rpow hε.le hδ₁_pos.le, show (1 / 4 : ℝ) * (D : ℝ) = (D : ℝ) / 4 by ring]
            have hε_le : ε ^ ((D : ℝ) / 4) ≤ ε ^ lam_s :=
              Real.rpow_le_rpow_of_exponent_ge hε (hlt.trans hε_cut_half |>.le.trans (by norm_num))
                (by linarith)
            have h1 : (2 : ℝ) ^ (D - 1) * r₀ ^ D ≤ C_in * ε ^ lam_s := by
              rw [hrD]
              calc (2 : ℝ) ^ (D - 1) * (ε ^ ((D : ℝ) / 4) / δ₁ ^ ((D : ℝ) / 4))
                  ≤ (2 : ℝ) ^ (D - 1) * (ε ^ lam_s / δ₁ ^ ((D : ℝ) / 4)) := by gcongr
                _ = C_in * ε ^ lam_s := by simp only [C_in]; ring
            exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog_ge1))
    -- Outer integral `[r₀, 1]`: `r^(D-1) * (ε/r^4)^lam_s * (-log(ε/r^4))^(m_s-1) ≤ C * ε^lam_s * (-log ε)^(m_s-1)`!
    have houter : ∫⁻ r in Set.Ioc r₀ 1,
        ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4)) ≤
        ENNReal.ofReal (C_out * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
      have hpt : ∀ r ∈ Set.Ioc r₀ 1,
          ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4)) ≤
            ENNReal.ofReal (C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
        intro r hr
        have hr_pos : 0 < r := hr₀_pos.trans hr.1
        have hδ_lt : ε / r ^ 4 < δ₀ := by
          have hr4_ge : r₀ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hr₀_pos.le hr.1.le 4
          have : ε / r ^ 4 ≤ ε / r₀ ^ 4 := div_le_div_of_nonneg_left hε.le (pow_pos hr₀_pos 4) hr4_ge
          rw [hr₀_4, div_div_cancel₀ hε.ne'] at this
          exact this.trans_lt hδ₁_lt
        have hf := hface_small (ε / r ^ 4) (div_pos hε (pow_pos hr_pos 4)) hδ_lt
        have hlog_le : -Real.log (ε / r ^ 4) ≤ -Real.log ε := by
          rw [Real.log_div hε.ne' (pow_ne_zero 4 hr_pos.ne')]
          have hr4_le1 : r ^ 4 ≤ 1 := pow_le_one₀ hr_pos.le hr.2
          have : Real.log (r ^ 4) ≤ 0 := Real.log_nonpos (pow_nonneg hr_pos.le 4) hr4_le1
          linarith
        have hlog_nn : 0 ≤ -Real.log (ε / r ^ 4) := by
          have : ε / r ^ 4 < 1 := hδ_lt.trans_le (hδ₀_le4.trans (by norm_num))
          linarith [Real.log_neg (div_pos hε (pow_pos hr_pos 4)) this]
        calc ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4))
            ≤ ENNReal.ofReal (r ^ (D - 1)) *
                ENNReal.ofReal (C_face * c₂ * k₂ * (ε / r ^ 4) ^ lam_s *
                  (-Real.log (ε / r ^ 4)) ^ (m_s - 1)) := by gcongr
          _ = ENNReal.ofReal (C_face * c₂ * k₂ * ε ^ lam_s * r ^ (α - 1) *
                (-Real.log (ε / r ^ 4)) ^ (m_s - 1)) := by
              rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
              congr 1
              have hr4 : (ε / r ^ 4) ^ lam_s = ε ^ lam_s / r ^ (4 * lam_s) := by
                rw [Real.div_rpow hε.le (pow_nonneg hr_pos.le 4),
                  ← Real.rpow_natCast r 4, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
              have hr_pow_eq : r ^ (D - 1) / r ^ (4 * lam_s) = r ^ (α - 1) := by
                rw [← Real.rpow_natCast r (D - 1), ← Real.rpow_sub hr_pos, ← Real.rpow_natCast r (α - 1)]
                congr 1
                rw [Nat.cast_sub hD_pos, Nat.cast_sub hα1, Nat.cast_one]
                linarith
              rw [hr4]
              calc r ^ (D - 1) * (C_face * c₂ * k₂ * (ε ^ lam_s / r ^ (4 * lam_s)) *
                    (-Real.log (ε / r ^ 4)) ^ (m_s - 1))
                  = C_face * c₂ * k₂ * ε ^ lam_s * (r ^ (D - 1) / r ^ (4 * lam_s)) *
                    (-Real.log (ε / r ^ 4)) ^ (m_s - 1) := by ring
                _ = _ := by rw [hr_pow_eq]
          _ ≤ ENNReal.ofReal (C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
              apply ENNReal.ofReal_le_ofReal
              have hr_le1 : r ^ (α - 1) ≤ 1 := pow_le_one₀ hr_pos.le hr.2
              have hlp : (-Real.log (ε / r ^ 4)) ^ (m_s - 1) ≤ (-Real.log ε) ^ (m_s - 1) :=
                pow_le_pow_left₀ hlog_nn hlog_le _
              calc C_face * c₂ * k₂ * ε ^ lam_s * r ^ (α - 1) * (-Real.log (ε / r ^ 4)) ^ (m_s - 1)
                  ≤ C_face * c₂ * k₂ * ε ^ lam_s * 1 * (-Real.log ε) ^ (m_s - 1) := by
                    gcongr
                _ = C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1) := by ring
      calc ∫⁻ r in Set.Ioc r₀ 1,
            ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (upperFaceSet p q n (ε / r ^ 4))
          ≤ ∫⁻ _ in Set.Ioc r₀ 1,
              ENNReal.ofReal (C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = ENNReal.ofReal (C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) *
              ENNReal.ofReal (1 - r₀) := by rw [setLIntegral_const, Real.volume_Ioc]
        _ ≤ ENNReal.ofReal (C_out * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h1 : 1 - r₀ ≤ 1 := by linarith
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m_s - 1) := one_le_pow₀ (by norm_num)
            have hfac : 0 ≤ C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1) := by
              have : 0 ≤ -Real.log ε := by linarith
              positivity
            calc C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1) * (1 - r₀)
                ≤ C_face * c₂ * k₂ * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1) * 1 :=
                  mul_le_mul_of_nonneg_left h1 hfac
              _ ≤ (C_face * c₂ * k₂ * (2 : ℝ) ^ (m_s - 1)) * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1) := by
                  have := mul_le_mul_of_nonneg_left h2 hfac
                  linarith
    calc _ ≤ ENNReal.ofReal (C_in * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) +
              ENNReal.ofReal (C_out * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) :=
          add_le_add hinner houter
      _ = ENNReal.ofReal ((C_in + C_out) * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- Helper bounding the lower cone radial integral given inductive lower scaling on `(p, q, n)`. -/
lemma cone_radial_lower {p q n : ℕ}
    (hIH : HasVolumeScaling (paramVolume p q n)
      (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin n) (Fin n) ℝ))
      (paramBox p q n 1) (indefSymRlct p q n 0 0) (indefSymMultBox p q n 0 0)) :
    HasVolumeLower (paramVolume (p + 1) (q + 1) (n + 1))
      (indefSymLoss (p := p + 1) (q := q + 1) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (paramBox (p + 1) (q + 1) (n + 1) 1)
      (indefSymRlct (p + 1) (q + 1) (n + 1) 0 0)
      (indefSymMultBox (p + 1) (q + 1) (n + 1) 0 0) := by
  set D := (p + 1 + (q + 1)) * (n + 1)
  set lam_s := indefSymRlct (p + 1) (q + 1) (n + 1) 0 0
  set m_s := indefSymMultBox p q n 0 0
  set m_new := indefSymMultBox (p + 1) (q + 1) (n + 1) 0 0
  obtain ⟨α, hα_eq, hα_zero⟩ := radial_gap_nat p q n
  obtain ⟨c_face, c_res, hcface, hcres, hFace⟩ := lowerFaceVol_ge p q n
  rcases hIH with ⟨hm_s, c₁, _, ε_ih, hc₁, _, hε_ih, _, hvol_ih⟩
  obtain ⟨k₁, _, ε_sc, hk₁, _, hε_sc, _, hscale⟩ := log_scale_equiv
    (c := c_res) (lam := indefSymRlct p q n 0 0) hcres m_s
  let δ₀ : ℝ := min (1 / 4) (min ε_sc (ε_ih / c_res))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min hε_sc (div_pos hε_ih hcres))
  have hδ₀_le4 : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀_sc : δ₀ ≤ ε_sc := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_ih : c_res * δ₀ ≤ ε_ih := by
    have h : δ₀ ≤ ε_ih / c_res := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀' hcres).mp h
  have hface_small : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ENNReal.ofReal (c_face * c₁ * k₁ * δ ^ lam_s * (-Real.log δ) ^ (m_s - 1)) ≤
        restVolume p q n (lowerFaceSet p q n δ) := by
    intro δ hδ hδ_lt
    have hδ4 : δ ≤ 1 / 4 := hδ_lt.le.trans hδ₀_le4
    have hCδ_lt : c_res * δ < ε_ih := (mul_lt_mul_of_pos_left hδ_lt hcres).trans_le hδ₀_ih
    have hsc := (hscale δ hδ (hδ_lt.trans_le hδ₀_sc)).2.1
    have hih := (hvol_ih (c_res * δ) (mul_pos hcres hδ) hCδ_lt).1
    have hlog_nn : 0 ≤ -Real.log δ := by
      have : δ < 1 := hδ4.trans_lt (by norm_num); linarith [Real.log_neg hδ this]
    calc ENNReal.ofReal (c_face * c₁ * k₁ * δ ^ lam_s * (-Real.log δ) ^ (m_s - 1))
        = ENNReal.ofReal (c_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (c₁ * k₁ * (δ ^ indefSymRlct p q n 0 0 * (-Real.log δ) ^ (m_s - 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : δ ^ (((n + 1 : ℕ) : ℝ) / 2) * δ ^ indefSymRlct p q n 0 0 = δ ^ lam_s := by
            rw [← Real.rpow_add hδ, ← indefSymRlct_zero_step]
          calc c_face * c₁ * k₁ * δ ^ lam_s * (-Real.log δ) ^ (m_s - 1)
              = c_face * c₁ * k₁ * (δ ^ (((n + 1 : ℕ) : ℝ) / 2) * δ ^ indefSymRlct p q n 0 0) *
                  (-Real.log δ) ^ (m_s - 1) := by rw [hpow]
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (c_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (c₁ * (c_res * δ) ^ indefSymRlct p q n 0 0 *
              (-Real.log (c_res * δ)) ^ (m_s - 1)) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left hsc hc₁.le; linarith))
      _ ≤ ENNReal.ofReal (c_face * δ ^ (((n + 1 : ℕ) : ℝ) / 2)) * zeroVol p q n 1 (c_res * δ) :=
          mul_le_mul' le_rfl hih
      _ ≤ restVolume p q n (lowerFaceSet p q n δ) := hFace δ hδ hδ4
  let δ₁ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < δ₀ := half_lt_self hδ₀_pos
  have hD_pos : 1 ≤ D := Nat.mul_pos (by omega) (Nat.succ_pos n)
  by_cases hα0 : α = 0
  · obtain ⟨rfl, rfl⟩ := hα_zero.mp hα0
    have hm1 : m_s = 1 := (indefSymMultBox_zero_step_zero n).2
    have hm2 : m_new = 2 := (indefSymMultBox_zero_step_zero n).1
    have hD4lam : (D : ℝ) = 4 * lam_s := by
      simp only [D, lam_s]; rw [hα0] at hα_eq; push_cast at hα_eq ⊢; linarith
    let c_out := (c_face * c₁ * k₁) / 8
    let L_cut := max 2 (8 * (|Real.log (1 / 2 : ℝ)| + |Real.log δ₁|))
    let ε_cut := min (δ₁ / 256) (Real.exp (-L_cut))
    have hε_cut_pos : 0 < ε_cut := lt_min (by positivity) (Real.exp_pos _)
    have hε_cut_half : ε_cut < 1 / 2 :=
      (min_le_left _ _).trans_lt (by have : δ₁ ≤ 1 / 4 := hδ₁_lt.le.trans hδ₀_le4; linarith)
    refine ⟨by omega, c_out, ε_cut, by positivity, hε_cut_pos, hε_cut_half, fun ε hε hlt => ?_⟩
    set r₀ := (ε / δ₁) ^ ((1 : ℝ) / 4)
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hε hδ₁_pos) _
    have hr₀_4 : r₀ ^ 4 = ε / δ₁ := by
      simp only [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hδ₁_pos).le]; norm_num
    have hr₀_le4 : r₀ ≤ 1 / 4 := by
      have h1 : ε / δ₁ ≤ (1 / 4 : ℝ) ^ 4 := by
        have := (lt_of_lt_of_le hlt (min_le_left _ _)).le
        rw [div_le_iff₀ hδ₁_pos]; norm_num at this ⊢; linarith
      calc r₀ = (ε / δ₁) ^ ((1 : ℝ) / 4) := rfl
        _ ≤ ((1 / 4 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 1 / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hr₀_le12 : r₀ ≤ 1 / 2 := hr₀_le4.trans (by norm_num)
    have hpt : ∀ r ∈ Set.Ioc r₀ (1 / 2),
        ENNReal.ofReal (c_face * c₁ * k₁ * ε ^ lam_s) * ENNReal.ofReal r⁻¹ ≤
          ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (lowerFaceSet 0 0 n (ε / r ^ 4)) := by
      intro r hr
      have hr_pos : 0 < r := hr₀_pos.trans hr.1
      have hδ_lt : ε / r ^ 4 < δ₀ := by
        have hr4_ge : r₀ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hr₀_pos.le hr.1.le 4
        have : ε / r ^ 4 ≤ ε / r₀ ^ 4 := div_le_div_of_nonneg_left hε.le (pow_pos hr₀_pos 4) hr4_ge
        rw [hr₀_4, div_div_cancel₀ hε.ne'] at this
        exact this.trans_lt hδ₁_lt
      have hf := hface_small (ε / r ^ 4) (div_pos hε (pow_pos hr_pos 4)) hδ_lt
      rw [hm1] at hf
      simp only [Nat.sub_self, pow_zero, mul_one] at hf
      calc ENNReal.ofReal (c_face * c₁ * k₁ * ε ^ lam_s) * ENNReal.ofReal r⁻¹
          = ENNReal.ofReal (r ^ (D - 1)) *
              ENNReal.ofReal (c_face * c₁ * k₁ * (ε / r ^ 4) ^ lam_s) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
            congr 1
            have hr4 : (ε / r ^ 4) ^ lam_s = ε ^ lam_s / r ^ (4 * lam_s) := by
              rw [Real.div_rpow hε.le (pow_nonneg hr_pos.le 4),
                ← Real.rpow_natCast r 4, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
            rw [hr4, show (4 : ℝ) * lam_s = (D : ℝ) by linarith, Real.rpow_natCast]
            have hD1 : r ^ D = r ^ (D - 1) * r := by
              have : D = (D - 1) + 1 := (Nat.sub_add_cancel hD_pos).symm
              conv_lhs => rw [this, pow_succ]
            rw [hD1]
            have hr_ne : r ≠ 0 := hr_pos.ne'
            have hrD_ne : r ^ (D - 1) ≠ 0 := pow_ne_zero _ hr_ne
            field_simp [hr_ne, hrD_ne]
        _ ≤ ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (lowerFaceSet 0 0 n (ε / r ^ 4)) := by
            gcongr
    have hlog_big : L_cut ≤ -Real.log ε := by
      have h1 : ε ≤ Real.exp (-L_cut) := (lt_of_lt_of_le hlt (min_le_right _ _)).le
      have := Real.log_le_log hε h1; rw [Real.log_exp] at this; linarith
    have hlog_lb : (1 / 8 : ℝ) * (-Real.log ε) ≤ Real.log ((1 / 2 : ℝ) / r₀) := by
      have heq : Real.log ((1 / 2 : ℝ) / r₀) =
          Real.log (1 / 2 : ℝ) + (1 / 4 : ℝ) * (-Real.log ε + Real.log δ₁) := by
        simp only [r₀]
        rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos (div_pos hε hδ₁_pos) _).ne',
          Real.log_rpow (div_pos hε hδ₁_pos), Real.log_div hε.ne' hδ₁_pos.ne']
        ring
      rw [heq]
      have h1 : -|Real.log (1 / 2 : ℝ)| ≤ Real.log (1 / 2 : ℝ) := neg_abs_le _
      have h2 : -|Real.log δ₁| ≤ Real.log δ₁ := neg_abs_le _
      have h3 : 8 * (|Real.log (1 / 2 : ℝ)| + |Real.log δ₁|) ≤ -Real.log ε :=
        (le_max_right _ _).trans hlog_big
      linarith [h1, h2, h3, abs_nonneg (Real.log δ₁)]
    calc ENNReal.ofReal (c_out * ε ^ lam_s * (-Real.log ε) ^ (m_new - 1))
        ≤ ENNReal.ofReal (c_face * c₁ * k₁ * ε ^ lam_s) *
            ENNReal.ofReal (Real.log ((1 / 2 : ℝ) / r₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hm2]
          simp only [Nat.reduceSub, pow_one]
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hlog_lb (show 0 ≤ c_face * c₁ * k₁ * ε ^ lam_s by positivity)
          simp only [c_out]; linarith
      _ = ENNReal.ofReal (c_face * c₁ * k₁ * ε ^ lam_s) *
            ∫⁻ r in Set.Ioc r₀ (1 / 2), ENNReal.ofReal r⁻¹ := by
          rw [lintegral_Ioc_inv_eq hr₀_pos hr₀_le12]
      _ = ∫⁻ r in Set.Ioc r₀ (1 / 2),
            ENNReal.ofReal (c_face * c₁ * k₁ * ε ^ lam_s) * ENNReal.ofReal r⁻¹ :=
          (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_inv)).symm
      _ ≤ ∫⁻ r in Set.Ioc r₀ (1 / 2),
            ENNReal.ofReal (r ^ (D - 1)) * restVolume 0 0 n (lowerFaceSet 0 0 n (ε / r ^ 4)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ zeroVol 1 1 (n + 1) 1 ε := lowerCone_le_zeroVol 0 0 n hr₀_pos hr₀_le12
  · -- Case `α ≥ 1`: restrict lower cone integral to `r ∈ (1/4, 1/2]`!
    have hα1 : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hα0
    have hm_eq : m_new = m_s := indefSymMultBox_zero_step_ne (mt hα_zero.mpr hα0)
    let c_out := c_face * c₁ * k₁ * (1 / 4 : ℝ) ^ α * (1 / 2 : ℝ) ^ (m_s - 1)
    let ε_cut := min (δ₁ / 256) (Real.exp (-max 2 (2 * |Real.log ((1 / 4 : ℝ) ^ 4)|)))
    have hε_cut_pos : 0 < ε_cut := lt_min (by positivity) (Real.exp_pos _)
    have hε_cut_half : ε_cut < 1 / 2 :=
      (min_le_left _ _).trans_lt (by have : δ₁ ≤ 1 / 4 := hδ₁_lt.le.trans hδ₀_le4; linarith)
    refine ⟨hm_eq ▸ hm_s, c_out, ε_cut, by positivity, hε_cut_pos, hε_cut_half, fun ε hε hlt => ?_⟩
    rw [hm_eq]
    have hlog_big : max 2 (2 * |Real.log ((1 / 4 : ℝ) ^ 4)|) ≤ -Real.log ε := by
      have h1 : ε ≤ Real.exp (-max 2 (2 * |Real.log ((1 / 4 : ℝ) ^ 4)|)) :=
        (lt_of_lt_of_le hlt (min_le_right _ _)).le
      have := Real.log_le_log hε h1; rw [Real.log_exp] at this; linarith
    have hpt : ∀ r ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2),
        ENNReal.ofReal (c_face * c₁ * k₁ * (1 / 4 : ℝ) ^ (α - 1) *
            (1 / 2 : ℝ) ^ (m_s - 1) * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) ≤
          ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (lowerFaceSet p q n (ε / r ^ 4)) := by
      intro r hr
      have hr_pos : 0 < r := lt_trans (by norm_num) hr.1
      have hδ_lt : ε / r ^ 4 < δ₀ := by
        have hr4_ge : (1 / 4 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr.1.le 4
        have h1 : ε / r ^ 4 ≤ ε / (1 / 4 : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left hε.le (by positivity) hr4_ge
        have h2 : ε < δ₁ / 256 := lt_of_lt_of_le hlt (min_le_left _ _)
        have h3 : ε / (1 / 4 : ℝ) ^ 4 = 256 * ε := by ring
        linarith [h1, h2, h3, hδ₁_lt]
      have hf := hface_small (ε / r ^ 4) (div_pos hε (pow_pos hr_pos 4)) hδ_lt
      have hlog_lb : (1 / 2 : ℝ) * (-Real.log ε) ≤ -Real.log (ε / r ^ 4) := by
        rw [Real.log_div hε.ne' (pow_ne_zero 4 hr_pos.ne')]
        have hr4_ge : (1 / 4 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr.1.le 4
        have hlr : Real.log ((1 / 4 : ℝ) ^ 4) ≤ Real.log (r ^ 4) :=
          Real.log_le_log (by positivity) hr4_ge
        have h1 : -|Real.log ((1 / 4 : ℝ) ^ 4)| ≤ Real.log ((1 / 4 : ℝ) ^ 4) := neg_abs_le _
        have h2 : 2 * |Real.log ((1 / 4 : ℝ) ^ 4)| ≤ -Real.log ε :=
          (le_max_right _ _).trans hlog_big
        linarith
      have hlog_pos : 0 ≤ -Real.log ε := le_trans (by norm_num) ((le_max_left _ _).trans hlog_big)
      have hr_pow_eq : r ^ (D - 1) / r ^ (4 * lam_s) = r ^ (α - 1) := by
        rw [← Real.rpow_natCast r (D - 1), ← Real.rpow_sub hr_pos, ← Real.rpow_natCast r (α - 1)]
        congr 1; rw [Nat.cast_sub hD_pos, Nat.cast_sub hα1, Nat.cast_one]; linarith
      calc ENNReal.ofReal (c_face * c₁ * k₁ * (1 / 4 : ℝ) ^ (α - 1) *
              (1 / 2 : ℝ) ^ (m_s - 1) * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1))
          ≤ ENNReal.ofReal (c_face * c₁ * k₁ * ε ^ lam_s * r ^ (α - 1) *
              (-Real.log (ε / r ^ 4)) ^ (m_s - 1)) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : (1 / 4 : ℝ) ^ (α - 1) ≤ r ^ (α - 1) :=
              pow_le_pow_left₀ (by norm_num) hr.1.le _
            have h2 : ((1 / 2 : ℝ) * (-Real.log ε)) ^ (m_s - 1) ≤
                (-Real.log (ε / r ^ 4)) ^ (m_s - 1) :=
              pow_le_pow_left₀ (by positivity) hlog_lb _
            rw [mul_pow] at h2
            calc c_face * c₁ * k₁ * (1 / 4 : ℝ) ^ (α - 1) * (1 / 2 : ℝ) ^ (m_s - 1) *
                  ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)
                = (c_face * c₁ * k₁ * ε ^ lam_s) * (1 / 4 : ℝ) ^ (α - 1) *
                    ((1 / 2 : ℝ) ^ (m_s - 1) * (-Real.log ε) ^ (m_s - 1)) := by ring
              _ ≤ (c_face * c₁ * k₁ * ε ^ lam_s) * r ^ (α - 1) *
                    (-Real.log (ε / r ^ 4)) ^ (m_s - 1) := by gcongr
              _ = c_face * c₁ * k₁ * ε ^ lam_s * r ^ (α - 1) *
                    (-Real.log (ε / r ^ 4)) ^ (m_s - 1) := by ring
        _ = ENNReal.ofReal (r ^ (D - 1)) *
              ENNReal.ofReal (c_face * c₁ * k₁ * (ε / r ^ 4) ^ lam_s *
                (-Real.log (ε / r ^ 4)) ^ (m_s - 1)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
            congr 1
            have hr4 : (ε / r ^ 4) ^ lam_s = ε ^ lam_s / r ^ (4 * lam_s) := by
              rw [Real.div_rpow hε.le (pow_nonneg hr_pos.le 4),
                ← Real.rpow_natCast r 4, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
            rw [hr4]
            calc c_face * c₁ * k₁ * ε ^ lam_s * r ^ (α - 1) * (-Real.log (ε / r ^ 4)) ^ (m_s - 1)
                = c_face * c₁ * k₁ * ε ^ lam_s * (r ^ (D - 1) / r ^ (4 * lam_s)) *
                    (-Real.log (ε / r ^ 4)) ^ (m_s - 1) := by rw [hr_pow_eq]
              _ = _ := by ring
        _ ≤ ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (lowerFaceSet p q n (ε / r ^ 4)) := by
            gcongr
    have hlog_pos : 0 ≤ -Real.log ε := le_trans (by norm_num) ((le_max_left _ _).trans hlog_big)
    calc ENNReal.ofReal (c_out * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1))
        = ENNReal.ofReal (c_face * c₁ * k₁ * (1 / 4 : ℝ) ^ (α - 1) *
            (1 / 2 : ℝ) ^ (m_s - 1) * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) *
            volume (Set.Ioc (1 / 4 : ℝ) (1 / 2)) := by
          rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hα_s : α = (α - 1) + 1 := (Nat.sub_add_cancel hα1).symm
          simp only [c_out]
          conv_lhs => rw [hα_s, pow_succ]
          ring
      _ = ∫⁻ _ in Set.Ioc (1 / 4 : ℝ) (1 / 2),
            ENNReal.ofReal (c_face * c₁ * k₁ * (1 / 4 : ℝ) ^ (α - 1) *
              (1 / 2 : ℝ) ^ (m_s - 1) * ε ^ lam_s * (-Real.log ε) ^ (m_s - 1)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ r in Set.Ioc (1 / 4 : ℝ) (1 / 2),
            ENNReal.ofReal (r ^ (D - 1)) * restVolume p q n (lowerFaceSet p q n (ε / r ^ 4)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ zeroVol (p + 1) (q + 1) (n + 1) 1 ε :=
          lowerCone_le_zeroVol p q n (by norm_num) (by norm_num)

/-- Master strong induction on `N` proving exact unit-cube scaling for ALL `p, q, N : ℕ`. -/
theorem zeroTarget_box_one_rlct (N : ℕ) :
    ∀ p q : ℕ, HasVolumeScaling (paramVolume p q N)
      (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin N) (Fin N) ℝ))
      (paramBox p q N 1) (indefSymRlct p q N 0 0) (indefSymMultBox p q N 0 0) := by
  induction N with
  | zero =>
    intro p q
    rw [indefSymRlct_zero_N0, indefSymMultBox_zero_N0]
    refine ⟨le_rfl, 1, 1, 1 / 4, by norm_num, le_rfl, by norm_num, by norm_num, fun ε hε _ => ?_⟩
    change _ ≤ zeroVol p q 0 1 ε ∧ zeroVol p q 0 1 ε ≤ _
    rw [zeroVol_N0 p q 1 hε.le]
    simp
  | succ n ih =>
    intro p q
    cases p with
    | zero =>
      cases q with
      | zero =>
        have hrlct : indefSymRlct 0 0 (n + 1) 0 0 = 0 := by simp [indefSymRlct]
        have hmult : indefSymMultBox 0 0 (n + 1) 0 0 = 1 := by simp [indefSymMultBox]
        rw [hrlct, hmult]
        refine ⟨le_rfl, 1, 1, 1 / 4, by norm_num, le_rfl, by norm_num, by norm_num, fun ε hε _ => ?_⟩
        change _ ≤ zeroVol 0 0 (n + 1) 1 ε ∧ zeroVol 0 0 (n + 1) 1 ε ≤ _
        rw [zeroVol_p0_q0 (n + 1) 1 hε.le]
        simp
      | succ q' =>
        rw [indefSymRlct_zero_swap, indefSymMultBox_zero_swap, indefSymRlct_zero_q0,
          indefSymMultBox_zero_q0]
        have hbase := zeroTarget_psd_base (p := q' + 1) (N := n + 1) (Nat.succ_pos q')
          (Nat.succ_pos n) zero_lt_one
        rcases hbase with ⟨hm, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, hvol⟩
        refine ⟨hm, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, fun ε hε hlt => ?_⟩
        change _ ≤ zeroVol 0 (q' + 1) (n + 1) 1 ε ∧ zeroVol 0 (q' + 1) (n + 1) 1 ε ≤ _
        rw [zeroVol_swap]
        exact hvol ε hε hlt
    | succ p' =>
      cases q with
      | zero =>
        rw [indefSymRlct_zero_q0, indefSymMultBox_zero_q0]
        exact zeroTarget_psd_base (Nat.succ_pos p') (Nat.succ_pos n) zero_lt_one
      | succ q' =>
        have hlow := cone_radial_lower (ih p' q')
        have hup1 := pyramid_radial_upper (ih p' q')
        have hup2 := pyramid_radial_upper (ih q' p')
        rw [indefSymRlct_zero_swap (q' + 1) (p' + 1) (n + 1),
          indefSymMultBox_zero_swap (q' + 1) (p' + 1) (n + 1)] at hup2
        refine hasVolumeScaling_iff.mpr ⟨hlow, ?_⟩
        rcases hup1 with ⟨hm, c1, ε1, hc1, hε1, hε1', hb1⟩
        rcases hup2 with ⟨_, c2, ε2, hc2, hε2, hε2', hb2⟩
        let K1 : ℝ := (2 * ((p' + 1) * (n + 1)) : ℕ)
        let K2 : ℝ := (2 * ((q' + 1) * (n + 1)) : ℕ)
        refine ⟨hm, K1 * c1 + K2 * c2, min ε1 ε2, by positivity, lt_min hε1 hε2,
          (min_le_left _ _).trans_lt hε1', fun ε hε hlt => ?_⟩
        have hlog_nn : 0 ≤ -Real.log ε := by
          have : ε < 1 := hlt.trans ((min_le_left _ _).trans_lt (hε1'.trans (by norm_num)))
          linarith [Real.log_neg hε this]
        have hfac_nn : 0 ≤ ε ^ indefSymRlct (p' + 1) (q' + 1) (n + 1) 0 0 *
            (-Real.log ε) ^ (indefSymMultBox (p' + 1) (q' + 1) (n + 1) 0 0 - 1) :=
          mul_nonneg (Real.rpow_nonneg hε.le _) (pow_nonneg hlog_nn _)
        change zeroVol (p' + 1) (q' + 1) (n + 1) 1 ε ≤ _
        calc zeroVol (p' + 1) (q' + 1) (n + 1) 1 ε
            ≤ ENNReal.ofReal K1 * paramVolume (p' + 1) (q' + 1) (n + 1)
                {w ∈ leadPyramid p' q' n |
                  indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} +
              ENNReal.ofReal K2 * paramVolume (q' + 1) (p' + 1) (n + 1)
                {w ∈ leadPyramid q' p' n |
                  indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} :=
              zeroVol_le_pyramids p' q' n ε
          _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal (c1 *
                ε ^ indefSymRlct (p' + 1) (q' + 1) (n + 1) 0 0 *
                (-Real.log ε) ^ (indefSymMultBox (p' + 1) (q' + 1) (n + 1) 0 0 - 1)) +
              ENNReal.ofReal K2 * ENNReal.ofReal (c2 *
                ε ^ indefSymRlct (p' + 1) (q' + 1) (n + 1) 0 0 *
                (-Real.log ε) ^ (indefSymMultBox (p' + 1) (q' + 1) (n + 1) 0 0 - 1)) := by
              exact add_le_add
                (mul_le_mul' le_rfl (hb1 ε hε (lt_of_lt_of_le hlt (min_le_left _ _))))
                (mul_le_mul' le_rfl (hb2 ε hε (lt_of_lt_of_le hlt (min_le_right _ _))))
          _ = ENNReal.ofReal ((K1 * c1 + K2 * c2) *
                ε ^ indefSymRlct (p' + 1) (q' + 1) (n + 1) 0 0 *
                (-Real.log ε) ^ (indefSymMultBox (p' + 1) (q' + 1) (n + 1) 0 0 - 1)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring

/-- Zero-Target Global RLCT and Multiplicity (Compared Theorem 2): exact volume scaling on
`[-R, R]^{(p+q) × N}` for every `p + q ≥ 1`, `N ≥ 1`, and `R > 0`. -/
theorem zeroTarget_global_rlct {p q N : ℕ} (_hpq : 1 ≤ p + q) (_hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    HasVolumeScaling (paramVolume p q N)
      (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin N) (Fin N) ℝ))
      (paramBox p q N R) (indefSymRlct p q N 0 0) (indefSymMultBox p q N 0 0) := by
  have h1 := zeroTarget_box_one_rlct N p q
  rcases h1 with ⟨hm, c₁, c₂, ε₀, hc₁, hc12, hε₀, hε1, hvol⟩
  have hR4 : 0 < R ^ 4 := pow_pos hR 4
  have hRD : 0 < R ^ ((p + q) * N) := pow_pos hR _
  obtain ⟨k₁, k₂, ε_sc, hk₁, hk12, hε_sc, _, hscale⟩ := log_scale_equiv
    (c := (R ^ 4)⁻¹) (lam := indefSymRlct p q N 0 0) (inv_pos.mpr hR4) (indefSymMultBox p q N 0 0)
  let ε₁ := min (min ε₀ ε_sc) (R ^ 4 * ε₀)
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min hε₀ hε_sc) (mul_pos hR4 hε₀)
  have hε₁_half : ε₁ < 1 / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε1
  refine ⟨hm, R ^ ((p + q) * N) * c₁ * k₁, R ^ ((p + q) * N) * c₂ * k₂, ε₁,
    by positivity,
    mul_le_mul (mul_le_mul_of_nonneg_left hc12 hRD.le) hk12 hk₁.le
      (mul_nonneg hRD.le (hc₁.trans_le hc12).le),
    hε₁_pos, hε₁_half, fun ε hε hlt => ?_⟩
  change _ ≤ zeroVol p q N R ε ∧ zeroVol p q N R ε ≤ _
  rw [zeroVol_scale p q N hR]
  have hlt_sc : ε < ε_sc := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _))
  have hdiv_lt : ε / R ^ 4 < ε₀ := by
    rw [div_lt_iff₀ hR4]
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    linarith
  have hbase := hvol (ε / R ^ 4) (div_pos hε hR4) hdiv_lt
  have hsc := hscale ε hε hlt_sc
  rw [inv_mul_eq_div] at hsc
  have hlog_nn : 0 ≤ -Real.log (ε / R ^ 4) := by
    have : ε / R ^ 4 < 1 := hdiv_lt.trans (hε1.trans (by norm_num))
    linarith [Real.log_neg (div_pos hε hR4) this]
  constructor
  · calc ENNReal.ofReal (R ^ ((p + q) * N) * c₁ * k₁ * ε ^ indefSymRlct p q N 0 0 *
            (-Real.log ε) ^ (indefSymMultBox p q N 0 0 - 1))
        ≤ ENNReal.ofReal (R ^ ((p + q) * N)) *
            ENNReal.ofReal (c₁ * (ε / R ^ 4) ^ indefSymRlct p q N 0 0 *
              (-Real.log (ε / R ^ 4)) ^ (indefSymMultBox p q N 0 0 - 1)) := by
          rw [← ENNReal.ofReal_mul hRD.le]
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hsc.2.1 (mul_nonneg hRD.le hc₁.le)
          linarith
      _ ≤ ENNReal.ofReal (R ^ ((p + q) * N)) * zeroVol p q N 1 (ε / R ^ 4) := by
          gcongr; exact hbase.1
  · calc ENNReal.ofReal (R ^ ((p + q) * N)) * zeroVol p q N 1 (ε / R ^ 4)
        ≤ ENNReal.ofReal (R ^ ((p + q) * N)) *
            ENNReal.ofReal (c₂ * (ε / R ^ 4) ^ indefSymRlct p q N 0 0 *
              (-Real.log (ε / R ^ 4)) ^ (indefSymMultBox p q N 0 0 - 1)) := by
          gcongr; exact hbase.2
      _ ≤ ENNReal.ofReal (R ^ ((p + q) * N) * c₂ * k₂ * ε ^ indefSymRlct p q N 0 0 *
            (-Real.log ε) ^ (indefSymMultBox p q N 0 0 - 1)) := by
          rw [← ENNReal.ofReal_mul hRD.le]
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hsc.2.2 (mul_nonneg hRD.le (hc₁.trans_le hc12).le)
          linarith

/-- Centered Frobenius ball scaling at the origin for ALL `p, q, N : ℕ` and `ρ > 0`. -/
theorem zeroTarget_origin_ball_rlct (p q N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasVolumeScaling (paramVolume p q N)
      (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin N) (Fin N) ℝ))
      (paramFrobBall (0 : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ρ)
      (indefSymRlct p q N 0 0) (indefSymMultBox p q N 0 0) := by
  let D := (p + q) * N
  by_cases hD0 : D = 0
  · -- Zero-dimensional singleton case (`N = 0` or `p = q = 0`): ball = box = univ!
    have hball : paramFrobBall (0 : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ρ =
        paramBox p q N 1 := by
      ext w
      rcases Nat.mul_eq_zero.mp hD0 with hpq0 | hN0
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0
        simp [paramFrobBall, paramDist, paramBox, frobeniusSq, hρ.le]
      · subst hN0
        simp [paramFrobBall, paramDist, paramBox, frobeniusSq, hρ.le]
    rw [hball]
    exact zeroTarget_box_one_rlct N p q
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
    have hpq : 1 ≤ p + q := by
      by_contra h; push Not at h; have : p + q = 0 := by omega
      exact hD0 (by simp [D, this])
    have hN : 1 ≤ N := by
      by_contra h; push Not at h; have : N = 0 := by omega
      exact hD0 (by simp [D, this])
    let r_in : ℝ := ρ / Real.sqrt (D : ℝ)
    have hrin_pos : 0 < r_in := div_pos hρ (Real.sqrt_pos.mpr (by exact_mod_cast hD_pos))
    have hsub1 : paramBox p q N r_in ⊆
        paramFrobBall (0 : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ρ := by
      rintro ⟨U, V⟩ ⟨hU, hV⟩
      simp only [paramFrobBall, Set.mem_ofPred_eq, paramDist, Prod.fst_zero, Prod.snd_zero,
        sub_zero]
      rw [Real.sqrt_le_left hρ.le]
      have hU_sq : frobeniusSq U ≤ (p * N : ℕ) * r_in ^ 2 := by
        unfold frobeniusSq
        calc ∑ i : Fin p, ∑ j : Fin N, (U i j) ^ 2
            ≤ ∑ _i : Fin p, ∑ _j : Fin N, r_in ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                nlinarith [sq_abs (U i j), hU i j, abs_nonneg (U i j)]
          _ = (p * N : ℕ) * r_in ^ 2 := by simp [Nat.cast_mul]; ring
      have hV_sq : frobeniusSq V ≤ (q * N : ℕ) * r_in ^ 2 := by
        unfold frobeniusSq
        calc ∑ i : Fin q, ∑ j : Fin N, (V i j) ^ 2
            ≤ ∑ _i : Fin q, ∑ _j : Fin N, r_in ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                nlinarith [sq_abs (V i j), hV i j, abs_nonneg (V i j)]
          _ = (q * N : ℕ) * r_in ^ 2 := by simp [Nat.cast_mul]; ring
      have hrin_sq : (D : ℝ) * r_in ^ 2 = ρ ^ 2 := by
        simp only [r_in, div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
        have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        field_simp [hD_ne]
      have hDcast : ((p * N : ℕ) : ℝ) + ((q * N : ℕ) : ℝ) = (D : ℝ) := by
        simp only [D]; push_cast; ring
      have hsum_eq : ((p * N : ℕ) : ℝ) * r_in ^ 2 + ((q * N : ℕ) : ℝ) * r_in ^ 2 = ρ ^ 2 := by
        rw [← add_mul, hDcast, hrin_sq]
      linarith
    have hsub2 : paramFrobBall (0 : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ρ ⊆
        paramBox p q N ρ := by
      rintro ⟨U, V⟩ hball
      simp only [paramFrobBall, Set.mem_ofPred_eq, paramDist, Prod.fst_zero, Prod.snd_zero,
        sub_zero] at hball
      have hsq : frobeniusSq U + frobeniusSq V ≤ ρ ^ 2 := (Real.sqrt_le_left hρ.le).mp hball
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · have hij : (U i j) ^ 2 ≤ ρ ^ 2 := by
          linarith [sq_entry_le_frobeniusSq U i j, frobeniusSq_nonneg V]
        nlinarith [sq_abs (U i j), abs_nonneg (U i j)]
      · have hij : (V i j) ^ 2 ≤ ρ ^ 2 := by
          linarith [sq_entry_le_frobeniusSq V i j, frobeniusSq_nonneg U]
        nlinarith [sq_abs (V i j), abs_nonneg (V i j)]
    have hlow := (hasVolumeScaling_iff.mp (zeroTarget_global_rlct hpq hN hrin_pos)).1.mono_set hsub1
    have hup := (hasVolumeScaling_iff.mp (zeroTarget_global_rlct hpq hN hρ)).2.mono_set hsub2
    exact hasVolumeScaling_iff.mpr ⟨hlow, hup⟩

end IndefiniteSymmetricRlct
