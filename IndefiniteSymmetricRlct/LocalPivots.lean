/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.ZeroTarget

/-!
# Local Nonzero and Isotropic Pivot Ball Recursions (`IndefiniteSymmetricRlct.LocalPivots`)

Proves the two elementary two-sided Frobenius-ball recursions:
1. `local_positive_pivot_scaling`: for `M = diag(1, M₂)` at canonical zero
   `W_* = ((e₀; (0; T_*)), (0; S_*))`, small-ball scaling `(λ_res, m_res)` at `(T_*, S_*)`
   implies small-ball scaling `((n + 1)/2 + λ_res, m_res)` at `W_*` (using the Schur square root
   `schurBMat`, smooth on the positive-denominator pivot domain `a > 0, γ > 0` without dividing by
   `‖v‖²`, and near-identity `householderMat`).
2. `local_negative_pivot_scaling`: immediate swap/negation corollary for `M = diag(-1, M₂)`.
3. `local_isotropic_pivot_scaling`: for `M = 0` at canonical rank-`≥ 1` zero
   `W_* = ((e₀; (0; T_*)), (e₀; (0; S_*)))`, small-ball scaling `(λ_res, m_res)` at `(T_*, S_*)`
   implies small-ball scaling `((n + 1)/2 + λ_res, m_res)` at `W_*` (with NO radial blow-up).
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory Set
open scoped Matrix ENNReal

/-! ### 1. Shared Frobenius ball & column-split helpers -/

/-- Block diagonal extension `diag(s, M₂)` of an `n × n` matrix `M₂` by a leading diagonal entry `s`. -/
def diagExtend {n : ℕ} (s : ℝ) (M₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases s (fun _ => 0) j)
      (fun i' => Fin.cases (0 : ℝ) (fun j' => M₂ i' j') j) i

lemma diagExtend_transpose {n : ℕ} (s : ℝ) {M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₂ : M₂ᵀ = M₂) :
    (diagExtend s M₂)ᵀ = diagExtend s M₂ := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [diagExtend]
  · simp [diagExtend]
  · simp [diagExtend]
  · have := congr_fun (congr_fun hM₂ j') i'
    simpa [diagExtend, Matrix.transpose_apply] using this.symm

lemma diagExtend_neg {n : ℕ} (s : ℝ) (M₂ : Matrix (Fin n) (Fin n) ℝ) :
    -diagExtend s M₂ = diagExtend (-s) (-M₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [diagExtend]

lemma frobeniusSq_splitFirstCol {m n : ℕ} (c : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq ((splitFirstColEquiv m n).symm (c, B)) = vecNormSq c + frobeniusSq B := by
  simp only [frobeniusSq, vecNormSq, splitFirstColEquiv_symm_apply, Matrix.of_apply,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]

lemma frobeniusSq_splitFirstRow {m n : ℕ} (r : Fin n → ℝ) (T : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq ((splitFirstRowEquiv m n).symm (r, T)) = vecNormSq r + frobeniusSq T := by
  simp only [frobeniusSq, vecNormSq, splitFirstRowEquiv_symm_apply, Matrix.of_apply,
    Fin.sum_univ_succ]
  rfl

lemma splitFirstCol_sub {m n : ℕ} (c₁ c₂ : Fin m → ℝ) (B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    (splitFirstColEquiv m n).symm (c₁, B₁) - (splitFirstColEquiv m n).symm (c₂, B₂) =
      (splitFirstColEquiv m n).symm (c₁ - c₂, B₁ - B₂) := by
  ext i j
  refine Fin.cases ?_ (fun j' => ?_) j <;> simp [splitFirstColEquiv_symm_apply]

lemma splitFirstRow_sub {m n : ℕ} (r₁ r₂ : Fin n → ℝ) (T₁ T₂ : Matrix (Fin m) (Fin n) ℝ) :
    (splitFirstRowEquiv m n).symm (r₁, T₁) - (splitFirstRowEquiv m n).symm (r₂, T₂) =
      (splitFirstRowEquiv m n).symm (r₁ - r₂, T₁ - T₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> rfl

lemma continuous_paramDist {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    Continuous (fun w => paramDist w W₀) := by
  have hU : ∀ (i : Fin p) (j : Fin N),
      Continuous (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.1 i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hV : ∀ (i : Fin q) (j : Fin N),
      Continuous (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.2 i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  unfold paramDist frobeniusSq
  refine Continuous.sqrt (Continuous.add ?_ ?_)
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hU i j).sub continuous_const).pow 2
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hV i j).sub continuous_const).pow 2

lemma measurable_paramDist {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    Measurable (fun w => paramDist w W₀) := by
  have hU : ∀ (i : Fin p) (j : Fin N),
      Measurable (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.1 i j) :=
    fun i j => (Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst
  have hV : ∀ (i : Fin q) (j : Fin N),
      Measurable (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ => w.2 i j) :=
    fun i j => (Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd
  unfold paramDist frobeniusSq
  refine Real.continuous_sqrt.measurable.comp (Measurable.add ?_ ?_)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hU i j).sub measurable_const).pow_const 2
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hV i j).sub measurable_const).pow_const 2

lemma measurableSet_paramFrobBall {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (ρ : ℝ) :
    MeasurableSet (paramFrobBall W₀ ρ) :=
  measurableSet_le (measurable_paramDist W₀) measurable_const

lemma isClosed_paramFrobBall {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (ρ : ℝ) :
    IsClosed (paramFrobBall W₀ ρ) :=
  isClosed_le (continuous_paramDist W₀) continuous_const

lemma isCompact_paramFrobBall {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (ρ : ℝ) :
    IsCompact (paramFrobBall W₀ ρ) := by
  let R₀ : ℝ := max 0 ρ + Real.sqrt (frobeniusSq W₀.1 + frobeniusSq W₀.2)
  have hsub : paramFrobBall W₀ ρ ⊆ paramBox p q N R₀ := by
    intro w hw
    have hsq : frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2) ≤ (max 0 ρ) ^ 2 := by
      have h1 : paramDist w W₀ ≤ max 0 ρ := hw.trans (le_max_right 0 ρ)
      exact (Real.sqrt_le_left (le_max_left 0 ρ)).mp h1
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have h1 : |w.1 i j - W₀.1 i j| ≤ max 0 ρ := by
        have hsq_ij := sq_entry_le_frobeniusSq (w.1 - W₀.1) i j
        rw [Matrix.sub_apply] at hsq_ij
        have h2 : (w.1 i j - W₀.1 i j) ^ 2 ≤ (max 0 ρ) ^ 2 := by
          linarith [frobeniusSq_nonneg (w.2 - W₀.2)]
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (le_max_left 0 ρ))
      have h2 : |W₀.1 i j| ≤ Real.sqrt (frobeniusSq W₀.1 + frobeniusSq W₀.2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_entry_le_frobeniusSq W₀.1 i j, frobeniusSq_nonneg W₀.2])
      have h3 : |w.1 i j| ≤ |w.1 i j - W₀.1 i j| + |W₀.1 i j| := by
        have := abs_add_le (w.1 i j - W₀.1 i j) (W₀.1 i j); simpa using this
      linarith
    · have h1 : |w.2 i j - W₀.2 i j| ≤ max 0 ρ := by
        have hsq_ij := sq_entry_le_frobeniusSq (w.2 - W₀.2) i j
        rw [Matrix.sub_apply] at hsq_ij
        have h2 : (w.2 i j - W₀.2 i j) ^ 2 ≤ (max 0 ρ) ^ 2 := by
          linarith [frobeniusSq_nonneg (w.1 - W₀.1)]
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (le_max_left 0 ρ))
      have h2 : |W₀.2 i j| ≤ Real.sqrt (frobeniusSq W₀.1 + frobeniusSq W₀.2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_entry_le_frobeniusSq W₀.2 i j, frobeniusSq_nonneg W₀.1])
      have h3 : |w.2 i j| ≤ |w.2 i j - W₀.2 i j| + |W₀.2 i j| := by
        have := abs_add_le (w.2 i j - W₀.2 i j) (W₀.2 i j); simpa using this
      linarith
  exact (isCompact_paramBox p q N R₀).of_isClosed_subset (isClosed_paramFrobBall W₀ ρ) hsub

/-- Column-split equivalence grouping `((u, v), (U₂, V₂))` from `(U, V)` of sizes
`(p, n + 1)` and `(q, n + 1)`. -/
def splitBothFirstColsEquiv (p q n : ℕ) :
    (Matrix (Fin p) (Fin (n + 1)) ℝ × Matrix (Fin q) (Fin (n + 1)) ℝ) ≃ᵐ
      (((Fin p → ℝ) × (Fin q → ℝ)) ×
       (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)) :=
  ((splitFirstColEquiv p n).prodCongr (splitFirstColEquiv q n)).trans <|
    MeasurableEquiv.prodAssoc.trans <|
      ((MeasurableEquiv.refl (Fin p → ℝ)).prodCongr
        (prodSwapMidME (Matrix (Fin p) (Fin n) ℝ) (Fin q → ℝ)
          (Matrix (Fin q) (Fin n) ℝ))).trans <|
        MeasurableEquiv.prodAssoc.symm

lemma splitBothFirstColsEquiv_symm_apply {p q n : ℕ}
    (u : Fin p → ℝ) (v : Fin q → ℝ)
    (U₂ : Matrix (Fin p) (Fin n) ℝ) (V₂ : Matrix (Fin q) (Fin n) ℝ) :
    (splitBothFirstColsEquiv p q n).symm ((u, v), (U₂, V₂)) =
      ((splitFirstColEquiv p n).symm (u, U₂), (splitFirstColEquiv q n).symm (v, V₂)) := by
  rfl

lemma measurePreserving_splitBothFirstCols (p q n : ℕ) :
    MeasurePreserving (splitBothFirstColsEquiv p q n)
      (paramVolume p q (n + 1))
      ((volume.prod volume).prod (paramVolume p q n)) := by
  have h1 := (measurePreserving_splitFirstCol p n).prod (measurePreserving_splitFirstCol q n)
  have hmid := measurePreserving_prodSwapMid
    (matrixVolume p n) (volume : Measure (Fin q → ℝ)) (matrixVolume q n)
  exact (MeasureTheory.measurePreserving_prodAssoc
      (volume : Measure (Fin p → ℝ)) (volume : Measure (Fin q → ℝ)) (paramVolume p q n)).symm.comp <|
    ((MeasurePreserving.id (volume : Measure (Fin p → ℝ))).prod hmid).comp <|
      (MeasureTheory.measurePreserving_prodAssoc
        (volume : Measure (Fin p → ℝ)) (matrixVolume p n)
        ((volume : Measure (Fin q → ℝ)).prod (matrixVolume q n))).comp h1

/-- Helper: combining a local ball recursion (`c t^{n+1} V_res(h, c_t ε) ≤ V(ρ, ε) ≤ C t^{n+1} V_res(ρ', C_t ε)`)
with small-ball `HasVolumeScaling` on the residual yields small-ball `HasVolumeScaling` at `W_*`. -/
lemma hasVolumeScaling_of_pivot_recursion {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μE : Measure E} {μF : Measure F} {KE : E → ℝ} {KF : F → ℝ}
    {WE : Set E} {W_lo W_hi : Set F} {n : ℕ} {lam_res : ℝ} {m_res : ℕ}
    {c_l c_t C_u C_t ε_l ε_u : ℝ} (hcl : 0 < c_l) (hct : 0 < c_t) (hCu : 0 < C_u) (hCt : 0 < C_t)
    (hεl : 0 < ε_l) (hεu : 0 < ε_u)
    (hLow : ∀ ε : ℝ, 0 < ε → ε < ε_l →
      ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) * μF {w ∈ W_lo | KF w ≤ c_t * ε} ≤
        μE {w ∈ WE | KE w ≤ ε})
    (hUp : ∀ ε : ℝ, 0 < ε → ε < ε_u →
      μE {w ∈ WE | KE w ≤ ε} ≤
        ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) * μF {w ∈ W_hi | KF w ≤ C_t * ε})
    (hRes_lo : HasVolumeScaling μF KF W_lo lam_res m_res)
    (hRes_hi : HasVolumeScaling μF KF W_hi lam_res m_res) :
    HasVolumeScaling μE KE WE ((((n + 1 : ℕ) : ℝ) / 2) + lam_res) m_res := by
  rcases hRes_lo with ⟨hm, a₁, _, ε₁, ha₁, _, hε₁, hε₁', hvol₁⟩
  rcases hRes_hi with ⟨_, b₁, b₂, ε₂, hb₁, hb12, hε₂, hε₂', hvol₂⟩
  have hb₂ : 0 < b₂ := hb₁.trans_le hb12
  obtain ⟨k₁, _, ε_sc1, hk₁, _, hε_sc1, _, hsc1⟩ := log_scale_equiv (c := c_t) (lam := lam_res) hct m_res
  obtain ⟨j₁, j₂, ε_sc2, hj₁, hj12, hε_sc2, _, hsc2⟩ := log_scale_equiv (c := C_t) (lam := lam_res) hCt m_res
  have hj₂ : 0 < j₂ := hj₁.trans_le hj12
  refine hasVolumeScaling_iff.mpr ⟨?_, ?_⟩
  · let ε₀ := min (min ε_l (min ε_sc1 (ε₁ / c_t))) (1 / 4)
    have hε₀ : 0 < ε₀ := lt_min (lt_min hεl (lt_min hε_sc1 (div_pos hε₁ hct))) (by norm_num)
    have hε₀' : ε₀ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨hm, c_l * a₁ * k₁, ε₀, by positivity, hε₀, hε₀', fun ε hε hlt => ?_⟩
    have hlt_l : ε < ε_l := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_sc : ε < ε_sc1 :=
      lt_of_lt_of_le hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlt_1 : c_t * ε < ε₁ := by
      have h : ε < ε₁ / c_t :=
        lt_of_lt_of_le hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact (lt_div_iff₀' hct).mp h
    have h1 := (hvol₁ (c_t * ε) (mul_pos hct hε) hlt_1).1
    have h2 := (hsc1 ε hε hlt_sc).2.1
    calc ENNReal.ofReal (c_l * a₁ * k₁ * ε ^ ((((n + 1 : ℕ) : ℝ) / 2) + lam_res) *
            (-Real.log ε) ^ (m_res - 1))
        = ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (a₁ * k₁ * (ε ^ lam_res * (-Real.log ε) ^ (m_res - 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [Real.rpow_add hε]; ring
      _ ≤ ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (a₁ * (c_t * ε) ^ lam_res * (-Real.log (c_t * ε)) ^ (m_res - 1)) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left h2 ha₁.le; linarith))
      _ ≤ ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) * μF {w ∈ W_lo | KF w ≤ c_t * ε} := by
          gcongr
      _ ≤ μE {w ∈ WE | KE w ≤ ε} := hLow ε hε hlt_l
  · let ε₀ := min (min ε_u (min ε_sc2 (ε₂ / C_t))) (1 / 4)
    have hε₀ : 0 < ε₀ := lt_min (lt_min hεu (lt_min hε_sc2 (div_pos hε₂ hCt))) (by norm_num)
    have hε₀' : ε₀ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨hm, C_u * b₂ * j₂, ε₀, by positivity, hε₀, hε₀', fun ε hε hlt => ?_⟩
    have hlt_u : ε < ε_u := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_sc : ε < ε_sc2 :=
      lt_of_lt_of_le hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlt_2 : C_t * ε < ε₂ := by
      have h : ε < ε₂ / C_t :=
        lt_of_lt_of_le hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact (lt_div_iff₀' hCt).mp h
    have h1 := (hvol₂ (C_t * ε) (mul_pos hCt hε) hlt_2).2
    have h2 := (hsc2 ε hε hlt_sc).2.2
    calc μE {w ∈ WE | KE w ≤ ε}
        ≤ ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) * μF {w ∈ W_hi | KF w ≤ C_t * ε} :=
          hUp ε hε hlt_u
      _ ≤ ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (b₂ * (C_t * ε) ^ lam_res * (-Real.log (C_t * ε)) ^ (m_res - 1)) := by
          gcongr
      _ ≤ ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ENNReal.ofReal (b₂ * j₂ * (ε ^ lam_res * (-Real.log ε) ^ (m_res - 1))) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left h2 hb₂.le; linarith))
      _ = ENNReal.ofReal (C_u * b₂ * j₂ * ε ^ ((((n + 1 : ℕ) : ℝ) / 2) + lam_res) *
            (-Real.log ε) ^ (m_res - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [Real.rpow_add hε]; ring

/-! ### 2. Local Positive Pivot Ball Recursion -/

private lemma local_positive_pivot_upper {p q n : ℕ}
    {M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₂ : M₂ᵀ = M₂)
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv q n).symm (0, SStar)
    let R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
    let ρ' := (2 + 3 * R) * ρ
    ∃ C_u C_t ε_u : ℝ, 0 < C_u ∧ 0 < C_t ∧ 0 < ε_u ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_u →
        paramVolume (p + 1) q (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε} ≤
        ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε} := by
  intro UStar VStar R ρ'
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (frobeniusSq TStar + frobeniusSq SStar)]
  have hT_le_R : Real.sqrt (frobeniusSq TStar) ≤ R := by
    have : Real.sqrt (frobeniusSq TStar) ≤ Real.sqrt (frobeniusSq TStar + frobeniusSq SStar) :=
      Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg SStar])
    linarith
  have hS_le_R : Real.sqrt (frobeniusSq SStar) ≤ R := by
    have : Real.sqrt (frobeniusSq SStar) ≤ Real.sqrt (frobeniusSq TStar + frobeniusSq SStar) :=
      Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg TStar])
    linarith
  have hρ'_pos : 0 < ρ' := mul_pos (by linarith) hρ_pos
  set UStar2 := (splitFirstRowEquiv p n).symm (0, TStar)
  have hUStar2_norm : Real.sqrt (frobeniusSq UStar2) ≤ R := by
    simpa [UStar2, frobeniusSq_splitFirstRow] using hT_le_R
  have hmp_split := measurePreserving_splitBothFirstCols (p + 1) q n
  let eSplit := splitBothFirstColsEquiv (p + 1) q n
  have hS_meas : ∀ ε : ℝ, MeasurableSet
      {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε} := fun ε =>
    (measurableSet_paramFrobBall (UStar, VStar) ρ).inter
      (measurableSet_le (measurable_indefSymLoss (diagExtend 1 M₂)) measurable_const)
  · -- PART 1: Local Upper Bound
    let C_E : ℝ := (4 / 3 : ℝ) * (2 * (R + 1) ^ 2 + 1)
    have hCE_pos : 0 < C_E := by positivity
    let C_t : ℝ := (1 + C_E) ^ 2
    have hCt_pos : 0 < C_t := by positivity
    obtain ⟨cSh1, cSh2, hcSh1, hcSh12, hSh⟩ := volume_vecNormSq_shell_bounds (q := p + 1)
      (Nat.succ_pos p) (A := 3 / 4) (B := 2) (by norm_num) (by norm_num)
    have hcSh2 : 0 < cSh2 := hcSh1.trans_le hcSh12
    let C_u : ℝ := (ρ ^ q * unitBallVolReal q) * (2 * cSh2) * ((2 : ℝ) ^ n * unitBallVolReal n * (2 : ℝ) ^ n)
    have hCu_pos : 0 < C_u := mul_pos (mul_pos (mul_pos (pow_pos hρ_pos q) (unitBallVolReal_pos q))
      (mul_pos two_pos hcSh2))
      (mul_pos (mul_pos (pow_pos two_pos n) (unitBallVolReal_pos n)) (pow_pos two_pos n))
    refine ⟨C_u, C_t, 1 / 16, hCu_pos, hCt_pos, by norm_num, fun ε hε hε16 => ?_⟩
    set t := Real.sqrt ε
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hε
    have ht_le4 : t ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num; exact hε16.le
    have ht_sq : t ^ 2 = ε := Real.sq_sqrt hε.le
    have ht_pow : t * t ^ n = ε ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      simp only [t]
      rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    set Sball := {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε}
    rw [← hmp_split.symm.measure_preimage_equiv Sball,
      Measure.prod_apply (eSplit.symm.measurable (hS_meas ε))]
    let admUV : Set ((Fin (p + 1) → ℝ) × (Fin q → ℝ)) :=
      {uv | vecNormSq (uv.1 - e0 p) ≤ ρ ^ 2 ∧ vecNormSq uv.2 ≤ ρ ^ 2 ∧
            1 + vecNormSq uv.2 - t ≤ vecNormSq uv.1 ∧
            vecNormSq uv.1 ≤ 1 + vecNormSq uv.2 + t}
    have hadm_meas : MeasurableSet admUV := by
      have h1 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) => vecNormSq (uv.1 - e0 p) := by
        unfold vecNormSq
        exact continuous_finsetSum _ fun i _ =>
          (((continuous_apply i).comp continuous_fst).sub continuous_const).pow 2
      have h2 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) => vecNormSq uv.2 := by
        unfold vecNormSq
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
      have h3 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) => vecNormSq uv.1 := by
        unfold vecNormSq
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2
      exact ((isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        ((isClosed_le ((continuous_const.add h2).sub continuous_const) h3).inter
          (isClosed_le h3 ((continuous_const.add h2).add continuous_const))))).measurableSet
    -- Pointwise fiber upper bound for every `(u, v)`
    have hfib : ∀ uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ),
        paramVolume (p + 1) q n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball)) ≤
          Set.indicator admUV
            (fun _ => ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n * (2 : ℝ) ^ n) *
              paramVolume p q n
                {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε}) uv := by
      intro ⟨u, v⟩
      by_cases hadm : (u, v) ∈ admUV
      · simp only [Set.indicator_of_mem hadm]
        rcases hadm with ⟨hu_ball, hv_ball, hη_lo, hη_hi⟩
        set a := Real.sqrt (vecNormSq u)
        set b := Real.sqrt (vecNormSq v)
        have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
        have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
        have hu_dist : Real.sqrt (vecNormSq (u - e0 p)) ≤ ρ :=
          Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hu_ball⟩
        have hv_dist : b ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hv_ball⟩
        have hu0 : 3 / 4 ≤ u 0 := by
          have h1 : |u 0 - 1| ≤ ρ := by
            have := abs_apply_le_sqrt_vecNormSq (u - e0 p) 0
            simpa [e0_apply] using this.trans hu_dist
          rw [abs_le] at h1; linarith
        have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu0; norm_num at hu0
        have ha_ge : 3 / 4 ≤ a := by
          have h1 := abs_apply_le_sqrt_vecNormSq u 0
          rw [abs_of_pos (by linarith)] at h1; linarith
        have ha_le : a ≤ 5 / 4 := by
          have := abs_sqrt_vecNormSq_sub_le u (e0 p)
          rw [vecNormSq_e0, Real.sqrt_one, abs_le] at this
          linarith
        have ha2_ge : 3 / 4 ≤ a ^ 2 := by linarith [vecNormSq_nonneg v]
        set η := a ^ 2 - b ^ 2 - 1
        have hη_abs : |η| ≤ t := by rw [abs_le]; constructor <;> linarith
        have h1η_ge : 3 / 4 ≤ 1 + η := by linarith [ht_le4, (abs_le.mp hη_abs).1]
        set γ := Real.sqrt (1 + η) / a
        have hγ_pos : 0 < γ := div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
        have hγ_ge_half : 1 / 2 ≤ γ := by
          have hsq : Real.sqrt (3 / 4) ≤ Real.sqrt (1 + η) := Real.sqrt_le_sqrt h1η_ge
          have h34 : (5 / 8 : ℝ) ≤ Real.sqrt (3 / 4) := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          rw [le_div_iff₀ (by linarith)]; linarith
        have hγ_le1 : γ ≤ 1 := by
          have h1 : 1 + η ≤ a ^ 2 := by linarith [vecNormSq_nonneg v]
          have h2 : Real.sqrt (1 + η) ≤ a := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ a)]; exact Real.sqrt_le_sqrt h1
          exact (div_le_one (by linarith)).mpr h2
        have hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v := by
          simp only [γ, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + η)]
          have ha_ne : a ≠ 0 := by linarith
          field_simp [ha_ne]; linarith
        set Qu := householderMat u
        set B := schurBMat a γ v
        set Binv := schurBInvMat a γ v
        have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
        have hQuQt : Qu * Quᵀ = 1 := householderMat_mul_transpose_self u
        have hB_det : B.det = γ := det_schurBMat (by linarith) hγ_pos hrel
        have hB_inv1 : B * Binv = 1 := schurBMat_mul_inv (by linarith) hγ_pos hrel
        have hB_inv2 : Binv * B = 1 := schurBInvMat_mul (by linarith) hγ_pos hrel
        -- Decoupled target set in `(x, (T, S))` coordinates:
        let resSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
          {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε}
        let targetSet : Set ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)) :=
          {p' | vecNormSq (a • p'.1 - (Binv * p'.2.2)ᵀ.mulVec v) ≤ t ^ 2 ∧ p'.2 ∈ resSet}
        -- Map `(U₂, V₂) ↦ (x, (T, S))` where `(x, T) = splitFirstRow (Qu * U₂)` and `S = B * V₂`
        let eFib : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) ≃ᵐ
            ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)) :=
          let eQB : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) ≃ᵐ
              (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) := {
            toFun := fun UV => (Qu * UV.1, B * UV.2)
            invFun := fun UV => (Quᵀ * UV.1, Binv * UV.2)
            left_inv := fun UV => by simp [← Matrix.mul_assoc, hQu, hB_inv2]
            right_inv := fun UV => by simp [← Matrix.mul_assoc, hQuQt, hB_inv1]
            measurable_toFun := by
              have h1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
                rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
                exact Finset.measurable_sum _ fun k _ =>
                  measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
              have h2 : Measurable (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂) := by
                rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
                exact Finset.measurable_sum _ fun k _ =>
                  measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
              exact h1.prodMap h2
            measurable_invFun := by
              have h1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Quᵀ * U₂) := by
                rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
                exact Finset.measurable_sum _ fun k _ =>
                  measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
              have h2 : Measurable (fun S : Matrix (Fin q) (Fin n) ℝ => Binv * S) := by
                rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
                exact Finset.measurable_sum _ fun k _ =>
                  measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
              exact h1.prodMap h2
          }
          eQB.trans (((splitFirstRowEquiv p n).prodCongr (MeasurableEquiv.refl _)).trans
            MeasurableEquiv.prodAssoc)
        -- Show `paramVolume (p+1) q n (eFib ⁻¹' A) = γ⁻¹^n * (volume.prod (paramVolume p q n)) A`
        have heFib_vol : ∀ A : Set ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)),
            paramVolume (p + 1) q n (eFib ⁻¹' A) =
              ENNReal.ofReal (γ⁻¹ ^ n) * (volume.prod (paramVolume p q n)) A := by
          intro A
          have hmap_U : Measure.map (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂)
              (matrixVolume (p + 1) n) = matrixVolume (p + 1) n := by
            have hm : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            ext s hs; rw [Measure.map_apply hm hs, matrixVolume_preimage_orth_left Qu hQu]
          have hmap_V : Measure.map (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂)
              (matrixVolume q n) = ENNReal.ofReal (γ⁻¹ ^ n) • matrixVolume q n := by
            have hm : Measurable (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            ext s hs
            rw [Measure.map_apply hm hs, matrixVolume_preimage_mul_left B (by rw [hB_det]; exact hγ_pos.ne'),
              hB_det, abs_of_pos hγ_pos, Measure.smul_apply, smul_eq_mul]
          have hmp_rest : MeasurePreserving
              (((splitFirstRowEquiv p n).prodCongr (MeasurableEquiv.refl _)).trans
                MeasurableEquiv.prodAssoc)
              (paramVolume (p + 1) q n) (volume.prod (paramVolume p q n)) :=
            (MeasureTheory.measurePreserving_prodAssoc
              (volume : Measure (Fin n → ℝ)) (matrixVolume p n) (matrixVolume q n)).comp
              ((measurePreserving_splitFirstRow p n).prod (MeasurePreserving.id (matrixVolume q n)))
          have hmap_QB : Measure.map (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
              (Qu * UV.1, B * UV.2)) (paramVolume (p + 1) q n) =
              ENNReal.ofReal (γ⁻¹ ^ n) • paramVolume (p + 1) q n := by
            have hm1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            have hm2 : Measurable (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            unfold paramVolume
            rw [show (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
                (Qu * UV.1, B * UV.2)) = Prod.map _ _ from rfl,
              ← Measure.map_prod_map _ _ hm1 hm2, hmap_U, hmap_V,
              measure_prod_smul_right _ _ ENNReal.ofReal_ne_top]
          -- Pull `A` back through `eFib`
          have h1 : paramVolume (p + 1) q n (eFib ⁻¹' A) =
              Measure.map eFib (paramVolume (p + 1) q n) A := (eFib.map_apply A).symm
          rw [h1]
          have hmap_eFib : Measure.map eFib (paramVolume (p + 1) q n) =
              ENNReal.ofReal (γ⁻¹ ^ n) • (volume.prod (paramVolume p q n)) := by
            have hmQB : Measurable (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
                (Qu * UV.1, B * UV.2)) := by
              have hm1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
                rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
                exact Finset.measurable_sum _ fun k _ =>
                  measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
              have hm2 : Measurable (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂) := by
                rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
                exact Finset.measurable_sum _ fun k _ =>
                  measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
              exact hm1.prodMap hm2
            change Measure.map
              ((((splitFirstRowEquiv p n).prodCongr (MeasurableEquiv.refl _)).trans
                MeasurableEquiv.prodAssoc) ∘
                (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
                  (Qu * UV.1, B * UV.2))) (paramVolume (p + 1) q n) = _
            rw [← Measure.map_map hmp_rest.measurable hmQB, hmap_QB,
              Measure.map_smul _ hmp_rest.measurable.aemeasurable, hmp_rest.map_eq]
          rw [hmap_eFib, Measure.smul_apply, smul_eq_mul]
        -- Inclusion of the fiber in `eFib ⁻¹' targetSet`
        have hsub : Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball) ⊆ eFib ⁻¹' targetSet := by
          rintro ⟨U₂, V₂⟩ ⟨hball, hloss⟩
          simp only [Set.mem_preimage, targetSet, resSet, Set.mem_ofPred_eq]
          set x := (splitFirstRowEquiv p n (Qu * U₂)).1
          set T := (splitFirstRowEquiv p n (Qu * U₂)).2
          set S := B * V₂
          have hBinvS : Binv * S = V₂ := by rw [← Matrix.mul_assoc, hB_inv2, Matrix.one_mul]
          -- Norms of `U₂ - UStar2` and `V₂ - SStar` are `≤ ρ`
          have hdist_sq : frobeniusSq (U₂ - UStar2) + frobeniusSq (V₂ - SStar) ≤ ρ ^ 2 := by
            have h1 : frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).1 - UStar) +
                frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).2 - VStar) ≤ ρ ^ 2 :=
              (Real.sqrt_le_left hρ_pos.le).mp hball
            rw [splitBothFirstColsEquiv_symm_apply] at h1
            simp only [UStar, VStar, splitFirstCol_sub, frobeniusSq_splitFirstCol] at h1
            linarith [vecNormSq_nonneg (u - e0 p), vecNormSq_nonneg (v - 0)]
          have hU₂_dist : Real.sqrt (frobeniusSq (U₂ - UStar2)) ≤ ρ :=
            Real.sqrt_le_iff.mpr ⟨hρ_pos.le, by linarith [frobeniusSq_nonneg (V₂ - SStar)]⟩
          have hV₂_dist : Real.sqrt (frobeniusSq (V₂ - SStar)) ≤ ρ :=
            Real.sqrt_le_iff.mpr ⟨hρ_pos.le, by linarith [frobeniusSq_nonneg (U₂ - UStar2)]⟩
          have hV₂_norm : Real.sqrt (frobeniusSq V₂) ≤ R + 1 := by
            have h1 : V₂ = (V₂ - SStar) + SStar := by abel
            have h2 := sqrt_frobeniusSq_add_le (V₂ - SStar) SStar
            rw [← h1] at h2; linarith
          -- `‖T - TStar‖_F ≤ (1 + 2R) ρ` and `‖S - SStar‖_F ≤ (1 + R/3) ρ`
          have hT_dist : Real.sqrt (frobeniusSq (T - TStar)) ≤ (1 + 2 * R) * ρ := by
            have hQu_sub : Qu * U₂ - UStar2 = Qu * (U₂ - UStar2) + (Qu * UStar2 - UStar2) := by
              rw [Matrix.mul_sub]; abel
            have h1 : Real.sqrt (frobeniusSq (Qu * U₂ - UStar2)) ≤ (1 + 2 * R) * ρ := by
              rw [hQu_sub]
              have htri := sqrt_frobeniusSq_add_le (Qu * (U₂ - UStar2)) (Qu * UStar2 - UStar2)
              rw [frobeniusSq_orth_mul Qu hQu] at htri
              have hrot := frobeniusSq_householderMat_mul_sub_le hu_ne (by linarith) UStar2
              have hmul : 2 * Real.sqrt (vecNormSq (u - e0 p)) * Real.sqrt (frobeniusSq UStar2) ≤
                  2 * ρ * R :=
                mul_le_mul (mul_le_mul_of_nonneg_left hu_dist (by norm_num)) hUStar2_norm
                  (Real.sqrt_nonneg _) (by positivity)
              linarith
            have hT_le : frobeniusSq (T - TStar) ≤ frobeniusSq (Qu * U₂ - UStar2) := by
              have hrew : Qu * U₂ - UStar2 = (splitFirstRowEquiv p n).symm (x - 0, T - TStar) := by
                rw [← splitFirstRow_sub]
                congr 1
                exact ((splitFirstRowEquiv p n).symm_apply_apply (Qu * U₂)).symm
              rw [hrew, frobeniusSq_splitFirstRow]
              linarith [vecNormSq_nonneg (x - 0)]
            exact (Real.sqrt_le_sqrt hT_le).trans h1
          have hS_dist : Real.sqrt (frobeniusSq (S - SStar)) ≤ (1 + R) * ρ := by
            have hB_sub : B * V₂ - SStar = B * (V₂ - SStar) + (B * SStar - SStar) := by
              rw [Matrix.mul_sub]; abel
            rw [show S - SStar = B * V₂ - SStar from rfl, hB_sub]
            have htri := sqrt_frobeniusSq_add_le (B * (V₂ - SStar)) (B * SStar - SStar)
            have h1 : Real.sqrt (frobeniusSq (B * (V₂ - SStar))) ≤ ρ :=
              (Real.sqrt_le_sqrt (frobeniusSq_schurBMat_mul_le (by linarith) hγ_pos hrel _)).trans
                hV₂_dist
            have h2 : Real.sqrt (frobeniusSq (B * SStar - SStar)) ≤ R * ρ := by
              have h3 := frobeniusSq_schurBMat_sub_one_mul_le (a := a) (by linarith) hγ_pos v SStar
              have hfrac : vecNormSq v / (a ^ 2 * (1 + γ)) ≤ ρ := by
                have hden : 1 ≤ a ^ 2 * (1 + γ) := by nlinarith only [ha2_ge, hγ_ge_half]
                calc vecNormSq v / (a ^ 2 * (1 + γ)) ≤ vecNormSq v / 1 :=
                      div_le_div_of_nonneg_left (vecNormSq_nonneg v) zero_lt_one hden
                  _ = vecNormSq v := div_one _
                  _ ≤ ρ ^ 2 := hv_ball
                  _ ≤ ρ := by nlinarith only [hρ_pos, hρ4]
              calc Real.sqrt (frobeniusSq (B * SStar - SStar))
                  ≤ (vecNormSq v / (a ^ 2 * (1 + γ))) * Real.sqrt (frobeniusSq SStar) := h3
                _ ≤ ρ * R := mul_le_mul hfrac hS_le_R (Real.sqrt_nonneg _) hρ_pos.le
                _ = R * ρ := mul_comm _ _
            linarith
          have hTS_ball : (T, S) ∈ paramFrobBall (TStar, SStar) ρ' := by
            unfold paramFrobBall paramDist
            rw [Set.mem_ofPred_eq]
            have hsq : frobeniusSq (T - TStar) + frobeniusSq (S - SStar) ≤
                (Real.sqrt (frobeniusSq (T - TStar)) + Real.sqrt (frobeniusSq (S - SStar))) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (frobeniusSq_nonneg _), Real.sq_sqrt (frobeniusSq_nonneg _)]
              have hcross : 0 ≤ 2 * Real.sqrt (frobeniusSq (T - TStar)) *
                  Real.sqrt (frobeniusSq (S - SStar)) := by positivity
              linarith
            calc Real.sqrt (frobeniusSq (T - TStar) + frobeniusSq (S - SStar))
                ≤ Real.sqrt ((Real.sqrt (frobeniusSq (T - TStar)) +
                    Real.sqrt (frobeniusSq (S - SStar))) ^ 2) := Real.sqrt_le_sqrt hsq
              _ = Real.sqrt (frobeniusSq (T - TStar)) + Real.sqrt (frobeniusSq (S - SStar)) :=
                  Real.sqrt_sq (by positivity)
              _ ≤ (1 + 2 * R) * ρ + (1 + R) * ρ := add_le_add hT_dist hS_dist
              _ = ρ' := by simp only [ρ']; ring
          -- Schur block loss decomposition
          have hpivot := indefSymLoss_positive_pivot M₂ hM₂ u U₂ v V₂ hγ_pos (by linarith) hrel
          rw [splitBothFirstColsEquiv_symm_apply] at hloss
          change indefSymLoss (diagExtend 1 M₂)
            ((splitFirstColEquiv (p + 1) n).symm (u, U₂),
             (splitFirstColEquiv q n).symm (v, V₂)) ≤ ε at hloss
          change indefSymLoss (diagExtend 1 M₂) _ = _ at hpivot
          rw [hpivot] at hloss
          set wv := V₂ᵀ.mulVec v
          set z := a • x - wv
          set D := Tᵀ * T - Sᵀ * S - M₂
          set E := (a ^ 2)⁻¹ • (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv + Matrix.vecMulVec z z)
          have hz_sq : vecNormSq z ≤ t ^ 2 := by
            linarith [sq_nonneg (a ^ 2 - vecNormSq v - 1), frobeniusSq_nonneg (D + E), vecNormSq_nonneg z]
          have hDE_sq : frobeniusSq (D + E) ≤ t ^ 2 := by
            linarith [sq_nonneg (a ^ 2 - vecNormSq v - 1), vecNormSq_nonneg z]
          have hz_norm : Real.sqrt (vecNormSq z) ≤ t := Real.sqrt_le_iff.mpr ⟨ht_pos.le, hz_sq⟩
          have hE_norm : Real.sqrt (frobeniusSq E) ≤ C_E * t := by
            have h1 := sqrt_frobeniusSq_schurE_le (by linarith : 0 < a) v V₂ z
            have ha_inv : (a ^ 2)⁻¹ ≤ 4 / 3 := by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact ha2_ge
            have hterm1 : 2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq z) ≤
                2 * (R + 1) ^ 2 * t := by
              have hv1 : Real.sqrt (vecNormSq v) ≤ R + 1 := by linarith
              calc 2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq z)
                  ≤ 2 * (R + 1) * (R + 1) * t := by gcongr
                _ = 2 * (R + 1) ^ 2 * t := by ring
            have hterm2 : vecNormSq z ≤ t := by nlinarith only [hz_sq, ht_le4, ht_pos]
            calc Real.sqrt (frobeniusSq E)
                ≤ (a ^ 2)⁻¹ * (2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) *
                    Real.sqrt (vecNormSq z) + vecNormSq z) := h1
              _ ≤ (4 / 3 : ℝ) * (2 * (R + 1) ^ 2 * t + t) :=
                  mul_le_mul ha_inv (by linarith) (add_nonneg (by positivity) (vecNormSq_nonneg z)) (by norm_num)
              _ = C_E * t := by simp only [C_E]; ring
          have hD_loss : indefSymLoss M₂ (T, S) ≤ C_t * ε := by
            have hD_eq : D = (D + E) - E := by abel
            have hD_sqrt : Real.sqrt (frobeniusSq D) ≤ (1 + C_E) * t := by
              rw [hD_eq]
              have hDE_norm : Real.sqrt (frobeniusSq (D + E)) ≤ t :=
                Real.sqrt_le_iff.mpr ⟨ht_pos.le, hDE_sq⟩
              linarith [sqrt_frobeniusSq_sub_le (D + E) E]
            change frobeniusSq D ≤ C_t * ε
            calc frobeniusSq D = (Real.sqrt (frobeniusSq D)) ^ 2 :=
                  (Real.sq_sqrt (frobeniusSq_nonneg D)).symm
              _ ≤ ((1 + C_E) * t) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD_sqrt 2
              _ = C_t * ε := by simp only [C_t]; rw [mul_pow, ht_sq]
          have hfib_apply : eFib (U₂, V₂) = (x, (T, S)) := rfl
          rw [hfib_apply]
          exact ⟨by simpa [hBinvS] using hz_sq, hTS_ball, hD_loss⟩
        -- Measure `targetSet` via Fubini (swap to integrate `x` inside `(T, S)`!)
        have hres_meas : MeasurableSet resSet :=
          (measurableSet_paramFrobBall (TStar, SStar) ρ').inter
            (measurableSet_le (measurable_indefSymLoss M₂) measurable_const)
        have htarget_meas : MeasurableSet targetSet := by
          have h1 : Measurable fun p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) =>
              vecNormSq (a • p'.1 - (Binv * p'.2.2)ᵀ.mulVec v) := by
            unfold vecNormSq
            refine Finset.measurable_sum _ fun j _ => ?_
            have hm1 : Measurable fun p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) =>
                a * p'.1 j := measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)
            have hm2 : Measurable fun p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) =>
                ((Binv * p'.2.2)ᵀ.mulVec v) j := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
              refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ measurable_const
              exact Finset.measurable_sum _ fun r _ =>
                measurable_const.mul ((Matrix.measurable_apply (i := r) (j := j)).comp
                  (measurable_snd.comp measurable_snd))
            exact (hm1.sub hm2).pow_const 2
          exact (measurableSet_le h1 measurable_const).inter (hres_meas.preimage measurable_snd)
        have htarget_vol : (volume.prod (paramVolume p q n)) targetSet ≤
            ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n) * paramVolume p q n resSet := by
          rw [Measure.prod_apply_symm htarget_meas]
          calc ∫⁻ ts, volume ((fun x => (x, ts)) ⁻¹' targetSet) ∂(paramVolume p q n)
              ≤ ∫⁻ ts, Set.indicator resSet
                  (fun _ => ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n)) ts
                  ∂(paramVolume p q n) := by
                refine lintegral_mono fun ts => ?_
                by_cases hts : ts ∈ resSet
                · simp only [Set.indicator_of_mem hts]
                  have heq : (fun x => (x, ts)) ⁻¹' targetSet =
                      {x : Fin n → ℝ | vecNormSq (a • x - (Binv * ts.2)ᵀ.mulVec v) ≤ t ^ 2} := by
                    ext x; exact ⟨fun h => h.1, fun h => ⟨h, hts⟩⟩
                  rw [heq, volume_vecNormSq_shifted_le n (by linarith) ht_pos.le]
                  apply ENNReal.ofReal_le_ofReal
                  refine mul_le_mul_of_nonneg_right ?_ (unitBallVolReal_pos n).le
                  exact pow_le_pow_left₀ (by positivity) (by
                    rw [div_le_iff₀ (by linarith : 0 < a)]
                    have hmul := mul_le_mul_of_nonneg_left ha_ge (by positivity : (0 : ℝ) ≤ 2 * t)
                    linarith) n
                · simp only [Set.indicator_of_notMem hts]
                  have hemp : (fun x => (x, ts)) ⁻¹' targetSet = ∅ := by
                    ext x; exact ⟨fun h => hts h.2, False.elim⟩
                  rw [hemp, measure_empty]
            _ = ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n) * paramVolume p q n resSet :=
                lintegral_indicator_const hres_meas _
        have hγ_inv_le : γ⁻¹ ^ n ≤ (2 : ℝ) ^ n :=
          pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hγ_pos (by norm_num)).mpr (by linarith)) n
        calc paramVolume (p + 1) q n (Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball))
            ≤ paramVolume (p + 1) q n (eFib ⁻¹' targetSet) := measure_mono hsub
          _ = ENNReal.ofReal (γ⁻¹ ^ n) * (volume.prod (paramVolume p q n)) targetSet :=
              heFib_vol targetSet
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n) * paramVolume p q n resSet) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hγ_inv_le) htarget_vol
          _ = ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n * (2 : ℝ) ^ n) *
                paramVolume p q n resSet := by
              conv_lhs =>
                rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two n), mul_comm ((2 : ℝ) ^ n)]
      · -- Inadmissible `(u, v)`: fiber is empty!
        simp only [Set.indicator_of_notMem hadm]
        have hemp : Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball) = ∅ := by
          ext ⟨U₂, V₂⟩
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hball, hloss⟩
          apply hadm
          have hdist_sq : vecNormSq (u - e0 p) + frobeniusSq (U₂ - UStar2) +
              (vecNormSq v + frobeniusSq (V₂ - SStar)) ≤ ρ ^ 2 := by
            have h1 : frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).1 - UStar) +
                frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).2 - VStar) ≤ ρ ^ 2 :=
              (Real.sqrt_le_left hρ_pos.le).mp hball
            rw [splitBothFirstColsEquiv_symm_apply] at h1
            simp only [UStar, VStar, splitFirstCol_sub, frobeniusSq_splitFirstCol, sub_zero] at h1
            exact h1
          have h00_le : (vecNormSq u - vecNormSq v - 1) ^ 2 ≤ t ^ 2 := by
            have h00 : (indefSymMap ((splitFirstColEquiv (p + 1) n).symm (u, U₂))
                ((splitFirstColEquiv q n).symm (v, V₂)) - diagExtend 1 M₂) 0 0 =
                vecNormSq u - vecNormSq v - 1 := by
              simp [indefSymMap, diagExtend, splitFirstColEquiv_symm_apply, Matrix.mul_apply,
                vecNormSq, sq]
            rw [splitBothFirstColsEquiv_symm_apply] at hloss
            have h1 := sq_entry_le_frobeniusSq (indefSymMap ((splitFirstColEquiv (p + 1) n).symm (u, U₂))
              ((splitFirstColEquiv q n).symm (v, V₂)) - diagExtend 1 M₂) 0 0
            rw [h00] at h1
            exact h1.trans (ht_sq ▸ hloss)
          have hη_abs : |vecNormSq u - vecNormSq v - 1| ≤ t := by
            rw [← Real.sqrt_sq_eq_abs]
            exact (Real.sqrt_le_sqrt h00_le).trans_eq (Real.sqrt_sq ht_pos.le)
          rw [abs_le] at hη_abs
          refine ⟨by linarith [frobeniusSq_nonneg (U₂ - UStar2), vecNormSq_nonneg v,
              frobeniusSq_nonneg (V₂ - SStar)],
            by linarith [vecNormSq_nonneg (u - e0 p), frobeniusSq_nonneg (U₂ - UStar2),
              frobeniusSq_nonneg (V₂ - SStar)],
            by linarith, by linarith⟩
        rw [hemp, measure_empty]
    -- Upper bound `(volume.prod volume) admUV` by integrating `u` in the shell at fixed `v`!
    have hadm_vol : (volume.prod volume) admUV ≤
        ENNReal.ofReal ((ρ ^ q * unitBallVolReal q) * (2 * cSh2 * t)) := by
      rw [Measure.prod_apply_symm hadm_meas]
      have hv_meas : MeasurableSet {v : Fin q → ℝ | vecNormSq v ≤ ρ ^ 2} := by
        have hcont : Continuous (vecNormSq (q := q)) := by
          unfold vecNormSq; exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
        exact (isClosed_le hcont continuous_const).measurableSet
      calc ∫⁻ v, volume ((fun u => (u, v)) ⁻¹' admUV)
          ≤ ∫⁻ v, Set.indicator {v : Fin q → ℝ | vecNormSq v ≤ ρ ^ 2}
              (fun _ => ENNReal.ofReal (2 * cSh2 * t)) v := by
            refine lintegral_mono fun v => ?_
            by_cases hv : vecNormSq v ≤ ρ ^ 2
            · have hv' : v ∈ {v : Fin q → ℝ | vecNormSq v ≤ ρ ^ 2} := hv
              simp only [Set.indicator_of_mem hv']
              have hsub : (fun u => (u, v)) ⁻¹' admUV ⊆
                  {u : Fin (p + 1) → ℝ | 1 + vecNormSq v - t ≤ vecNormSq u ∧
                    vecNormSq u ≤ 1 + vecNormSq v + t} := fun u hu => ⟨hu.2.2.1, hu.2.2.2⟩
              have hv14 : vecNormSq v ≤ 1 / 16 := hv.trans (by nlinarith only [hρ_pos, hρ4])
              have hbd := (hSh (1 + vecNormSq v - t) (1 + vecNormSq v + t)
                (by linarith [vecNormSq_nonneg v]) (by linarith) (by linarith)).2
              exact (measure_mono hsub).trans (hbd.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl)))
            · have hv' : v ∉ {v : Fin q → ℝ | vecNormSq v ≤ ρ ^ 2} := hv
              simp only [Set.indicator_of_notMem hv']
              have hemp : (fun u => (u, v)) ⁻¹' admUV = ∅ := by
                ext u; exact ⟨fun h => hv h.2.1, False.elim⟩
              rw [hemp, measure_empty]
        _ = ENNReal.ofReal (2 * cSh2 * t) * volume {v : Fin q → ℝ | vecNormSq v ≤ ρ ^ 2} :=
            lintegral_indicator_const hv_meas _
        _ = ENNReal.ofReal ((ρ ^ q * unitBallVolReal q) * (2 * cSh2 * t)) := by
            rw [volume_vecNormSq_le q hρ_pos.le, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    calc ∫⁻ uv, paramVolume (p + 1) q n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball))
        ≤ ∫⁻ uv, Set.indicator admUV
            (fun _ => ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n * (2 : ℝ) ^ n) *
              paramVolume p q n
                {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε}) uv :=
          lintegral_mono hfib
      _ = (ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n * (2 : ℝ) ^ n) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε}) *
            (volume.prod volume) admUV := lintegral_indicator_const hadm_meas _
      _ ≤ (ENNReal.ofReal ((2 * t) ^ n * unitBallVolReal n * (2 : ℝ) ^ n) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε}) *
            ENNReal.ofReal ((ρ ^ q * unitBallVolReal q) * (2 * cSh2 * t)) := by gcongr
      _ = ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε} := by
          have hnn : 0 ≤ (ρ ^ q * unitBallVolReal q) * (2 * cSh2 * t) :=
            mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le q) (unitBallVolReal_pos q).le) (by positivity)
          conv_lhs => rw [mul_comm (ENNReal.ofReal _ * _), ← mul_assoc, ← ENNReal.ofReal_mul hnn]
          congr 2
          rw [mul_pow, ← ht_pow]; simp only [C_u]; ring

private lemma pos_lower_admVol_ge (p q : ℕ) {h d : ℝ}
    (hh_pos : 0 < h) (hh_le8 : h ≤ 1 / 8) (hd_pos : 0 < d) (hd_le8 : d ≤ 1 / 8)
    (hadm_meas : MeasurableSet {uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) |
      vecNormSq uv.2 ≤ h ^ 2 ∧
      vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
      0 ≤ uv.1 0 ∧
      1 + vecNormSq uv.2 - d ≤ vecNormSq uv.1 ∧
      vecNormSq uv.1 ≤ 1 + vecNormSq uv.2 + d}) :
    ENNReal.ofReal ((h ^ q * unitBallVolReal q) * (h ^ p * unitBallVolReal p) *
        ((2 / 3 : ℝ) * d)) ≤
      (volume.prod volume) {uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) |
        vecNormSq uv.2 ≤ h ^ 2 ∧
        vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
        0 ≤ uv.1 0 ∧
        1 + vecNormSq uv.2 - d ≤ vecNormSq uv.1 ∧
        vecNormSq uv.1 ≤ 1 + vecNormSq uv.2 + d} := by
  let admUV : Set ((Fin (p + 1) → ℝ) × (Fin q → ℝ)) :=
    {uv | vecNormSq uv.2 ≤ h ^ 2 ∧
          vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
          0 ≤ uv.1 0 ∧
          1 + vecNormSq uv.2 - d ≤ vecNormSq uv.1 ∧
          vecNormSq uv.1 ≤ 1 + vecNormSq uv.2 + d}
  rw [Measure.prod_apply_symm hadm_meas]
  have hv_meas : MeasurableSet {v : Fin q → ℝ | vecNormSq v ≤ h ^ 2} := by
    have hcont : Continuous (vecNormSq (q := q)) := by
      unfold vecNormSq; exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  calc ENNReal.ofReal ((h ^ q * unitBallVolReal q) * (h ^ p * unitBallVolReal p) * ((2 / 3 : ℝ) * d))
      = ENNReal.ofReal ((h ^ p * unitBallVolReal p) * ((2 / 3 : ℝ) * d)) *
          volume {v : Fin q → ℝ | vecNormSq v ≤ h ^ 2} := by
        have hnn : 0 ≤ (h ^ p * unitBallVolReal p) * ((2 / 3 : ℝ) * d) :=
          mul_nonneg (mul_nonneg (pow_nonneg hh_pos.le p) (unitBallVolReal_pos p).le) (by positivity)
        rw [volume_vecNormSq_le q hh_pos.le, ← ENNReal.ofReal_mul hnn]
        congr 1; ring
    _ = ∫⁻ v, Set.indicator {v : Fin q → ℝ | vecNormSq v ≤ h ^ 2}
          (fun _ => ENNReal.ofReal ((h ^ p * unitBallVolReal p) * ((2 / 3 : ℝ) * d))) v :=
        (lintegral_indicator_const hv_meas _).symm
    _ ≤ ∫⁻ v, volume ((fun u => (u, v)) ⁻¹' admUV) := by
        refine lintegral_mono fun v => ?_
        by_cases hv : vecNormSq v ≤ h ^ 2
        · have hv' : v ∈ {v : Fin q → ℝ | vecNormSq v ≤ h ^ 2} := hv
          simp only [Set.indicator_of_mem hv']
          let eU := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
          have hmpU := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
          have hmeas_v : MeasurableSet (eU.symm ⁻¹' ((fun u => (u, v)) ⁻¹' admUV)) :=
            eU.symm.measurable (hadm_meas.preimage (measurable_id.prodMk measurable_const))
          rw [← hmpU.symm.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_v]
          have hup_meas : MeasurableSet {u' : Fin p → ℝ | vecNormSq u' ≤ h ^ 2} := by
            have hcont : Continuous (vecNormSq (q := p)) := by
              unfold vecNormSq; exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
            exact (isClosed_le hcont continuous_const).measurableSet
          calc ENNReal.ofReal ((h ^ p * unitBallVolReal p) * ((2 / 3 : ℝ) * d))
              = ENNReal.ofReal ((2 / 3 : ℝ) * d) * volume {u' : Fin p → ℝ | vecNormSq u' ≤ h ^ 2} := by
                rw [volume_vecNormSq_le p hh_pos.le, ← ENNReal.ofReal_mul (by positivity), mul_comm]
            _ = ∫⁻ u', Set.indicator {u' : Fin p → ℝ | vecNormSq u' ≤ h ^ 2}
                  (fun _ => ENNReal.ofReal ((2 / 3 : ℝ) * d)) u' :=
                (lintegral_indicator_const hup_meas _).symm
            _ ≤ ∫⁻ u', volume ((fun u₀ => (u₀, u')) ⁻¹' (eU.symm ⁻¹' ((fun u => (u, v)) ⁻¹' admUV))) := by
                refine lintegral_mono fun u' => ?_
                by_cases hu' : vecNormSq u' ≤ h ^ 2
                · have hu'' : u' ∈ {u' : Fin p → ℝ | vecNormSq u' ≤ h ^ 2} := hu'
                  simp only [Set.indicator_of_mem hu'']
                  set w := 1 + vecNormSq v - vecNormSq u'
                  have hw_lo : 1 / 4 ≤ w - d := by
                    nlinarith only [hu', vecNormSq_nonneg v, hh_le8, hd_le8, hh_pos]
                  have hw_hi : w + d ≤ 9 / 4 := by
                    nlinarith only [hv, vecNormSq_nonneg u', hh_le8, hd_le8, hh_pos]
                  have hsub_Icc : Set.Icc (Real.sqrt (w - d)) (Real.sqrt (w + d)) ⊆
                      (fun u₀ => (u₀, u')) ⁻¹' (eU.symm ⁻¹' ((fun u => (u, v)) ⁻¹' admUV)) := by
                    intro u₀ ⟨hlo, hhi⟩
                    have hu₀_nn : 0 ≤ u₀ := (Real.sqrt_nonneg _).trans hlo
                    have hsq_lo : w - d ≤ u₀ ^ 2 := by
                      calc w - d = (Real.sqrt (w - d)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
                        _ ≤ u₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
                    have hsq_hi : u₀ ^ 2 ≤ w + d := by
                      calc u₀ ^ 2 ≤ (Real.sqrt (w + d)) ^ 2 := pow_le_pow_left₀ hu₀_nn hhi 2
                        _ = w + d := Real.sq_sqrt (by linarith)
                    have heU : eU.symm (u₀, u') = Fin.cons u₀ u' := by
                      ext i
                      refine Fin.cases ?_ (fun i' => ?_) i
                      · change Fin.insertNth (α := fun _ => ℝ) 0 u₀ u' 0 = u₀
                        exact Fin.insertNth_apply_same (α := fun _ : Fin (p + 1) => ℝ) 0 u₀ u'
                      · change Fin.insertNth (α := fun _ => ℝ) 0 u₀ u' (Fin.succAbove 0 i') = u' i'
                        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (p + 1) => ℝ) 0 u₀ u' i'
                    have hnorm : vecNormSq (eU.symm (u₀, u')) = u₀ ^ 2 + vecNormSq u' := by
                      rw [heU]; simp only [vecNormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
                    refine ⟨hv, ?_, ?_, by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
                    · change vecNormSq (fun i : Fin p => eU.symm (u₀, u') i.succ) ≤ h ^ 2
                      rw [heU]; exact hu'
                    · change 0 ≤ eU.symm (u₀, u') 0
                      rw [heU]; exact hu₀_nn
                  have hlen : (2 / 3 : ℝ) * d ≤ Real.sqrt (w + d) - Real.sqrt (w - d) := by
                    have hs1 : Real.sqrt (w + d) ≤ 3 / 2 := by
                      rw [Real.sqrt_le_left (by norm_num)]; linarith
                    have hs2 : Real.sqrt (w - d) ≤ 3 / 2 := by
                      rw [Real.sqrt_le_left (by norm_num)]; linarith
                    have hs_pos : 0 < Real.sqrt (w + d) + Real.sqrt (w - d) := by
                      have : 0 < Real.sqrt (w + d) := Real.sqrt_pos.mpr (by linarith)
                      linarith [Real.sqrt_nonneg (w - d)]
                    have hdiff : (Real.sqrt (w + d) - Real.sqrt (w - d)) *
                        (Real.sqrt (w + d) + Real.sqrt (w - d)) = 2 * d := by
                      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith),
                        Real.sq_sqrt (by linarith)]; ring
                    nlinarith only [hs1, hs2, hs_pos, hdiff, hd_pos]
                  calc ENNReal.ofReal ((2 / 3 : ℝ) * d)
                      ≤ ENNReal.ofReal (Real.sqrt (w + d) - Real.sqrt (w - d)) :=
                        ENNReal.ofReal_le_ofReal hlen
                    _ = volume (Set.Icc (Real.sqrt (w - d)) (Real.sqrt (w + d))) :=
                        Real.volume_Icc.symm
                    _ ≤ volume ((fun u₀ => (u₀, u')) ⁻¹' (eU.symm ⁻¹' ((fun u => (u, v)) ⁻¹' admUV))) :=
                        measure_mono hsub_Icc
                · have hu'' : u' ∉ {u' : Fin p → ℝ | vecNormSq u' ≤ h ^ 2} := hu'
                  rw [Set.indicator_of_notMem hu'']; exact bot_le
        · have hv' : v ∉ {v : Fin q → ℝ | vecNormSq v ≤ h ^ 2} := hv
          rw [Set.indicator_of_notMem hv']; exact bot_le

private lemma pos_lower_target_vol {p q n : ℕ}
    {M₂ : Matrix (Fin n) (Fin n) ℝ}
    {TStar : Matrix (Fin p) (Fin n) ℝ} {SStar : Matrix (Fin q) (Fin n) ℝ}
    {h c ε a d : ℝ} (ha_pos : 0 < a) (ha_le2 : a ≤ 2) (hd_pos : 0 < d)
    (v : Fin q → ℝ) (Binv : Matrix (Fin q) (Fin q) ℝ) :
    ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) *
        paramVolume p q n {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε} ≤
      (volume.prod (paramVolume p q n))
        {p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) |
          vecNormSq (a • p'.1 - (Binv * p'.2.2)ᵀ.mulVec v) ≤ d ^ 2 ∧
          p'.2 ∈ {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}} := by
  let resSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
    {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}
  let targetSet : Set ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)) :=
    {p' | vecNormSq (a • p'.1 - (Binv * p'.2.2)ᵀ.mulVec v) ≤ d ^ 2 ∧ p'.2 ∈ resSet}
  have hres_meas : MeasurableSet resSet :=
    (measurableSet_paramFrobBall (TStar, SStar) h).inter
      (measurableSet_le (measurable_indefSymLoss M₂) measurable_const)
  have htarget_meas : MeasurableSet targetSet := by
    have h1 : Measurable fun p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) =>
        vecNormSq (a • p'.1 - (Binv * p'.2.2)ᵀ.mulVec v) := by
      unfold vecNormSq
      refine Finset.measurable_sum _ fun j _ => ?_
      have hm1 : Measurable fun p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) =>
          a * p'.1 j := measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)
      have hm2 : Measurable fun p' : (Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) =>
          ((Binv * p'.2.2)ᵀ.mulVec v) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
        refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ measurable_const
        exact Finset.measurable_sum _ fun r _ =>
          measurable_const.mul ((Matrix.measurable_apply (i := r) (j := j)).comp
            (measurable_snd.comp measurable_snd))
      exact (hm1.sub hm2).pow_const 2
    exact (measurableSet_le h1 measurable_const).inter (hres_meas.preimage measurable_snd)
  rw [Measure.prod_apply_symm htarget_meas, ← lintegral_indicator_const hres_meas]
  refine lintegral_mono fun ts => ?_
  by_cases hts : ts ∈ resSet
  · simp only [Set.indicator_of_mem hts]
    have heq : (fun x => (x, ts)) ⁻¹' targetSet =
        {x : Fin n → ℝ | vecNormSq (a • x - (Binv * ts.2)ᵀ.mulVec v) ≤ d ^ 2} := by
      ext x; exact ⟨fun h => h.1, fun h => ⟨h, hts⟩⟩
    rw [heq, volume_vecNormSq_shifted_le n ha_pos hd_pos.le]
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right ?_ (unitBallVolReal_pos n).le
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hd_pos.le ha_pos ha_le2) n
  · rw [Set.indicator_of_notMem hts]; exact bot_le

private lemma pos_pivot_eFib_vol {p q n : ℕ}
    (Qu : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (B Binv : Matrix (Fin q) (Fin q) ℝ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hQu : Quᵀ * Qu = 1) (hQuQt : Qu * Quᵀ = 1)
    (hB_det : B.det = γ) (hB_inv1 : B * Binv = 1) (hB_inv2 : Binv * B = 1)
    (targetSet : Set ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ))) :
    paramVolume (p + 1) q n
      ((fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
        ((splitFirstRowEquiv p n (Qu * UV.1)).1,
         ((splitFirstRowEquiv p n (Qu * UV.1)).2, B * UV.2))) ⁻¹' targetSet) =
      ENNReal.ofReal (γ⁻¹ ^ n) * (volume.prod (paramVolume p q n)) targetSet := by
  have hmU : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
  have hmV : Measurable (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
  have hmU' : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Quᵀ * U₂) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
  have hmV' : Measurable (fun S : Matrix (Fin q) (Fin n) ℝ => Binv * S) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
  let eQB : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) ≃ᵐ
      (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) := {
    toFun := fun UV => (Qu * UV.1, B * UV.2)
    invFun := fun UV => (Quᵀ * UV.1, Binv * UV.2)
    left_inv := fun UV => by simp [← Matrix.mul_assoc, hQu, hB_inv2]
    right_inv := fun UV => by simp [← Matrix.mul_assoc, hQuQt, hB_inv1]
    measurable_toFun := hmU.prodMap hmV
    measurable_invFun := hmU'.prodMap hmV'
  }
  let eRest := ((splitFirstRowEquiv p n).prodCongr (MeasurableEquiv.refl (Matrix (Fin q) (Fin n) ℝ))).trans
    MeasurableEquiv.prodAssoc
  let eFib := eQB.trans eRest
  have hmap_U : Measure.map (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂)
      (matrixVolume (p + 1) n) = matrixVolume (p + 1) n := by
    ext s hs; rw [Measure.map_apply hmU hs, matrixVolume_preimage_orth_left Qu hQu]
  have hmap_V : Measure.map (fun V₂ : Matrix (Fin q) (Fin n) ℝ => B * V₂)
      (matrixVolume q n) = ENNReal.ofReal (γ⁻¹ ^ n) • matrixVolume q n := by
    ext s hs
    rw [Measure.map_apply hmV hs, matrixVolume_preimage_mul_left B (by rw [hB_det]; exact hγ_pos.ne'),
      hB_det, abs_of_pos hγ_pos, Measure.smul_apply, smul_eq_mul]
  have hmp_rest : MeasurePreserving eRest
      (paramVolume (p + 1) q n) (volume.prod (paramVolume p q n)) :=
    (MeasureTheory.measurePreserving_prodAssoc
      (volume : Measure (Fin n → ℝ)) (matrixVolume p n) (matrixVolume q n)).comp
      ((measurePreserving_splitFirstRow p n).prod (MeasurePreserving.id (matrixVolume q n)))
  have hmap_QB : Measure.map (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
      (Qu * UV.1, B * UV.2)) (paramVolume (p + 1) q n) =
      ENNReal.ofReal (γ⁻¹ ^ n) • paramVolume (p + 1) q n := by
    unfold paramVolume
    rw [show (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
        (Qu * UV.1, B * UV.2)) = Prod.map _ _ from rfl,
      ← Measure.map_prod_map _ _ hmU hmV, hmap_U, hmap_V,
      measure_prod_smul_right _ _ ENNReal.ofReal_ne_top]
  change paramVolume (p + 1) q n (eFib ⁻¹' targetSet) = _
  rw [(eFib.map_apply targetSet).symm]
  change Measure.map (eRest ∘
      (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
        (Qu * UV.1, B * UV.2))) (paramVolume (p + 1) q n) targetSet = _
  have hmQB : Measurable (fun UV : Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ =>
      (Qu * UV.1, B * UV.2)) := hmU.prodMap hmV
  rw [← Measure.map_map hmp_rest.measurable hmQB, hmap_QB,
    Measure.map_smul _ hmp_rest.measurable.aemeasurable, hmp_rest.map_eq,
    Measure.smul_apply, smul_eq_mul]

private lemma local_positive_pivot_lower {p q n : ℕ}
    {M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₂ : M₂ᵀ = M₂)
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv q n).symm (0, SStar)
    let R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
    let h := ρ / (32 * (1 + R))
    ∃ c_l c_t ε_l : ℝ, 0 < c_l ∧ 0 < c_t ∧ 0 < ε_l ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_l →
        ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c_t * ε} ≤
        paramVolume (p + 1) q (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε} := by
  intro UStar VStar R h
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (frobeniusSq TStar + frobeniusSq SStar)]
  have hT_le_R : Real.sqrt (frobeniusSq TStar) ≤ R := by
    have : Real.sqrt (frobeniusSq TStar) ≤ Real.sqrt (frobeniusSq TStar + frobeniusSq SStar) :=
      Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg SStar])
    linarith
  have hS_le_R : Real.sqrt (frobeniusSq SStar) ≤ R := by
    have : Real.sqrt (frobeniusSq SStar) ≤ Real.sqrt (frobeniusSq TStar + frobeniusSq SStar) :=
      Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg TStar])
    linarith
  have hh_pos : 0 < h := div_pos hρ_pos (by linarith)
  have hh_le8 : h ≤ 1 / 8 := by
    have h1 : (64 : ℝ) ≤ 32 * (1 + R) := by linarith
    have h2 : h ≤ ρ / 64 := div_le_div_of_nonneg_left hρ_pos.le (by norm_num) h1
    linarith
  set UStar2 := (splitFirstRowEquiv p n).symm (0, TStar)
  have hUStar2_norm : Real.sqrt (frobeniusSq UStar2) ≤ R := by
    simpa [UStar2, frobeniusSq_splitFirstRow] using hT_le_R
  have hmp_split := measurePreserving_splitBothFirstCols (p + 1) q n
  let eSplit := splitBothFirstColsEquiv (p + 1) q n
  have hS_meas : ∀ ε : ℝ, MeasurableSet
      {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε} := fun ε =>
    (measurableSet_paramFrobBall (UStar, VStar) ρ).inter
      (measurableSet_le (measurable_indefSymLoss (diagExtend 1 M₂)) measurable_const)
  · -- PART 2: Local Lower Bound
    let CStar : ℝ := (4 / 3 : ℝ) * (4 * R + 1)
    have hCStar_pos : 0 < CStar := by positivity
    let c : ℝ := min (1 / 4) ((Real.sqrt (3 + (1 + CStar) ^ 2))⁻¹)
    have hc_pos : 0 < c := lt_min (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    have hc_sq : (3 + (1 + CStar) ^ 2) * c ^ 2 ≤ 1 := by
      have h1 : c ≤ (Real.sqrt (3 + (1 + CStar) ^ 2))⁻¹ := min_le_right _ _
      have hsq : c ^ 2 ≤ (3 + (1 + CStar) ^ 2)⁻¹ := by
        calc c ^ 2 ≤ ((Real.sqrt (3 + (1 + CStar) ^ 2))⁻¹) ^ 2 := pow_le_pow_left₀ hc_pos.le h1 2
          _ = (3 + (1 + CStar) ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hpos : 0 < 3 + (1 + CStar) ^ 2 := by positivity
      calc (3 + (1 + CStar) ^ 2) * c ^ 2
          ≤ (3 + (1 + CStar) ^ 2) * (3 + (1 + CStar) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsq hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    let c_l : ℝ := (h ^ q * unitBallVolReal q) * (h ^ p * unitBallVolReal p) *
        ((2 / 3 : ℝ) * c) * ((c / 2) ^ n * unitBallVolReal n)
    have hcl_pos : 0 < c_l :=
      mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hh_pos q) (unitBallVolReal_pos q))
        (mul_pos (pow_pos hh_pos p) (unitBallVolReal_pos p))) (by positivity))
        (mul_pos (pow_pos (by positivity) n) (unitBallVolReal_pos n))
    let ε_l : ℝ := (h / c) ^ 2
    have hεl_pos : 0 < ε_l := sq_pos_of_pos (div_pos hh_pos hc_pos)
    refine ⟨c_l, c ^ 2, ε_l, hcl_pos, sq_pos_of_pos hc_pos, hεl_pos, fun ε hε hlt => ?_⟩
    set t := Real.sqrt ε
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hε
    have ht_sq : t ^ 2 = ε := Real.sq_sqrt hε.le
    set d := c * t
    have hd_pos : 0 < d := mul_pos hc_pos ht_pos
    have hd_le_h : d ≤ h := by
      have ht_le : t ≤ h / c := by
        rw [Real.sqrt_le_left (div_pos hh_pos hc_pos).le]; exact hlt.le
      have := mul_le_mul_of_nonneg_left ht_le hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    have hd_le8 : d ≤ 1 / 8 := hd_le_h.trans hh_le8
    have ht_pow : t * t ^ n = ε ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      simp only [t]
      rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    set Sball := {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε}
    rw [← hmp_split.symm.measure_preimage_equiv Sball,
      Measure.prod_apply (eSplit.symm.measurable (hS_meas ε))]
    -- Admissible `(u, v)` region via `(u₀, u_perp)` and `v`
    let admUV : Set ((Fin (p + 1) → ℝ) × (Fin q → ℝ)) :=
      {uv | vecNormSq uv.2 ≤ h ^ 2 ∧
            vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
            0 ≤ uv.1 0 ∧
            1 + vecNormSq uv.2 - d ≤ vecNormSq uv.1 ∧
            vecNormSq uv.1 ≤ 1 + vecNormSq uv.2 + d}
    have hadm_meas : MeasurableSet admUV := by
      have h1 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) => vecNormSq uv.2 := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
      have h2 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) =>
          vecNormSq (fun i : Fin p => uv.1 i.succ) := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i.succ).comp continuous_fst).pow 2
      have h3 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) => uv.1 0 :=
        (continuous_apply 0).comp continuous_fst
      have h4 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ) => vecNormSq uv.1 := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2
      exact ((isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        ((isClosed_le continuous_const h3).inter
          ((isClosed_le ((continuous_const.add h1).sub continuous_const) h4).inter
            (isClosed_le h4 ((continuous_const.add h1).add continuous_const)))))).measurableSet
    -- Lower bound on each fiber `(u, v) ∈ admUV`
    have hfib : ∀ uv ∈ admUV,
        ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε} ≤
          paramVolume (p + 1) q n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball)) := by
      rintro ⟨u, v⟩ ⟨hv_sq, huperp_sq, hu0_nn, hη_lo, hη_hi⟩
      set a := Real.sqrt (vecNormSq u)
      set b := Real.sqrt (vecNormSq v)
      have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
      have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
      have hv_norm : b ≤ h := Real.sqrt_le_iff.mpr ⟨hh_pos.le, hv_sq⟩
      have hu0_sq : (u 0) ^ 2 = vecNormSq u - vecNormSq (fun i : Fin p => u i.succ) := by
        simp only [vecNormSq, Fin.sum_univ_succ]; ring
      have hu0_ge_half : 1 / 2 ≤ u 0 := by
        have h1 : (1 / 4 : ℝ) ≤ (u 0) ^ 2 := by
          nlinarith only [hu0_sq, huperp_sq, hη_lo, vecNormSq_nonneg v, hh_le8, hd_le8, hh_pos]
        nlinarith only [h1, hu0_nn]
      have hu0_le_32 : u 0 ≤ 3 / 2 := by
        have h1 : (u 0) ^ 2 ≤ 9 / 4 := by
          nlinarith only [hu0_sq, hv_sq, hη_hi, vecNormSq_nonneg (fun i : Fin p => u i.succ),
            hh_le8, hd_le8, hh_pos]
        nlinarith only [h1, hu0_nn]
      have hu0_diff : |u 0 - 1| ≤ 2 * h := by
        have h1 : |(u 0) ^ 2 - 1| ≤ h ^ 2 + d := by
          rw [abs_le]; constructor <;> linarith [vecNormSq_nonneg v, vecNormSq_nonneg (fun i : Fin p => u i.succ)]
        have hfac : |(u 0) ^ 2 - 1| = |u 0 - 1| * (u 0 + 1) := by
          have hu1 : 0 < u 0 + 1 := by linarith
          rw [show (u 0) ^ 2 - 1 = (u 0 - 1) * (u 0 + 1) by ring, abs_mul, abs_of_pos hu1]
        nlinarith only [h1, hfac, hu0_ge_half, abs_nonneg (u 0 - 1), hh_le8, hd_le_h, hh_pos]
      have hu_dist : Real.sqrt (vecNormSq (u - e0 p)) ≤ 3 * h := by
        have h1 : vecNormSq (u - e0 p) = (u 0 - 1) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
          simp [vecNormSq, Fin.sum_univ_succ, e0_apply]
        rw [h1]
        have hsq : (u 0 - 1) ^ 2 ≤ 4 * h ^ 2 := by
          rw [← sq_abs]
          calc |u 0 - 1| ^ 2 ≤ (2 * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu0_diff 2
            _ = 4 * h ^ 2 := by ring
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith only [hsq, huperp_sq, hh_pos]
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu0_ge_half; norm_num at hu0_ge_half
      have ha2_ge : 3 / 4 ≤ a ^ 2 := by linarith [vecNormSq_nonneg v, hd_le8]
      have ha_ge : 3 / 4 ≤ a := by rw [Real.le_sqrt (by norm_num) (vecNormSq_nonneg u)]; linarith
      have ha_le2 : a ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith only [hη_hi, hv_sq, hh_le8, hd_le8, hh_pos]
      set η := a ^ 2 - b ^ 2 - 1
      have h1η_ge : 3 / 4 ≤ 1 + η := by linarith [hd_le8]
      set γ := Real.sqrt (1 + η) / a
      have hγ_pos : 0 < γ := div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
      have hγ_le1 : γ ≤ 1 := by
        have h1 : 1 + η ≤ a ^ 2 := by linarith [vecNormSq_nonneg v]
        have h2 : Real.sqrt (1 + η) ≤ a := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ a)]; exact Real.sqrt_le_sqrt h1
        exact (div_le_one (by linarith)).mpr h2
      have hγ_ge_half : 1 / 2 ≤ γ := by
        have ha_le32 : a ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          nlinarith only [hη_hi, hv_sq, hh_le8, hd_le8, hh_pos]
        have hsq : (3 / 4 : ℝ) ≤ Real.sqrt (1 + η) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        rw [le_div_iff₀ (by linarith)]; linarith
      have hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v := by
        simp only [γ, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + η)]
        have ha_ne : a ≠ 0 := by linarith
        field_simp [ha_ne]; linarith
      set Qu := householderMat u
      set B := schurBMat a γ v
      set Binv := schurBInvMat a γ v
      have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
      have hQuQt : Qu * Quᵀ = 1 := householderMat_mul_transpose_self u
      have hB_det : B.det = γ := det_schurBMat (by linarith) hγ_pos hrel
      have hB_inv1 : B * Binv = 1 := schurBMat_mul_inv (by linarith) hγ_pos hrel
      have hB_inv2 : Binv * B = 1 := schurBInvMat_mul (by linarith) hγ_pos hrel
      let resSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
        {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}
      let targetSet : Set ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)) :=
        {p' | vecNormSq (a • p'.1 - (Binv * p'.2.2)ᵀ.mulVec v) ≤ d ^ 2 ∧ p'.2 ∈ resSet}
      let eFib : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) →
          ((Fin n → ℝ) × (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ)) :=
        fun UV => ((splitFirstRowEquiv p n (Qu * UV.1)).1,
          ((splitFirstRowEquiv p n (Qu * UV.1)).2, B * UV.2))
      have heFib_vol : paramVolume (p + 1) q n (eFib ⁻¹' targetSet) =
          ENNReal.ofReal (γ⁻¹ ^ n) * (volume.prod (paramVolume p q n)) targetSet :=
        pos_pivot_eFib_vol Qu B Binv hγ_pos hQu hQuQt hB_det hB_inv1 hB_inv2 targetSet
      -- Inclusion: `eFib ⁻¹' targetSet ⊆ Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball)`
      have hsub : eFib ⁻¹' targetSet ⊆ Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball) := by
        rintro ⟨U₂, V₂⟩ ⟨hz_sq, hTS_ball, hTS_loss⟩
        set x := (splitFirstRowEquiv p n (Qu * U₂)).1
        set T := (splitFirstRowEquiv p n (Qu * U₂)).2
        set S := B * V₂
        change vecNormSq (a • x - (Binv * S)ᵀ.mulVec v) ≤ d ^ 2 at hz_sq
        change (T, S) ∈ paramFrobBall (TStar, SStar) h at hTS_ball
        change indefSymLoss M₂ (T, S) ≤ c ^ 2 * ε at hTS_loss
        have hBinvS : Binv * S = V₂ := by rw [← Matrix.mul_assoc, hB_inv2, Matrix.one_mul]
        rw [hBinvS] at hz_sq
        have hT_dist : Real.sqrt (frobeniusSq (T - TStar)) ≤ h :=
          (Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg (S - SStar)])).trans hTS_ball
        have hS_dist : Real.sqrt (frobeniusSq (S - SStar)) ≤ h :=
          (Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg (T - TStar)])).trans hTS_ball
        have hS_norm : Real.sqrt (frobeniusSq S) ≤ R + h := by
          have h1 : S = (S - SStar) + SStar := by abel
          have h2 := sqrt_frobeniusSq_add_le (S - SStar) SStar
          rw [← h1] at h2; linarith
        -- `‖Binv - I‖ ≤ 4 h²` gives `‖V₂ - SStar‖_F ≤ (1 + 4 R h) h ≤ (1 + R) h` and `‖V₂‖_F ≤ 2 R`
        have hBinv_coeff : vecNormSq v / (a ^ 2 * γ * (1 + γ)) ≤ 4 * h ^ 2 := by
          have hden : (1 / 4 : ℝ) ≤ a ^ 2 * γ * (1 + γ) := by
            have h1 : (3 / 8 : ℝ) ≤ a ^ 2 * γ := by nlinarith only [ha2_ge, hγ_ge_half]
            have h2 : (1 : ℝ) ≤ 1 + γ := by linarith
            calc (1 / 4 : ℝ) ≤ (3 / 8 : ℝ) * 1 := by norm_num
              _ ≤ (a ^ 2 * γ) * (1 + γ) := mul_le_mul h1 h2 zero_le_one (by positivity)
          calc vecNormSq v / (a ^ 2 * γ * (1 + γ))
              ≤ h ^ 2 / (1 / 4 : ℝ) := div_le_div₀ (sq_nonneg h) hv_sq (by norm_num) hden
            _ = 4 * h ^ 2 := by ring
        have hV₂_sub_S : Real.sqrt (frobeniusSq (V₂ - S)) ≤ 4 * h ^ 2 * (R + h) := by
          rw [← hBinvS]
          have h1 := frobeniusSq_schurBInvMat_sub_one_mul_le (a := a) (by linarith) hγ_pos v S
          exact h1.trans (mul_le_mul hBinv_coeff hS_norm (Real.sqrt_nonneg _) (by positivity))
        have hV₂_dist : Real.sqrt (frobeniusSq (V₂ - SStar)) ≤ (1 + R) * h := by
          have h1 : V₂ - SStar = (V₂ - S) + (S - SStar) := by abel
          have h2 := sqrt_frobeniusSq_add_le (V₂ - S) (S - SStar)
          rw [← h1] at h2
          have h3 : 4 * h ^ 2 * (R + h) ≤ R * h := by
            have hRh : R + h ≤ 2 * R := by linarith
            have h8h : 8 * h ≤ 1 := by linarith
            calc 4 * h ^ 2 * (R + h) ≤ 4 * h ^ 2 * (2 * R) :=
                  mul_le_mul_of_nonneg_left hRh (by positivity)
              _ = (8 * h) * (R * h) := by ring
              _ ≤ 1 * (R * h) := mul_le_mul_of_nonneg_right h8h (by positivity)
              _ = R * h := one_mul _
          linarith
        have hV₂_norm : Real.sqrt (frobeniusSq V₂) ≤ 2 * R := by
          have h1 : V₂ = (V₂ - SStar) + SStar := by abel
          have h2 := sqrt_frobeniusSq_add_le (V₂ - SStar) SStar
          rw [← h1] at h2; nlinarith only [h2, hV₂_dist, hS_le_R, hh_le8, hR1, hh_pos]
        have hx_norm : Real.sqrt (vecNormSq x) ≤ (4 * R + 2) * h := by
          have h1 : a • x = (a • x - V₂ᵀ.mulVec v) + V₂ᵀ.mulVec v := by abel
          have h2 : a * Real.sqrt (vecNormSq x) = Real.sqrt (vecNormSq (a • x)) := by
            rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (by linarith)]
          have htri := sqrt_vecNormSq_add_le (a • x - V₂ᵀ.mulVec v) (V₂ᵀ.mulVec v)
          rw [← h1, ← h2] at htri
          have hz_n : Real.sqrt (vecNormSq (a • x - V₂ᵀ.mulVec v)) ≤ d :=
            Real.sqrt_le_iff.mpr ⟨hd_pos.le, hz_sq⟩
          have hwv_n : Real.sqrt (vecNormSq (V₂ᵀ.mulVec v)) ≤ 2 * R * h := by
            calc Real.sqrt (vecNormSq (V₂ᵀ.mulVec v))
                ≤ Real.sqrt (frobeniusSq V₂ᵀ * vecNormSq v) := Real.sqrt_le_sqrt (vecNormSq_mulVec_le _ _)
              _ = Real.sqrt (frobeniusSq V₂) * b := by
                  rw [frobeniusSq_transpose, Real.sqrt_mul (frobeniusSq_nonneg V₂)]
              _ ≤ (2 * R) * h := mul_le_mul hV₂_norm hv_norm (Real.sqrt_nonneg _) (by positivity)
          nlinarith only [htri, hz_n, hwv_n, Real.sqrt_nonneg (vecNormSq x), ha_ge, hd_le_h, hh_pos, hR1]
        have hU₂_dist : Real.sqrt (frobeniusSq (U₂ - UStar2)) ≤ (10 * R + 3) * h := by
          have hQu_diff : Real.sqrt (frobeniusSq (Qu * U₂ - UStar2)) ≤ (4 * R + 3) * h := by
            have hrew : Qu * U₂ - UStar2 = (splitFirstRowEquiv p n).symm (x - 0, T - TStar) := by
              rw [← splitFirstRow_sub]
              congr 1; exact ((splitFirstRowEquiv p n).symm_apply_apply (Qu * U₂)).symm
            rw [hrew, frobeniusSq_splitFirstRow, sub_zero]
            have hsq : vecNormSq x + frobeniusSq (T - TStar) ≤
                (Real.sqrt (vecNormSq x) + Real.sqrt (frobeniusSq (T - TStar))) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (frobeniusSq_nonneg _)]
              have hcross : 0 ≤ 2 * Real.sqrt (vecNormSq x) *
                  Real.sqrt (frobeniusSq (T - TStar)) := by positivity
              linarith
            calc Real.sqrt (vecNormSq x + frobeniusSq (T - TStar))
                ≤ Real.sqrt (vecNormSq x) + Real.sqrt (frobeniusSq (T - TStar)) := by
                  calc _ ≤ Real.sqrt ((Real.sqrt (vecNormSq x) +
                          Real.sqrt (frobeniusSq (T - TStar))) ^ 2) := Real.sqrt_le_sqrt hsq
                    _ = _ := Real.sqrt_sq (by positivity)
              _ ≤ (4 * R + 2) * h + h := add_le_add hx_norm hT_dist
              _ = (4 * R + 3) * h := by ring
          have h1 : U₂ - UStar2 = Quᵀ * ((Qu * U₂ - UStar2) - (Qu * UStar2 - UStar2)) := by
            simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hQu, Matrix.one_mul]; abel
          have hQuT_orth : (Quᵀ)ᵀ * Quᵀ = 1 := by simpa using hQuQt
          rw [h1, frobeniusSq_orth_mul Quᵀ hQuT_orth]
          have htri := sqrt_frobeniusSq_sub_le (Qu * U₂ - UStar2) (Qu * UStar2 - UStar2)
          have hrot := frobeniusSq_householderMat_mul_sub_le hu_ne hu0_nn UStar2
          have hrot_le : 2 * Real.sqrt (vecNormSq (u - e0 p)) * Real.sqrt (frobeniusSq UStar2) ≤
              6 * R * h := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hu_dist (by norm_num : (0 : ℝ) ≤ 2)) hUStar2_norm
              (Real.sqrt_nonneg _) (by positivity)
            linarith
          linarith
        -- Check membership in `paramFrobBall (UStar, VStar) ρ` and `indefSymLoss ≤ ε`
        refine ⟨?_, ?_⟩
        · unfold paramFrobBall paramDist
          rw [Set.mem_ofPred_eq, splitBothFirstColsEquiv_symm_apply]
          simp only [UStar, VStar, splitFirstCol_sub, frobeniusSq_splitFirstCol, sub_zero]
          have hsum_le : vecNormSq (u - e0 p) + frobeniusSq (U₂ - UStar2) +
              (vecNormSq v + frobeniusSq (V₂ - SStar)) ≤
              (3 * h + (10 * R + 3) * h + h + (1 + R) * h) ^ 2 := by
            have h1 : vecNormSq (u - e0 p) ≤ (3 * h) ^ 2 := (Real.sqrt_le_left (by positivity)).mp hu_dist
            have h2 : frobeniusSq (U₂ - UStar2) ≤ ((10 * R + 3) * h) ^ 2 :=
              (Real.sqrt_le_left (by positivity)).mp hU₂_dist
            have h3 : vecNormSq v ≤ h ^ 2 := hv_sq
            have h4 : frobeniusSq (V₂ - SStar) ≤ ((1 + R) * h) ^ 2 :=
              (Real.sqrt_le_left (by positivity)).mp hV₂_dist
            nlinarith only [h1, h2, h3, h4, hh_pos, hR1]
          calc Real.sqrt (vecNormSq (u - e0 p) + frobeniusSq (U₂ - UStar2) +
                (vecNormSq v + frobeniusSq (V₂ - SStar)))
              ≤ 3 * h + (10 * R + 3) * h + h + (1 + R) * h :=
                (Real.sqrt_le_left (by positivity)).mpr hsum_le
            _ = (8 + 11 * R) * h := by ring
            _ ≤ ρ := by
                simp only [h]
                rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 32 * (1 + R))]
                nlinarith only [hρ_pos, hR1]
        · have hpivot := indefSymLoss_positive_pivot M₂ hM₂ u U₂ v V₂ hγ_pos (by linarith) hrel
          rw [splitBothFirstColsEquiv_symm_apply]
          change indefSymLoss (diagExtend 1 M₂) _ = _ at hpivot
          rw [hpivot]
          set wv := V₂ᵀ.mulVec v
          set z := a • x - wv
          set D := Tᵀ * T - Sᵀ * S - M₂
          set E := (a ^ 2)⁻¹ • (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv + Matrix.vecMulVec z z)
          have hη_sq : (a ^ 2 - vecNormSq v - 1) ^ 2 ≤ d ^ 2 := by
            have habs : |a ^ 2 - vecNormSq v - 1| ≤ d := by rw [ha2, abs_le]; constructor <;> linarith
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hz_n : Real.sqrt (vecNormSq z) ≤ d := Real.sqrt_le_iff.mpr ⟨hd_pos.le, hz_sq⟩
          have hE_norm : Real.sqrt (frobeniusSq E) ≤ CStar * d := by
            have h1 := sqrt_frobeniusSq_schurE_le (by linarith : 0 < a) v V₂ z
            have ha_inv : (a ^ 2)⁻¹ ≤ 4 / 3 := by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact ha2_ge
            have hterm1 : 2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) *
                Real.sqrt (vecNormSq z) ≤ 4 * R * d := by
              have hv1 : Real.sqrt (vecNormSq v) ≤ 1 := by linarith [hv_norm, hh_le8]
              calc 2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq z)
                  ≤ 2 * (2 * R) * 1 * d := by gcongr
                _ = 4 * R * d := by ring
            have hterm2 : vecNormSq z ≤ d := by nlinarith only [hz_sq, hd_le8, hd_pos]
            calc Real.sqrt (frobeniusSq E)
                ≤ (a ^ 2)⁻¹ * (2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) *
                    Real.sqrt (vecNormSq z) + vecNormSq z) := h1
              _ ≤ (4 / 3 : ℝ) * (4 * R * d + d) :=
                  mul_le_mul ha_inv (by linarith) (add_nonneg (by positivity) (vecNormSq_nonneg z)) (by norm_num)
              _ = CStar * d := by simp only [CStar]; ring
          have hDE_sq : frobeniusSq (D + E) ≤ (1 + CStar) ^ 2 * d ^ 2 := by
            have hD_n : Real.sqrt (frobeniusSq D) ≤ d := by
              have h1 : frobeniusSq D ≤ d ^ 2 := by
                unfold indefSymLoss indefSymMap at hTS_loss
                simpa [D, d, mul_pow, ht_sq] using hTS_loss
              exact Real.sqrt_le_iff.mpr ⟨hd_pos.le, h1⟩
            have htri := sqrt_frobeniusSq_add_le D E
            have hsum : Real.sqrt (frobeniusSq (D + E)) ≤ (1 + CStar) * d := by linarith
            calc frobeniusSq (D + E) = (Real.sqrt (frobeniusSq (D + E))) ^ 2 :=
                  (Real.sq_sqrt (frobeniusSq_nonneg _)).symm
              _ ≤ ((1 + CStar) * d) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
              _ = (1 + CStar) ^ 2 * d ^ 2 := by ring
          calc (a ^ 2 - vecNormSq v - 1) ^ 2 + 2 * vecNormSq z + frobeniusSq (D + E)
              ≤ (3 + (1 + CStar) ^ 2) * d ^ 2 := by linarith
            _ = ((3 + (1 + CStar) ^ 2) * c ^ 2) * ε := by simp only [d]; rw [mul_pow, ht_sq]; ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hc_sq hε.le
            _ = ε := one_mul ε
      -- Lower bound `(volume.prod (paramVolume p q n)) targetSet`
      have htarget_vol : ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) * paramVolume p q n resSet ≤
          (volume.prod (paramVolume p q n)) targetSet :=
        pos_lower_target_vol (by linarith) ha_le2 hd_pos v Binv
      have hγ_inv_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (γ⁻¹ ^ n) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ((one_le_inv₀ hγ_pos).mpr hγ_le1))
      calc ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) * paramVolume p q n resSet
          = 1 * (ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) * paramVolume p q n resSet) :=
            (one_mul _).symm
        _ ≤ ENNReal.ofReal (γ⁻¹ ^ n) * (volume.prod (paramVolume p q n)) targetSet :=
            mul_le_mul' hγ_inv_ge1 htarget_vol
        _ = paramVolume (p + 1) q n (eFib ⁻¹' targetSet) := heFib_vol.symm
        _ ≤ paramVolume (p + 1) q n (Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball)) := measure_mono hsub
    -- Lower bound `(volume.prod volume) admUV` via 1D interval for `u 0`!
    have hadm_vol : ENNReal.ofReal ((h ^ q * unitBallVolReal q) * (h ^ p * unitBallVolReal p) *
        ((2 / 3 : ℝ) * d)) ≤ (volume.prod volume) admUV :=
      pos_lower_admVol_ge p q hh_pos hh_le8 hd_pos hd_le8 hadm_meas
    calc ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}
        = (ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}) *
          ENNReal.ofReal ((h ^ q * unitBallVolReal q) * (h ^ p * unitBallVolReal p) *
            ((2 / 3 : ℝ) * d)) := by
          have hnn : 0 ≤ (h ^ q * unitBallVolReal q) * (h ^ p * unitBallVolReal p) * ((2 / 3 : ℝ) * d) :=
            mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hh_pos.le q) (unitBallVolReal_pos q).le)
              (mul_nonneg (pow_nonneg hh_pos.le p) (unitBallVolReal_pos p).le)) (by positivity)
          conv_rhs => rw [mul_comm (ENNReal.ofReal _ * _), ← mul_assoc, ← ENNReal.ofReal_mul hnn]
          congr 2; rw [← ht_pow]; simp only [c_l, d]; rw [mul_div_right_comm, mul_pow]; ring
      _ ≤ (ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}) *
          (volume.prod volume) admUV := by gcongr
      _ = ∫⁻ uv, Set.indicator admUV
            (fun _ => ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) *
              paramVolume p q n
                {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c ^ 2 * ε}) uv :=
          (lintegral_indicator_const hadm_meas _).symm
      _ ≤ ∫⁻ uv, paramVolume (p + 1) q n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball)) := by
          refine lintegral_mono fun uv => ?_
          by_cases hm : uv ∈ admUV
          · rw [Set.indicator_of_mem hm]; exact hfib uv hm
          · rw [Set.indicator_of_notMem hm]; exact bot_le

/-- Two-sided Frobenius-ball volume recursion for a canonical positive pivot `M = diag(1, M₂)`
at `W_* = ((e₀; (0; T_*)), (0; S_*))`. -/
theorem local_positive_pivot_ball {p q n : ℕ}
    {M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₂ : M₂ᵀ = M₂)
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv q n).symm (0, SStar)
    let R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
    let h := ρ / (32 * (1 + R))
    let ρ' := (2 + 3 * R) * ρ
    (∃ C_u C_t ε_u : ℝ, 0 < C_u ∧ 0 < C_t ∧ 0 < ε_u ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_u →
        paramVolume (p + 1) q (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε} ≤
        ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) ρ' | indefSymLoss M₂ w' ≤ C_t * ε}) ∧
    (∃ c_l c_t ε_l : ℝ, 0 < c_l ∧ 0 < c_t ∧ 0 < ε_l ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_l →
        ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) h | indefSymLoss M₂ w' ≤ c_t * ε} ≤
        paramVolume (p + 1) q (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ | indefSymLoss (diagExtend 1 M₂) w ≤ ε}) :=
  ⟨local_positive_pivot_upper hM₂ TStar SStar hρ_pos hρ4,
   local_positive_pivot_lower hM₂ TStar SStar hρ_pos hρ4⟩

/-- Small-ball scaling transfer across a canonical positive pivot `M = diag(1, M₂)`. -/
theorem local_positive_pivot_scaling {p q n : ℕ}
    {M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₂ : M₂ᵀ = M₂)
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {lam_res : ℝ} {m_res : ℕ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hRes : ∀ ρ_r : ℝ, 0 < ρ_r → ρ_r < ρ₁ →
      HasVolumeScaling (paramVolume p q n) (indefSymLoss M₂)
        (paramFrobBall (TStar, SStar) ρ_r) lam_res m_res) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv q n).symm (0, SStar)
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume (p + 1) q (n + 1)) (indefSymLoss (diagExtend 1 M₂))
        (paramFrobBall (UStar, VStar) ρ) ((((n + 1 : ℕ) : ℝ) / 2) + lam_res) m_res := by
  intro UStar VStar
  set R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (frobeniusSq TStar + frobeniusSq SStar)]
  let ρ₀ := min (1 / 4) (ρ₁ / (2 + 3 * R))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (div_pos hρ₁ (by linarith))
  refine ⟨ρ₀, hρ₀_pos, fun ρ hρ hρ_lt => ?_⟩
  have hρ4 : ρ ≤ 1 / 4 := (lt_of_lt_of_le hρ_lt (min_le_left _ _)).le
  have hρ'_lt : (2 + 3 * R) * ρ < ρ₁ := by
    have h1 : ρ < ρ₁ / (2 + 3 * R) := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    exact (lt_div_iff₀' (by linarith)).mp h1
  have hh_lt : ρ / (32 * (1 + R)) < ρ₁ := by
    have h1 : ρ / (32 * (1 + R)) < (2 + 3 * R) * ρ := by
      have hden : (1 : ℝ) < 32 * (1 + R) := by linarith
      have : ρ / (32 * (1 + R)) < ρ := div_lt_self hρ hden
      nlinarith
    exact h1.trans hρ'_lt
  obtain ⟨⟨C_u, C_t, ε_u, hCu, hCt, hεu, hUp⟩, ⟨c_l, c_t, ε_l, hcl, hct, hεl, hLow⟩⟩ :=
    local_positive_pivot_ball hM₂ TStar SStar hρ hρ4
  exact hasVolumeScaling_of_pivot_recursion hcl hct hCu hCt hεl hεu hLow hUp
    (hRes _ (div_pos hρ (by linarith)) hh_lt) (hRes _ (mul_pos (by linarith) hρ) hρ'_lt)

/-- Small-ball scaling transfer across a canonical negative pivot `M = diag(-1, M₂)` via swap
`U ↔ V` and target negation `M ↦ -M`. -/
theorem local_negative_pivot_scaling {p q n : ℕ}
    {M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₂ : M₂ᵀ = M₂)
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {lam_res : ℝ} {m_res : ℕ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hRes : ∀ ρ_r : ℝ, 0 < ρ_r → ρ_r < ρ₁ →
      HasVolumeScaling (paramVolume p q n) (indefSymLoss M₂)
        (paramFrobBall (TStar, SStar) ρ_r) lam_res m_res) :
    let UStar := (splitFirstColEquiv p n).symm (0, TStar)
    let VStar := (splitFirstColEquiv (q + 1) n).symm (e0 q, (splitFirstRowEquiv q n).symm (0, SStar))
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume p (q + 1) (n + 1)) (indefSymLoss (diagExtend (-1) M₂))
        (paramFrobBall (UStar, VStar) ρ) ((((n + 1 : ℕ) : ℝ) / 2) + lam_res) m_res := by
  intro UStar VStar
  have hM₂_neg : (-M₂)ᵀ = -M₂ := by rw [Matrix.transpose_neg, hM₂]
  have hRes_swap : ∀ ρ_r : ℝ, 0 < ρ_r → ρ_r < ρ₁ →
      HasVolumeScaling (paramVolume q p n) (indefSymLoss (-M₂))
        (paramFrobBall (SStar, TStar) ρ_r) lam_res m_res := by
    intro ρ_r h1 h2
    refine (hRes ρ_r h1 h2).of_measure_equiv (Equiv.prodComm _ _) (s := 1) zero_lt_one ?_ ?_ ?_
    · intro A
      rw [ENNReal.ofReal_one, one_mul]
      have hmp : MeasurePreserving
          (MeasurableEquiv.prodComm :
            (Matrix (Fin q) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ) ≃ᵐ
            (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ))
          (paramVolume q p n) (paramVolume p q n) :=
        measurePreserving_paramVolume_swap q p n
      exact hmp.measure_preimage_equiv A
    · ext ⟨V, U⟩
      simp [paramFrobBall, paramDist, add_comm]
    · intro ⟨V, U⟩
      unfold indefSymLoss indefSymMap
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hneg : Uᵀ * U - Vᵀ * V - M₂ = -(Vᵀ * V - Uᵀ * U - -M₂) := by abel
      rw [hneg, frobeniusSq_neg]
  obtain ⟨ρ₀, hρ₀, hpos⟩ := local_positive_pivot_scaling hM₂_neg SStar TStar hρ₁ hRes_swap
  refine ⟨ρ₀, hρ₀, fun ρ h1 h2 => ?_⟩
  refine (hpos ρ h1 h2).of_measure_equiv (Equiv.prodComm _ _) (s := 1) zero_lt_one ?_ ?_ ?_
  · intro A
    rw [ENNReal.ofReal_one, one_mul]
    have hmp : MeasurePreserving
        (MeasurableEquiv.prodComm :
          (Matrix (Fin p) (Fin (n + 1)) ℝ × Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ) ≃ᵐ
          (Matrix (Fin (q + 1)) (Fin (n + 1)) ℝ × Matrix (Fin p) (Fin (n + 1)) ℝ))
        (paramVolume p (q + 1) (n + 1)) (paramVolume (q + 1) p (n + 1)) :=
      measurePreserving_paramVolume_swap p (q + 1) (n + 1)
    exact hmp.measure_preimage_equiv A
  · ext ⟨U, V⟩
    simp [UStar, VStar, paramFrobBall, paramDist, add_comm]
  · intro ⟨U, V⟩
    unfold indefSymLoss indefSymMap
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    have hneg : Vᵀ * V - Uᵀ * U - diagExtend 1 (-M₂) = -(Uᵀ * U - Vᵀ * V - diagExtend (-1) M₂) := by
      have hde : diagExtend 1 (-M₂) = -diagExtend (-1) M₂ := by rw [diagExtend_neg, neg_neg]
      rw [hde]; abel
    rw [hneg, frobeniusSq_neg]

/-! ### 3. Local Isotropic Pivot Ball Recursion -/

private lemma local_isotropic_pivot_upper {p q n : ℕ}
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv (q + 1) n).symm (e0 q, (splitFirstRowEquiv q n).symm (0, SStar))
    let R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
    let ρ' := 2 * (1 + 2 * R) * ρ
    ∃ C_u C_t ε_u : ℝ, 0 < C_u ∧ 0 < C_t ∧ 0 < ε_u ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_u →
        paramVolume (p + 1) (q + 1) (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ |
            indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} ≤
        ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) ρ' |
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε} := by
  intro UStar VStar R ρ'
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (frobeniusSq TStar + frobeniusSq SStar)]
  have hT_le_R : Real.sqrt (frobeniusSq TStar) ≤ R :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (frobeniusSq_nonneg SStar))).trans
      (by simp only [R]; linarith)
  have hS_le_R : Real.sqrt (frobeniusSq SStar) ≤ R :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (frobeniusSq_nonneg TStar))).trans
      (by simp only [R]; linarith)
  set UStar2 := (splitFirstRowEquiv p n).symm (0, TStar)
  set VStar2 := (splitFirstRowEquiv q n).symm (0, SStar)
  have hUStar2_norm : Real.sqrt (frobeniusSq UStar2) ≤ R := by
    simpa [UStar2, frobeniusSq_splitFirstRow] using hT_le_R
  have hVStar2_norm : Real.sqrt (frobeniusSq VStar2) ≤ R := by
    simpa [VStar2, frobeniusSq_splitFirstRow] using hS_le_R
  have hmp_split := measurePreserving_splitBothFirstCols (p + 1) (q + 1) n
  let eSplit := splitBothFirstColsEquiv (p + 1) (q + 1) n
  have hS_meas : ∀ ε : ℝ, MeasurableSet
      {w ∈ paramFrobBall (UStar, VStar) ρ |
        indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := fun ε =>
    (measurableSet_paramFrobBall (UStar, VStar) ρ).inter
      (measurableSet_le (measurable_indefSymLoss 0) measurable_const)
  let eRow : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
      (((Fin n → ℝ) × Matrix (Fin p) (Fin n) ℝ) ×
       ((Fin n → ℝ) × Matrix (Fin q) (Fin n) ℝ)) :=
    (splitFirstRowEquiv p n).prodCongr (splitFirstRowEquiv q n)
  let eXYTS := prodFourSwapME (Fin n → ℝ) (Matrix (Fin p) (Fin n) ℝ)
    (Fin n → ℝ) (Matrix (Fin q) (Fin n) ℝ)
  have hmp_row : MeasurePreserving eRow
      (paramVolume (p + 1) (q + 1) n)
      ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n))) :=
    (measurePreserving_splitFirstRow p n).prod (measurePreserving_splitFirstRow q n)
  have hmp_XYTS : MeasurePreserving eXYTS
      ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n)))
      ((volume.prod volume).prod (paramVolume p q n)) :=
    measurePreserving_prodFourSwap volume (matrixVolume p n) volume (matrixVolume q n)
  · -- PART 1: Local Isotropic Upper Bound
    let M_xy : ℝ := (1 + 2 * R) * ρ
    have hMxy_pos : 0 < M_xy := mul_pos (by linarith) hρ_pos
    let C₁ : ℝ := 2 * M_xy * (4 / 3 : ℝ) * (1 + M_xy)
    have hC₁_nn : 0 ≤ C₁ := by positivity
    let C_t : ℝ := (1 + C₁) ^ 2
    obtain ⟨cSh1, cSh2, hcSh1, hcSh12, hSh⟩ := volume_vecNormSq_shell_bounds (q := q + 1)
      (Nat.succ_pos q) (A := 5 / 16) (B := 2) (by norm_num) (by norm_num)
    have hcSh2 : 0 < cSh2 := hcSh1.trans_le hcSh12
    let C_u : ℝ := (ρ ^ (p + 1) * unitBallVolReal (p + 1)) * (2 * cSh2) *
        ((M_xy ^ n * unitBallVolReal n) * ((4 / 3 : ℝ) ^ n * unitBallVolReal n))
    have hCu_pos : 0 < C_u := by
      have h1 := unitBallVolReal_pos (p + 1)
      have h2 := unitBallVolReal_pos n
      positivity
    refine ⟨C_u, C_t, 1 / 16, hCu_pos, by positivity, by norm_num, fun ε hε hε16 => ?_⟩
    set t := Real.sqrt ε
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hε
    have ht_le4 : t ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num; exact hε16.le
    have ht_sq : t ^ 2 = ε := Real.sq_sqrt hε.le
    have ht_pow : t * t ^ n = ε ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      simp only [t]
      rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    set Sball := {w ∈ paramFrobBall (UStar, VStar) ρ |
      indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε}
    rw [← hmp_split.symm.measure_preimage_equiv Sball,
      Measure.prod_apply (eSplit.symm.measurable (hS_meas ε))]
    let admUV : Set ((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) :=
      {uv | vecNormSq (uv.1 - e0 p) ≤ ρ ^ 2 ∧ vecNormSq (uv.2 - e0 q) ≤ ρ ^ 2 ∧
            vecNormSq uv.1 - t ≤ vecNormSq uv.2 ∧ vecNormSq uv.2 ≤ vecNormSq uv.1 + t}
    have hadm_meas : MeasurableSet admUV := by
      have h1 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq (uv.1 - e0 p) := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ =>
          (((continuous_apply i).comp continuous_fst).sub continuous_const).pow 2
      have h2 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq (uv.2 - e0 q) := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ =>
          (((continuous_apply i).comp continuous_snd).sub continuous_const).pow 2
      have h3 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq uv.1 := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2
      have h4 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq uv.2 := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
      exact ((isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        ((isClosed_le (h3.sub continuous_const) h4).inter
          (isClosed_le h4 (h3.add continuous_const))))).measurableSet
    have hfib : ∀ uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
        paramVolume (p + 1) (q + 1) n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball)) ≤
          Set.indicator admUV
            (fun _ => ENNReal.ofReal ((M_xy ^ n * unitBallVolReal n) *
                (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) *
              paramVolume p q n
                {w' ∈ paramFrobBall (TStar, SStar) ρ' |
                  indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε}) uv := by
      intro ⟨u, v⟩
      by_cases hadm : (u, v) ∈ admUV
      · simp only [Set.indicator_of_mem hadm]
        rcases hadm with ⟨hu_ball, hv_ball, hsh_lo, hsh_hi⟩
        set a := Real.sqrt (vecNormSq u)
        set b := Real.sqrt (vecNormSq v)
        have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
        have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
        have hu_dist : Real.sqrt (vecNormSq (u - e0 p)) ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hu_ball⟩
        have hv_dist : Real.sqrt (vecNormSq (v - e0 q)) ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hv_ball⟩
        have hu0 : 3 / 4 ≤ u 0 := by
          have h1 : |u 0 - 1| ≤ ρ := by
            have := abs_apply_le_sqrt_vecNormSq (u - e0 p) 0; simpa [e0_apply] using this.trans hu_dist
          rw [abs_le] at h1; linarith
        have hv0 : 3 / 4 ≤ v 0 := by
          have h1 : |v 0 - 1| ≤ ρ := by
            have := abs_apply_le_sqrt_vecNormSq (v - e0 q) 0; simpa [e0_apply] using this.trans hv_dist
          rw [abs_le] at h1; linarith
        have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu0; norm_num at hu0
        have hv_ne : v ≠ 0 := fun h0 => by rw [h0] at hv0; norm_num at hv0
        have ha_ge : 3 / 4 ≤ a := by
          have h1 := abs_apply_le_sqrt_vecNormSq u 0; rw [abs_of_pos (by linarith)] at h1; linarith
        have hb_ge : 3 / 4 ≤ b := by
          have h1 := abs_apply_le_sqrt_vecNormSq v 0; rw [abs_of_pos (by linarith)] at h1; linarith
        have hab_diff : |b - a| ≤ t := by
          have hsq : |b ^ 2 - a ^ 2| ≤ t := by rw [hb2, ha2, abs_le]; constructor <;> linarith
          have hba : 0 < b + a := by linarith
          have hfac : |b ^ 2 - a ^ 2| = |b - a| * (b + a) := by
            rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_of_pos hba]
          nlinarith [abs_nonneg (b - a)]
        set Qu := householderMat u
        set Qv := householderMat v
        have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
        have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v
        have hQuQt : Qu * Quᵀ = 1 := householderMat_mul_transpose_self u
        have hQvQt : Qv * Qvᵀ = 1 := householderMat_mul_transpose_self v
        let xySet : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
          {yx | vecNormSq yx.1 ≤ M_xy ^ 2 ∧ vecNormSq (a • yx.2 - b • yx.1) ≤ t ^ 2}
        let tsSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
          {w' ∈ paramFrobBall (TStar, SStar) ρ' |
            indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε}
        let eQ : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
            (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) := {
          toFun := fun UV => (Qu * UV.1, Qv * UV.2)
          invFun := fun UV => (Quᵀ * UV.1, Qvᵀ * UV.2)
          left_inv := fun UV => by simp [← Matrix.mul_assoc, hQu, hQv]
          right_inv := fun UV => by simp [← Matrix.mul_assoc, hQuQt, hQvQt]
          measurable_toFun := by
            have hm1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            have hm2 : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            exact hm1.prodMap hm2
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
        have hmpQ : MeasurePreserving eQ (paramVolume (p + 1) (q + 1) n) (paramVolume (p + 1) (q + 1) n) := by
          have h1 : MeasurePreserving (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂)
              (matrixVolume (p + 1) n) (matrixVolume (p + 1) n) := by
            have hm : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            refine ⟨hm, by ext s hs; rw [Measure.map_apply hm hs, matrixVolume_preimage_orth_left Qu hQu]⟩
          have h2 : MeasurePreserving (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂)
              (matrixVolume (q + 1) n) (matrixVolume (q + 1) n) := by
            have hm : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂) := by
              rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
              exact Finset.measurable_sum _ fun k _ =>
                measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
            refine ⟨hm, by ext s hs; rw [Measure.map_apply hm hs, matrixVolume_preimage_orth_left Qv hQv]⟩
          exact h1.prod h2
        have hsub : Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball) ⊆
            eQ ⁻¹' (eRow ⁻¹' (eXYTS ⁻¹' (xySet ×ˢ tsSet))) := by
          rintro ⟨U₂, V₂⟩ ⟨hball, hloss⟩
          set x := (splitFirstRowEquiv p n (Qu * U₂)).1
          set T := (splitFirstRowEquiv p n (Qu * U₂)).2
          set y := (splitFirstRowEquiv q n (Qv * V₂)).1
          set S := (splitFirstRowEquiv q n (Qv * V₂)).2
          have hdist_sq : frobeniusSq (U₂ - UStar2) + frobeniusSq (V₂ - VStar2) ≤ ρ ^ 2 := by
            have h1 : frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).1 - UStar) +
                frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).2 - VStar) ≤ ρ ^ 2 :=
              (Real.sqrt_le_left hρ_pos.le).mp hball
            rw [splitBothFirstColsEquiv_symm_apply] at h1
            simp only [UStar, VStar, splitFirstCol_sub, frobeniusSq_splitFirstCol] at h1
            linarith [vecNormSq_nonneg (u - e0 p), vecNormSq_nonneg (v - e0 q)]
          have hU₂_dist : Real.sqrt (frobeniusSq (U₂ - UStar2)) ≤ ρ :=
            Real.sqrt_le_iff.mpr ⟨hρ_pos.le, by linarith [frobeniusSq_nonneg (V₂ - VStar2)]⟩
          have hV₂_dist : Real.sqrt (frobeniusSq (V₂ - VStar2)) ≤ ρ :=
            Real.sqrt_le_iff.mpr ⟨hρ_pos.le, by linarith [frobeniusSq_nonneg (U₂ - UStar2)]⟩
          have hQuU_dist : Real.sqrt (frobeniusSq (Qu * U₂ - UStar2)) ≤ M_xy := by
            have h1 : Qu * U₂ - UStar2 = Qu * (U₂ - UStar2) + (Qu * UStar2 - UStar2) := by
              rw [Matrix.mul_sub]; abel
            rw [h1]
            have htri := sqrt_frobeniusSq_add_le (Qu * (U₂ - UStar2)) (Qu * UStar2 - UStar2)
            rw [frobeniusSq_orth_mul Qu hQu] at htri
            have hrot := frobeniusSq_householderMat_mul_sub_le hu_ne (by linarith) UStar2
            have hmul : 2 * Real.sqrt (vecNormSq (u - e0 p)) * Real.sqrt (frobeniusSq UStar2) ≤
                2 * ρ * R :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu_dist (by norm_num)) hUStar2_norm
                (Real.sqrt_nonneg _) (by positivity)
            simp only [M_xy]; linarith
          have hQvV_dist : Real.sqrt (frobeniusSq (Qv * V₂ - VStar2)) ≤ M_xy := by
            have h1 : Qv * V₂ - VStar2 = Qv * (V₂ - VStar2) + (Qv * VStar2 - VStar2) := by
              rw [Matrix.mul_sub]; abel
            rw [h1]
            have htri := sqrt_frobeniusSq_add_le (Qv * (V₂ - VStar2)) (Qv * VStar2 - VStar2)
            rw [frobeniusSq_orth_mul Qv hQv] at htri
            have hrot := frobeniusSq_householderMat_mul_sub_le hv_ne (by linarith) VStar2
            have hmul : 2 * Real.sqrt (vecNormSq (v - e0 q)) * Real.sqrt (frobeniusSq VStar2) ≤
                2 * ρ * R :=
              mul_le_mul (mul_le_mul_of_nonneg_left hv_dist (by norm_num)) hVStar2_norm
                (Real.sqrt_nonneg _) (by positivity)
            simp only [M_xy]; linarith
          have hxT_sq : vecNormSq x + frobeniusSq (T - TStar) ≤ M_xy ^ 2 := by
            have hrew : Qu * U₂ - UStar2 = (splitFirstRowEquiv p n).symm (x - 0, T - TStar) := by
              rw [← splitFirstRow_sub]
              congr 1; exact ((splitFirstRowEquiv p n).symm_apply_apply (Qu * U₂)).symm
            have h1 : frobeniusSq (Qu * U₂ - UStar2) ≤ M_xy ^ 2 :=
              (Real.sqrt_le_left hMxy_pos.le).mp hQuU_dist
            rwa [hrew, frobeniusSq_splitFirstRow, sub_zero] at h1
          have hyS_sq : vecNormSq y + frobeniusSq (S - SStar) ≤ M_xy ^ 2 := by
            have hrew : Qv * V₂ - VStar2 = (splitFirstRowEquiv q n).symm (y - 0, S - SStar) := by
              rw [← splitFirstRow_sub]
              congr 1; exact ((splitFirstRowEquiv q n).symm_apply_apply (Qv * V₂)).symm
            have h1 : frobeniusSq (Qv * V₂ - VStar2) ≤ M_xy ^ 2 :=
              (Real.sqrt_le_left hMxy_pos.le).mp hQvV_dist
            rwa [hrew, frobeniusSq_splitFirstRow, sub_zero] at h1
          have hx_norm : Real.sqrt (vecNormSq x) ≤ M_xy :=
            Real.sqrt_le_iff.mpr ⟨hMxy_pos.le, by linarith [frobeniusSq_nonneg (T - TStar)]⟩
          have hy_norm : Real.sqrt (vecNormSq y) ≤ M_xy :=
            Real.sqrt_le_iff.mpr ⟨hMxy_pos.le, by linarith [frobeniusSq_nonneg (S - SStar)]⟩
          have hTS_ball : (T, S) ∈ paramFrobBall (TStar, SStar) ρ' := by
            unfold paramFrobBall paramDist
            rw [Set.mem_ofPred_eq, Real.sqrt_le_left (by positivity)]
            have h1 : frobeniusSq (T - TStar) ≤ M_xy ^ 2 := by linarith [vecNormSq_nonneg x]
            have h2 : frobeniusSq (S - SStar) ≤ M_xy ^ 2 := by linarith [vecNormSq_nonneg y]
            have h3 : ρ' = 2 * M_xy := by simp only [ρ', M_xy]; ring
            have hMsq : 0 ≤ M_xy ^ 2 := sq_nonneg _
            rw [h3, mul_pow]
            linarith
          -- Use `indefSymLoss_zero_aligned`
          have haligned := indefSymLoss_zero_aligned u U₂ v V₂
          rw [splitBothFirstColsEquiv_symm_apply] at hloss
          change indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
            ((splitFirstColEquiv (p + 1) n).symm (u, U₂),
             (splitFirstColEquiv (q + 1) n).symm (v, V₂)) ≤ ε at hloss
          rw [haligned] at hloss
          have hxy_sq : vecNormSq (a • x - b • y) ≤ t ^ 2 := by
            linarith [sq_nonneg (a ^ 2 - b ^ 2),
              frobeniusSq_nonneg (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y),
              vecNormSq_nonneg (a • x - b • y)]
          have hblock_sq : frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) ≤ t ^ 2 := by
            linarith [sq_nonneg (a ^ 2 - b ^ 2), vecNormSq_nonneg (a • x - b • y)]
          have hxy_diff : Real.sqrt (vecNormSq (x - y)) ≤ (4 / 3 : ℝ) * (1 + M_xy) * t := by
            have hident : a • (x - y) = (a • x - b • y) + (b - a) • y := by
              ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
            have ha_mul : a * Real.sqrt (vecNormSq (x - y)) = Real.sqrt (vecNormSq (a • (x - y))) := by
              rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (by linarith)]
            have htri := sqrt_vecNormSq_add_le (a • x - b • y) ((b - a) • y)
            rw [← hident, ← ha_mul] at htri
            have h1 : Real.sqrt (vecNormSq (a • x - b • y)) ≤ t :=
              Real.sqrt_le_iff.mpr ⟨ht_pos.le, hxy_sq⟩
            have h2 : Real.sqrt (vecNormSq ((b - a) • y)) ≤ t * M_xy := by
              rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
              exact mul_le_mul hab_diff hy_norm (Real.sqrt_nonneg _) ht_pos.le
            have h3 : (3 / 4 : ℝ) * Real.sqrt (vecNormSq (x - y)) ≤ a * Real.sqrt (vecNormSq (x - y)) :=
              mul_le_mul_of_nonneg_right ha_ge (Real.sqrt_nonneg _)
            linarith
          have hrank1 : Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤ C₁ * t := by
            calc Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y))
                ≤ (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) :=
                  frobeniusSq_vecMulVec_sub_le x y
              _ ≤ (M_xy + M_xy) * ((4 / 3 : ℝ) * (1 + M_xy) * t) :=
                  mul_le_mul (add_le_add hx_norm hy_norm) hxy_diff (Real.sqrt_nonneg _) (by positivity)
              _ = C₁ * t := by simp only [C₁]; ring
          have hres_loss : indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) (T, S) ≤ C_t * ε := by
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
            calc frobeniusSq (Tᵀ * T - Sᵀ * S) = (Real.sqrt (frobeniusSq _)) ^ 2 :=
                  (Real.sq_sqrt (frobeniusSq_nonneg _)).symm
              _ ≤ ((1 + C₁) * t) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
              _ = C_t * ε := by simp only [C_t]; rw [mul_pow, ht_sq]
          have hy_sq : vecNormSq y ≤ M_xy ^ 2 := by linarith [frobeniusSq_nonneg (S - SStar)]
          exact ⟨⟨hy_sq, hxy_sq⟩, hTS_ball, hres_loss⟩
        have hxy_meas : MeasurableSet xySet := by
          have h1 : Continuous fun yx : (Fin n → ℝ) × (Fin n → ℝ) => vecNormSq yx.1 := by
            unfold vecNormSq; exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fst).pow 2
          have h2 : Continuous fun yx : (Fin n → ℝ) × (Fin n → ℝ) => vecNormSq (a • yx.2 - b • yx.1) := by
            unfold vecNormSq
            exact continuous_finsetSum _ fun j _ =>
              (((continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
                (continuous_const.mul ((continuous_apply j).comp continuous_fst))).pow 2)
          exact ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).measurableSet
        have hxy_vol : (volume.prod volume) xySet ≤
            ENNReal.ofReal ((M_xy ^ n * unitBallVolReal n) * (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) := by
          rw [Measure.prod_apply hxy_meas]
          have hy_meas : MeasurableSet {y : Fin n → ℝ | vecNormSq y ≤ M_xy ^ 2} := by
            have hcont : Continuous (vecNormSq (q := n)) := by
              unfold vecNormSq; exact continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
            exact (isClosed_le hcont continuous_const).measurableSet
          calc ∫⁻ y, volume (Prod.mk y ⁻¹' xySet)
              ≤ ∫⁻ y, Set.indicator {y : Fin n → ℝ | vecNormSq y ≤ M_xy ^ 2}
                  (fun _ => ENNReal.ofReal (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) y := by
                refine lintegral_mono fun y => ?_
                by_cases hy : vecNormSq y ≤ M_xy ^ 2
                · have hy' : y ∈ {y : Fin n → ℝ | vecNormSq y ≤ M_xy ^ 2} := hy
                  simp only [Set.indicator_of_mem hy']
                  have heq : Prod.mk y ⁻¹' xySet = {x : Fin n → ℝ | vecNormSq (a • x - b • y) ≤ t ^ 2} := by
                    ext x; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
                  rw [heq, volume_vecNormSq_shifted_le n (by linarith) ht_pos.le]
                  apply ENNReal.ofReal_le_ofReal
                  refine mul_le_mul_of_nonneg_right ?_ (unitBallVolReal_pos n).le
                  exact pow_le_pow_left₀ (by positivity) (by
                    rw [div_le_iff₀ (by linarith : 0 < a)]
                    have hmul := mul_le_mul_of_nonneg_left ha_ge
                      (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) * t)
                    linarith) n
                · have hy' : y ∉ {y : Fin n → ℝ | vecNormSq y ≤ M_xy ^ 2} := hy
                  simp only [Set.indicator_of_notMem hy']
                  have hemp : Prod.mk y ⁻¹' xySet = ∅ := by
                    ext x; exact ⟨fun h => hy h.1, False.elim⟩
                  rw [hemp, measure_empty]
            _ = ENNReal.ofReal (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n) *
                  volume {y : Fin n → ℝ | vecNormSq y ≤ M_xy ^ 2} :=
                lintegral_indicator_const hy_meas _
            _ = ENNReal.ofReal ((M_xy ^ n * unitBallVolReal n) * (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) := by
                have hnn : 0 ≤ ((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n :=
                  mul_nonneg (by positivity) (unitBallVolReal_pos n).le
                rw [volume_vecNormSq_le n hMxy_pos.le, ← ENNReal.ofReal_mul hnn, mul_comm]
        calc paramVolume (p + 1) (q + 1) n (Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball))
            ≤ paramVolume (p + 1) (q + 1) n (eQ ⁻¹' (eRow ⁻¹' (eXYTS ⁻¹' (xySet ×ˢ tsSet)))) :=
              measure_mono hsub
          _ = ((volume.prod volume).prod (paramVolume p q n)) (xySet ×ˢ tsSet) := by
              rw [hmpQ.measure_preimage_equiv, hmp_row.measure_preimage_equiv,
                hmp_XYTS.measure_preimage_equiv]
          _ = (volume.prod volume) xySet * paramVolume p q n tsSet := Measure.prod_prod _ _
          _ ≤ _ := by gcongr
      · simp only [Set.indicator_of_notMem hadm]
        have hemp : Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball) = ∅ := by
          ext ⟨U₂, V₂⟩
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hball, hloss⟩
          apply hadm
          have hdist_sq : vecNormSq (u - e0 p) + frobeniusSq (U₂ - UStar2) +
              (vecNormSq (v - e0 q) + frobeniusSq (V₂ - VStar2)) ≤ ρ ^ 2 := by
            have h1 : frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).1 - UStar) +
                frobeniusSq ((eSplit.symm ((u, v), (U₂, V₂))).2 - VStar) ≤ ρ ^ 2 :=
              (Real.sqrt_le_left hρ_pos.le).mp hball
            rw [splitBothFirstColsEquiv_symm_apply] at h1
            simp only [UStar, VStar, splitFirstCol_sub, frobeniusSq_splitFirstCol] at h1
            exact h1
          have h00_le : (vecNormSq u - vecNormSq v) ^ 2 ≤ t ^ 2 := by
            have h00 : (indefSymMap ((splitFirstColEquiv (p + 1) n).symm (u, U₂))
                ((splitFirstColEquiv (q + 1) n).symm (v, V₂)) - 0) 0 0 =
                vecNormSq u - vecNormSq v := by
              simp [indefSymMap, splitFirstColEquiv_symm_apply, Matrix.mul_apply, vecNormSq, sq]
            rw [splitBothFirstColsEquiv_symm_apply] at hloss
            have h1 := sq_entry_le_frobeniusSq (indefSymMap ((splitFirstColEquiv (p + 1) n).symm (u, U₂))
              ((splitFirstColEquiv (q + 1) n).symm (v, V₂)) - 0) 0 0
            rw [h00] at h1
            exact h1.trans (ht_sq ▸ hloss)
          have habs : |vecNormSq u - vecNormSq v| ≤ t := by
            rw [← Real.sqrt_sq_eq_abs]
            exact (Real.sqrt_le_sqrt h00_le).trans_eq (Real.sqrt_sq ht_pos.le)
          rw [abs_le] at habs
          refine ⟨by linarith [frobeniusSq_nonneg (U₂ - UStar2), vecNormSq_nonneg (v - e0 q),
              frobeniusSq_nonneg (V₂ - VStar2)],
            by linarith [vecNormSq_nonneg (u - e0 p), frobeniusSq_nonneg (U₂ - UStar2),
              frobeniusSq_nonneg (V₂ - VStar2)],
            by linarith, by linarith⟩
        rw [hemp, measure_empty]
    -- Outer integral over `admUV`
    have hadm_vol : (volume.prod volume) admUV ≤
        ENNReal.ofReal ((ρ ^ (p + 1) * unitBallVolReal (p + 1)) * (2 * cSh2 * t)) := by
      rw [Measure.prod_apply hadm_meas]
      have hu_meas : MeasurableSet {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2} := by
        have hcont : Continuous fun u : Fin (p + 1) → ℝ => vecNormSq (u - e0 p) := by
          unfold vecNormSq; exact continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).sub continuous_const).pow 2
        exact (isClosed_le hcont continuous_const).measurableSet
      have hu_vol : volume {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2} =
          ENNReal.ofReal (ρ ^ (p + 1) * unitBallVolReal (p + 1)) := by
        have hpre : {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2} =
            (fun u : Fin (p + 1) → ℝ => u + (-e0 p)) ⁻¹' {z | vecNormSq z ≤ ρ ^ 2} := by
          ext u; simp [sub_eq_add_neg]
        rw [hpre, measure_preimage_add_right, volume_vecNormSq_le (p + 1) hρ_pos.le]
      calc ∫⁻ u, volume (Prod.mk u ⁻¹' admUV)
          ≤ ∫⁻ u, Set.indicator {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2}
              (fun _ => ENNReal.ofReal (2 * cSh2 * t)) u := by
            refine lintegral_mono fun u => ?_
            by_cases hu : vecNormSq (u - e0 p) ≤ ρ ^ 2
            · have hu' : u ∈ {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2} := hu
              simp only [Set.indicator_of_mem hu']
              have hsub : Prod.mk u ⁻¹' admUV ⊆
                  {v : Fin (q + 1) → ℝ | vecNormSq u - t ≤ vecNormSq v ∧
                    vecNormSq v ≤ vecNormSq u + t} := fun v hv => ⟨hv.2.2.1, hv.2.2.2⟩
              have hu_dist : Real.sqrt (vecNormSq (u - e0 p)) ≤ ρ :=
                Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hu⟩
              have ha_bnd := abs_sqrt_vecNormSq_sub_le u (e0 p)
              rw [vecNormSq_e0, Real.sqrt_one, abs_le] at ha_bnd
              have ha_lo : 3 / 4 ≤ Real.sqrt (vecNormSq u) := by linarith
              have ha_hi : Real.sqrt (vecNormSq u) ≤ 5 / 4 := by linarith
              have hu2_lo : 9 / 16 ≤ vecNormSq u := by
                have := pow_le_pow_left₀ (by norm_num) ha_lo 2
                rw [Real.sq_sqrt (vecNormSq_nonneg u)] at this; norm_num at this; exact this
              have hu2_hi : vecNormSq u ≤ 25 / 16 := by
                have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha_hi 2
                rw [Real.sq_sqrt (vecNormSq_nonneg u)] at this; norm_num at this; exact this
              have hbd := (hSh (vecNormSq u - t) (vecNormSq u + t)
                (by linarith) (by linarith) (by linarith)).2
              exact (measure_mono hsub).trans (hbd.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl)))
            · have hu' : u ∉ {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2} := hu
              simp only [Set.indicator_of_notMem hu']
              have hemp : Prod.mk u ⁻¹' admUV = ∅ := by
                ext v; exact ⟨fun h => hu h.1, False.elim⟩
              rw [hemp, measure_empty]
        _ = ENNReal.ofReal (2 * cSh2 * t) *
              volume {u : Fin (p + 1) → ℝ | vecNormSq (u - e0 p) ≤ ρ ^ 2} :=
            lintegral_indicator_const hu_meas _
        _ = ENNReal.ofReal ((ρ ^ (p + 1) * unitBallVolReal (p + 1)) * (2 * cSh2 * t)) := by
            rw [hu_vol, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    calc ∫⁻ uv, paramVolume (p + 1) (q + 1) n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball))
        ≤ ∫⁻ uv, Set.indicator admUV
            (fun _ => ENNReal.ofReal ((M_xy ^ n * unitBallVolReal n) *
                (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) *
              paramVolume p q n
                {w' ∈ paramFrobBall (TStar, SStar) ρ' |
                  indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε}) uv :=
          lintegral_mono hfib
      _ = (ENNReal.ofReal ((M_xy ^ n * unitBallVolReal n) *
              (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) ρ' |
                indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε}) *
            (volume.prod volume) admUV := lintegral_indicator_const hadm_meas _
      _ ≤ (ENNReal.ofReal ((M_xy ^ n * unitBallVolReal n) *
              (((4 / 3 : ℝ) * t) ^ n * unitBallVolReal n)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) ρ' |
                indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε}) *
            ENNReal.ofReal ((ρ ^ (p + 1) * unitBallVolReal (p + 1)) * (2 * cSh2 * t)) := by gcongr
      _ = ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) ρ' |
                indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε} := by
          have hnn : 0 ≤ (ρ ^ (p + 1) * unitBallVolReal (p + 1)) * (2 * cSh2 * t) :=
            mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) (unitBallVolReal_pos _).le) (by positivity)
          conv_lhs => rw [mul_comm (ENNReal.ofReal _ * _), ← mul_assoc, ← ENNReal.ofReal_mul hnn]
          congr 2; simp only [C_u, M_xy]; rw [mul_pow, mul_pow, ← ht_pow]; ring

private lemma iso_lower_admVol_ge (p q : ℕ) {h d : ℝ}
    (hh_pos : 0 < h) (hh_le8 : h ≤ 1 / 8) (hd_pos : 0 < d) (hd_le_h : d ≤ h) (hd_le8 : d ≤ 1 / 8)
    (hadm_meas : MeasurableSet {uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) |
      |uv.1 0 - 1| ≤ h ∧
      vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
      vecNormSq (fun i : Fin q => uv.2 i.succ) ≤ h ^ 2 ∧
      0 ≤ uv.2 0 ∧
      vecNormSq uv.1 - d ≤ vecNormSq uv.2 ∧ vecNormSq uv.2 ≤ vecNormSq uv.1 + d}) :
    ENNReal.ofReal ((2 * h * (h ^ p * unitBallVolReal p)) *
        ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d))) ≤
      (volume.prod volume) {uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) |
        |uv.1 0 - 1| ≤ h ∧
        vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
        vecNormSq (fun i : Fin q => uv.2 i.succ) ≤ h ^ 2 ∧
        0 ≤ uv.2 0 ∧
        vecNormSq uv.1 - d ≤ vecNormSq uv.2 ∧ vecNormSq uv.2 ≤ vecNormSq uv.1 + d} := by
  let admUV : Set ((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) :=
    {uv | |uv.1 0 - 1| ≤ h ∧
          vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
          vecNormSq (fun i : Fin q => uv.2 i.succ) ≤ h ^ 2 ∧
          0 ≤ uv.2 0 ∧
          vecNormSq uv.1 - d ≤ vecNormSq uv.2 ∧ vecNormSq uv.2 ≤ vecNormSq uv.1 + d}
  rw [Measure.prod_apply hadm_meas]
  let uSet : Set (Fin (p + 1) → ℝ) :=
    {u | |u 0 - 1| ≤ h ∧ vecNormSq (fun i : Fin p => u i.succ) ≤ h ^ 2}
  have hu_meas : MeasurableSet uSet := by
    have h1 : Continuous fun u : Fin (p + 1) → ℝ => |u 0 - 1| :=
      continuous_abs.comp ((continuous_apply 0).sub continuous_const)
    have h2 : Continuous fun u : Fin (p + 1) → ℝ => vecNormSq (fun i : Fin p => u i.succ) := by
      unfold vecNormSq; exact continuous_finsetSum _ fun i _ => (continuous_apply i.succ).pow 2
    exact ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).measurableSet
  have hu_vol : volume uSet = ENNReal.ofReal (2 * h * (h ^ p * unitBallVolReal p)) := by
    let eU := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
    have hmpU := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
    have hpre : uSet = eU ⁻¹' (Set.Icc (1 - h) (1 + h) ×ˢ {u' : Fin p → ℝ | vecNormSq u' ≤ h ^ 2}) := by
      ext u
      change (|u 0 - 1| ≤ h ∧ vecNormSq (fun i : Fin p => u i.succ) ≤ h ^ 2) ↔
        ((1 - h ≤ u 0 ∧ u 0 ≤ 1 + h) ∧ vecNormSq (fun i : Fin p => u i.succ) ≤ h ^ 2)
      rw [abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by constructor <;> linarith, h2⟩
    rw [hpre, hmpU.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      volume_vecNormSq_le p hh_pos.le, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  calc ENNReal.ofReal ((2 * h * (h ^ p * unitBallVolReal p)) *
          ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d)))
      = ENNReal.ofReal ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d)) * volume uSet := by
        have hnn : 0 ≤ (h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d) :=
          mul_nonneg (mul_nonneg (pow_nonneg hh_pos.le q) (unitBallVolReal_pos q).le) (by positivity)
        rw [hu_vol, ← ENNReal.ofReal_mul hnn, mul_comm]
    _ = ∫⁻ u, Set.indicator uSet
          (fun _ => ENNReal.ofReal ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d))) u :=
        (lintegral_indicator_const hu_meas _).symm
    _ ≤ ∫⁻ u, volume (Prod.mk u ⁻¹' admUV) := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ uSet
        · simp only [Set.indicator_of_mem hu]
          rcases hu with ⟨hu0_diff, huperp⟩
          let eV := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
          have hmpV := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
          have hmeas_u : MeasurableSet (eV.symm ⁻¹' (Prod.mk u ⁻¹' admUV)) :=
            eV.symm.measurable (hadm_meas.preimage (measurable_const.prodMk measurable_id))
          rw [← hmpV.symm.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_u]
          have hv_meas : MeasurableSet {v' : Fin q → ℝ | vecNormSq v' ≤ h ^ 2} := by
            have hcont : Continuous (vecNormSq (q := q)) := by
              unfold vecNormSq; exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
            exact (isClosed_le hcont continuous_const).measurableSet
          calc ENNReal.ofReal ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d))
              = ENNReal.ofReal ((2 / 3 : ℝ) * d) * volume {v' : Fin q → ℝ | vecNormSq v' ≤ h ^ 2} := by
                rw [volume_vecNormSq_le q hh_pos.le, ← ENNReal.ofReal_mul (by positivity), mul_comm]
            _ = ∫⁻ v', Set.indicator {v' : Fin q → ℝ | vecNormSq v' ≤ h ^ 2}
                  (fun _ => ENNReal.ofReal ((2 / 3 : ℝ) * d)) v' :=
                (lintegral_indicator_const hv_meas _).symm
            _ ≤ ∫⁻ v', volume ((fun v₀ => (v₀, v')) ⁻¹' (eV.symm ⁻¹' (Prod.mk u ⁻¹' admUV))) := by
                refine lintegral_mono fun v' => ?_
                by_cases hv' : vecNormSq v' ≤ h ^ 2
                · have hv'' : v' ∈ {v' : Fin q → ℝ | vecNormSq v' ≤ h ^ 2} := hv'
                  simp only [Set.indicator_of_mem hv'']
                  set w := vecNormSq u - vecNormSq v'
                  have hu2_lo : 1 - 2 * h ≤ vecNormSq u := by
                    have : vecNormSq u = (u 0) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
                      simp [vecNormSq, Fin.sum_univ_succ]
                    rw [this]; have h1 : 1 - h ≤ u 0 := by linarith [(abs_le.mp hu0_diff).1]
                    nlinarith only [h1, vecNormSq_nonneg (fun i : Fin p => u i.succ), hh_le8, hh_pos]
                  have hu2_hi : vecNormSq u ≤ 1 + 2 * h + 2 * h ^ 2 := by
                    have : vecNormSq u = (u 0) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
                      simp [vecNormSq, Fin.sum_univ_succ]
                    rw [this]
                    have hlo : 1 - h ≤ u 0 := by linarith [(abs_le.mp hu0_diff).1]
                    have hhi : u 0 ≤ 1 + h := by linarith [(abs_le.mp hu0_diff).2]
                    nlinarith only [hlo, hhi, huperp, hh_le8, hh_pos]
                  have hw_lo : 1 / 4 ≤ w - d := by
                    nlinarith only [hu2_lo, hv', hh_le8, hd_le_h, hh_pos]
                  have hw_hi : w + d ≤ 9 / 4 := by
                    nlinarith only [hu2_hi, vecNormSq_nonneg v', hh_le8, hd_le8, hh_pos]
                  have hsub_Icc : Set.Icc (Real.sqrt (w - d)) (Real.sqrt (w + d)) ⊆
                      (fun v₀ => (v₀, v')) ⁻¹' (eV.symm ⁻¹' (Prod.mk u ⁻¹' admUV)) := by
                    intro v₀ ⟨hlo, hhi⟩
                    have hv₀_nn : 0 ≤ v₀ := (Real.sqrt_nonneg _).trans hlo
                    have hsq_lo : w - d ≤ v₀ ^ 2 := by
                      calc w - d = (Real.sqrt (w - d)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
                        _ ≤ v₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
                    have hsq_hi : v₀ ^ 2 ≤ w + d := by
                      calc v₀ ^ 2 ≤ (Real.sqrt (w + d)) ^ 2 := pow_le_pow_left₀ hv₀_nn hhi 2
                        _ = w + d := Real.sq_sqrt (by linarith)
                    have heV : eV.symm (v₀, v') = Fin.cons v₀ v' := by
                      ext i
                      refine Fin.cases ?_ (fun i' => ?_) i
                      · change Fin.insertNth (α := fun _ => ℝ) 0 v₀ v' 0 = v₀
                        exact Fin.insertNth_apply_same (α := fun _ : Fin (q + 1) => ℝ) 0 v₀ v'
                      · change Fin.insertNth (α := fun _ => ℝ) 0 v₀ v' (Fin.succAbove 0 i') = v' i'
                        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (q + 1) => ℝ) 0 v₀ v' i'
                    have hnorm : vecNormSq (eV.symm (v₀, v')) = v₀ ^ 2 + vecNormSq v' := by
                      rw [heV]; simp only [vecNormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
                    refine ⟨hu0_diff, huperp, ?_, ?_, by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
                    · change vecNormSq (fun i : Fin q => eV.symm (v₀, v') i.succ) ≤ h ^ 2
                      rw [heV]; exact hv'
                    · change 0 ≤ eV.symm (v₀, v') 0
                      rw [heV]; exact hv₀_nn
                  have hlen : (2 / 3 : ℝ) * d ≤ Real.sqrt (w + d) - Real.sqrt (w - d) := by
                    have hs1 : Real.sqrt (w + d) ≤ 3 / 2 := by
                      rw [Real.sqrt_le_left (by norm_num)]; linarith
                    have hs2 : Real.sqrt (w - d) ≤ 3 / 2 := by
                      rw [Real.sqrt_le_left (by norm_num)]; linarith
                    have hs_pos : 0 < Real.sqrt (w + d) + Real.sqrt (w - d) := by
                      have : 0 < Real.sqrt (w + d) := Real.sqrt_pos.mpr (by linarith)
                      linarith [Real.sqrt_nonneg (w - d)]
                    have hdiff : (Real.sqrt (w + d) - Real.sqrt (w - d)) *
                        (Real.sqrt (w + d) + Real.sqrt (w - d)) = 2 * d := by
                      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith),
                        Real.sq_sqrt (by linarith)]; ring
                    nlinarith only [hs1, hs2, hs_pos, hdiff, hd_pos]
                  calc ENNReal.ofReal ((2 / 3 : ℝ) * d)
                      ≤ ENNReal.ofReal (Real.sqrt (w + d) - Real.sqrt (w - d)) :=
                        ENNReal.ofReal_le_ofReal hlen
                    _ = volume (Set.Icc (Real.sqrt (w - d)) (Real.sqrt (w + d))) :=
                        Real.volume_Icc.symm
                    _ ≤ volume ((fun v₀ => (v₀, v')) ⁻¹' (eV.symm ⁻¹' (Prod.mk u ⁻¹' admUV))) :=
                        measure_mono hsub_Icc
                · have hv'' : v' ∉ {v' : Fin q → ℝ | vecNormSq v' ≤ h ^ 2} := hv'
                  rw [Set.indicator_of_notMem hv'']; exact bot_le
        · rw [Set.indicator_of_notMem hu]; exact bot_le

private lemma local_isotropic_pivot_lower {p q n : ℕ}
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv (q + 1) n).symm (e0 q, (splitFirstRowEquiv q n).symm (0, SStar))
    let R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
    let h := ρ / (32 * (1 + R))
    ∃ c_l c_t ε_l : ℝ, 0 < c_l ∧ 0 < c_t ∧ 0 < ε_l ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_l →
        ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) h |
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ c_t * ε} ≤
        paramVolume (p + 1) (q + 1) (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ |
            indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := by
  intro UStar VStar R h
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (frobeniusSq TStar + frobeniusSq SStar)]
  have hT_le_R : Real.sqrt (frobeniusSq TStar) ≤ R :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (frobeniusSq_nonneg SStar))).trans
      (by simp only [R]; linarith)
  have hS_le_R : Real.sqrt (frobeniusSq SStar) ≤ R :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (frobeniusSq_nonneg TStar))).trans
      (by simp only [R]; linarith)
  have hh_pos : 0 < h := div_pos hρ_pos (by linarith)
  have hh_le8 : h ≤ 1 / 8 := by
    have h1 : (64 : ℝ) ≤ 32 * (1 + R) := by linarith
    have h2 : h ≤ ρ / 64 := div_le_div_of_nonneg_left hρ_pos.le (by norm_num) h1
    linarith
  set UStar2 := (splitFirstRowEquiv p n).symm (0, TStar)
  set VStar2 := (splitFirstRowEquiv q n).symm (0, SStar)
  have hUStar2_norm : Real.sqrt (frobeniusSq UStar2) ≤ R := by
    simpa [UStar2, frobeniusSq_splitFirstRow] using hT_le_R
  have hVStar2_norm : Real.sqrt (frobeniusSq VStar2) ≤ R := by
    simpa [VStar2, frobeniusSq_splitFirstRow] using hS_le_R
  have hmp_split := measurePreserving_splitBothFirstCols (p + 1) (q + 1) n
  let eSplit := splitBothFirstColsEquiv (p + 1) (q + 1) n
  have hS_meas : ∀ ε : ℝ, MeasurableSet
      {w ∈ paramFrobBall (UStar, VStar) ρ |
        indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} := fun ε =>
    (measurableSet_paramFrobBall (UStar, VStar) ρ).inter
      (measurableSet_le (measurable_indefSymLoss 0) measurable_const)
  let eRow : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
      (((Fin n → ℝ) × Matrix (Fin p) (Fin n) ℝ) ×
       ((Fin n → ℝ) × Matrix (Fin q) (Fin n) ℝ)) :=
    (splitFirstRowEquiv p n).prodCongr (splitFirstRowEquiv q n)
  let eXYTS := prodFourSwapME (Fin n → ℝ) (Matrix (Fin p) (Fin n) ℝ)
    (Fin n → ℝ) (Matrix (Fin q) (Fin n) ℝ)
  have hmp_row : MeasurePreserving eRow
      (paramVolume (p + 1) (q + 1) n)
      ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n))) :=
    (measurePreserving_splitFirstRow p n).prod (measurePreserving_splitFirstRow q n)
  have hmp_XYTS : MeasurePreserving eXYTS
      ((volume.prod (matrixVolume p n)).prod (volume.prod (matrixVolume q n)))
      ((volume.prod volume).prod (paramVolume p q n)) :=
    measurePreserving_prodFourSwap volume (matrixVolume p n) volume (matrixVolume q n)
  · -- PART 2: Local Isotropic Lower Bound
    let c_l : ℝ := (2 * h * (h ^ p * unitBallVolReal p)) *
        ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * (1 / 4))) *
        ((h ^ n * unitBallVolReal n) * ((1 / 8 : ℝ) ^ n * unitBallVolReal n))
    have hcl_pos : 0 < c_l := by
      have hp1 := unitBallVolReal_pos p
      have hq1 := unitBallVolReal_pos q
      have hn1 := unitBallVolReal_pos n
      positivity
    let ε_l : ℝ := (4 * h) ^ 2
    have hεl_pos : 0 < ε_l := sq_pos_of_pos (by positivity)
    refine ⟨c_l, 1 / 16, ε_l, hcl_pos, by norm_num, hεl_pos, fun ε hε hlt => ?_⟩
    set t := Real.sqrt ε
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hε
    have ht_sq : t ^ 2 = ε := Real.sq_sqrt hε.le
    set d := t / 4
    have hd_pos : 0 < d := by positivity
    have hd_le_h : d ≤ h := by
      have ht_le : t ≤ 4 * h := by rw [Real.sqrt_le_left (by positivity)]; exact hlt.le
      simp only [d]; linarith
    have hd_le8 : d ≤ 1 / 8 := hd_le_h.trans hh_le8
    have ht_pow : t * t ^ n = ε ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      simp only [t]
      rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    set Sball := {w ∈ paramFrobBall (UStar, VStar) ρ |
      indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε}
    rw [← hmp_split.symm.measure_preimage_equiv Sball,
      Measure.prod_apply (eSplit.symm.measurable (hS_meas ε))]
    let admUV : Set ((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) :=
      {uv | |uv.1 0 - 1| ≤ h ∧
            vecNormSq (fun i : Fin p => uv.1 i.succ) ≤ h ^ 2 ∧
            vecNormSq (fun i : Fin q => uv.2 i.succ) ≤ h ^ 2 ∧
            0 ≤ uv.2 0 ∧
            vecNormSq uv.1 - d ≤ vecNormSq uv.2 ∧ vecNormSq uv.2 ≤ vecNormSq uv.1 + d}
    have hadm_meas : MeasurableSet admUV := by
      have h1 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => |uv.1 0 - 1| :=
        continuous_abs.comp (((continuous_apply 0).comp continuous_fst).sub continuous_const)
      have h2 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) =>
          vecNormSq (fun i : Fin p => uv.1 i.succ) := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i.succ).comp continuous_fst).pow 2
      have h3 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) =>
          vecNormSq (fun i : Fin q => uv.2 i.succ) := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i.succ).comp continuous_snd).pow 2
      have h4 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => uv.2 0 :=
        (continuous_apply 0).comp continuous_snd
      have h5 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq uv.1 := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2
      have h6 : Continuous fun uv : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) => vecNormSq uv.2 := by
        unfold vecNormSq; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
      exact ((isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        ((isClosed_le h3 continuous_const).inter ((isClosed_le continuous_const h4).inter
          ((isClosed_le (h5.sub continuous_const) h6).inter
            (isClosed_le h6 (h5.add continuous_const))))))).measurableSet
    have hfib : ∀ uv ∈ admUV,
        ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) h |
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ (1 / 16) * ε} ≤
          paramVolume (p + 1) (q + 1) n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball)) := by
      rintro ⟨u, v⟩ ⟨hu0_diff, huperp, hvperp, hv0_nn, hsh_lo, hsh_hi⟩
      set a := Real.sqrt (vecNormSq u)
      set b := Real.sqrt (vecNormSq v)
      have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
      have hb2 : b ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
      have hu0_lo : 7 / 8 ≤ u 0 := by linarith [(abs_le.mp hu0_diff).1, hh_le8]
      have hu0_hi : u 0 ≤ 9 / 8 := by linarith [(abs_le.mp hu0_diff).2, hh_le8]
      have hu_dist : Real.sqrt (vecNormSq (u - e0 p)) ≤ 2 * h := by
        have h1 : vecNormSq (u - e0 p) = (u 0 - 1) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
          simp [vecNormSq, Fin.sum_univ_succ, e0_apply]
        rw [h1, Real.sqrt_le_left (by positivity)]
        have hsq : (u 0 - 1) ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu0_diff 2
        nlinarith only [hsq, huperp, hh_pos]
      have ha_ge : 7 / 8 ≤ a := by
        have h1 := abs_apply_le_sqrt_vecNormSq u 0; rw [abs_of_pos (by linarith)] at h1; linarith
      have ha_le : a ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : vecNormSq u = (u 0) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
          simp [vecNormSq, Fin.sum_univ_succ]
        rw [this]; nlinarith only [hu0_lo, hu0_hi, huperp, hh_le8, hh_pos]
      have hv0_sq : (v 0) ^ 2 = vecNormSq v - vecNormSq (fun i : Fin q => v i.succ) := by
        simp only [vecNormSq, Fin.sum_univ_succ]; ring
      have hu2_lo : 1 - 2 * h ≤ vecNormSq u := by
        have : vecNormSq u = (u 0) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
          simp [vecNormSq, Fin.sum_univ_succ]
        rw [this]
        have h1 : 1 - h ≤ u 0 := by linarith [(abs_le.mp hu0_diff).1]
        nlinarith only [h1, vecNormSq_nonneg (fun i : Fin p => u i.succ), hh_le8, hh_pos]
      have hu2_hi : vecNormSq u ≤ 1 + 2 * h + 2 * h ^ 2 := by
        have : vecNormSq u = (u 0) ^ 2 + vecNormSq (fun i : Fin p => u i.succ) := by
          simp [vecNormSq, Fin.sum_univ_succ]
        rw [this]
        have h1 : u 0 ≤ 1 + h := by linarith [(abs_le.mp hu0_diff).2]
        nlinarith only [h1, hu0_lo, huperp, hh_pos]
      have hv0_lo : 1 / 2 ≤ v 0 := by
        have h1 : 1 / 4 ≤ (v 0) ^ 2 := by
          nlinarith only [hv0_sq, hvperp, hsh_lo, hu2_lo, hh_le8, hd_le_h, hh_pos]
        nlinarith only [h1, hv0_nn]
      have hv0_diff : |v 0 - 1| ≤ 4 * h := by
        have h1 : |(v 0) ^ 2 - 1| ≤ 3 * h + 2 * h ^ 2 := by
          rw [abs_le]; constructor <;>
            nlinarith only [hv0_sq, hvperp, hsh_lo, hsh_hi, hu2_lo, hu2_hi,
              vecNormSq_nonneg (fun i : Fin q => v i.succ), hd_le_h, hh_le8, hh_pos]
        have hfac : |(v 0) ^ 2 - 1| = |v 0 - 1| * (v 0 + 1) := by
          have hv1 : 0 < v 0 + 1 := by linarith
          rw [show (v 0) ^ 2 - 1 = (v 0 - 1) * (v 0 + 1) by ring, abs_mul, abs_of_pos hv1]
        nlinarith only [h1, hfac, hv0_lo, abs_nonneg (v 0 - 1), hh_le8, hh_pos]
      have hv_dist : Real.sqrt (vecNormSq (v - e0 q)) ≤ 5 * h := by
        have h1 : vecNormSq (v - e0 q) = (v 0 - 1) ^ 2 + vecNormSq (fun i : Fin q => v i.succ) := by
          simp [vecNormSq, Fin.sum_univ_succ, e0_apply]
        rw [h1, Real.sqrt_le_left (by positivity)]
        have hsq : (v 0 - 1) ^ 2 ≤ 16 * h ^ 2 := by
          rw [← sq_abs]
          calc |v 0 - 1| ^ 2 ≤ (4 * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv0_diff 2
            _ = 16 * h ^ 2 := by ring
        nlinarith only [hsq, hvperp, hh_pos]
      have hb_ge : 1 / 2 ≤ b := by
        have h1 := abs_apply_le_sqrt_vecNormSq v 0; rw [abs_of_pos (by linarith)] at h1; linarith
      have hb_le : b ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith only [hu2_hi, hsh_hi, hh_le8, hd_le8, hh_pos]
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu0_lo; norm_num at hu0_lo
      have hv_ne : v ≠ 0 := fun h0 => by rw [h0] at hv0_lo; norm_num at hv0_lo
      have hab_diff : |b - a| ≤ d := by
        have hsq : |b ^ 2 - a ^ 2| ≤ d := by rw [hb2, ha2, abs_le]; constructor <;> linarith
        have hfac : |b ^ 2 - a ^ 2| = |b - a| * (b + a) := by
          have hba : 0 < b + a := by linarith
          rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_of_pos hba]
        have h1 : 1 ≤ b + a := by linarith
        nlinarith only [hsq, hfac, h1, abs_nonneg (b - a)]
      set Qu := householderMat u
      set Qv := householderMat v
      have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
      have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v
      have hQuQt : Qu * Quᵀ = 1 := householderMat_mul_transpose_self u
      have hQvQt : Qv * Qvᵀ = 1 := householderMat_mul_transpose_self v
      let xySet : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        {yx | vecNormSq yx.1 ≤ h ^ 2 ∧ vecNormSq (a • yx.2 - b • yx.1) ≤ d ^ 2}
      let tsSet : Set (Matrix (Fin p) (Fin n) ℝ × Matrix (Fin q) (Fin n) ℝ) :=
        {w' ∈ paramFrobBall (TStar, SStar) h |
          indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ (1 / 16) * ε}
      let eQ : (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) ≃ᵐ
          (Matrix (Fin (p + 1)) (Fin n) ℝ × Matrix (Fin (q + 1)) (Fin n) ℝ) := {
        toFun := fun UV => (Qu * UV.1, Qv * UV.2)
        invFun := fun UV => (Quᵀ * UV.1, Qvᵀ * UV.2)
        left_inv := fun UV => by simp [← Matrix.mul_assoc, hQu, hQv]
        right_inv := fun UV => by simp [← Matrix.mul_assoc, hQuQt, hQvQt]
        measurable_toFun := by
          have hm1 : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
            rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
          have hm2 : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂) := by
            rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
          exact hm1.prodMap hm2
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
      have hmpQ : MeasurePreserving eQ (paramVolume (p + 1) (q + 1) n) (paramVolume (p + 1) (q + 1) n) := by
        have h1 : MeasurePreserving (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂)
            (matrixVolume (p + 1) n) (matrixVolume (p + 1) n) := by
          have hm : Measurable (fun U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ => Qu * U₂) := by
            rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
          refine ⟨hm, by ext s hs; rw [Measure.map_apply hm hs, matrixVolume_preimage_orth_left Qu hQu]⟩
        have h2 : MeasurePreserving (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂)
            (matrixVolume (q + 1) n) (matrixVolume (q + 1) n) := by
          have hm : Measurable (fun V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ => Qv * V₂) := by
            rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
            exact Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
          refine ⟨hm, by ext s hs; rw [Measure.map_apply hm hs, matrixVolume_preimage_orth_left Qv hQv]⟩
        exact h1.prod h2
      have hsub : eQ ⁻¹' (eRow ⁻¹' (eXYTS ⁻¹' (xySet ×ˢ tsSet))) ⊆
          Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball) := by
        rintro ⟨U₂, V₂⟩ ⟨⟨hy_sq, hxy_sq⟩, hTS_ball, hTS_loss⟩
        set x := (splitFirstRowEquiv p n (Qu * U₂)).1
        set T := (splitFirstRowEquiv p n (Qu * U₂)).2
        set y := (splitFirstRowEquiv q n (Qv * V₂)).1
        set S := (splitFirstRowEquiv q n (Qv * V₂)).2
        change vecNormSq y ≤ h ^ 2 at hy_sq
        change vecNormSq (a • x - b • y) ≤ d ^ 2 at hxy_sq
        change (T, S) ∈ paramFrobBall (TStar, SStar) h at hTS_ball
        change indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) (T, S) ≤ (1 / 16) * ε at hTS_loss
        have hy_norm : Real.sqrt (vecNormSq y) ≤ h := Real.sqrt_le_iff.mpr ⟨hh_pos.le, hy_sq⟩
        have hT_dist : Real.sqrt (frobeniusSq (T - TStar)) ≤ h :=
          (Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg (S - SStar)])).trans hTS_ball
        have hS_dist : Real.sqrt (frobeniusSq (S - SStar)) ≤ h :=
          (Real.sqrt_le_sqrt (by linarith [frobeniusSq_nonneg (T - TStar)])).trans hTS_ball
        have hx_norm : Real.sqrt (vecNormSq x) ≤ 3 * h := by
          have h1 : a • x = (a • x - b • y) + b • y := by abel
          have h2 : a * Real.sqrt (vecNormSq x) = Real.sqrt (vecNormSq (a • x)) := by
            rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (by linarith)]
          have htri := sqrt_vecNormSq_add_le (a • x - b • y) (b • y)
          rw [← h1, ← h2] at htri
          have h3 : Real.sqrt (vecNormSq (a • x - b • y)) ≤ d := Real.sqrt_le_iff.mpr ⟨hd_pos.le, hxy_sq⟩
          have h4 : Real.sqrt (vecNormSq (b • y)) ≤ (3 / 2 : ℝ) * h := by
            rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq (by linarith)]
            exact mul_le_mul hb_le hy_norm (Real.sqrt_nonneg _) (by norm_num)
          nlinarith only [htri, h3, h4, Real.sqrt_nonneg (vecNormSq x), ha_ge, hd_le_h]
        have hU₂_dist : Real.sqrt (frobeniusSq (U₂ - UStar2)) ≤ (4 + 4 * R) * h := by
          have hQu_diff : Real.sqrt (frobeniusSq (Qu * U₂ - UStar2)) ≤ 4 * h := by
            have hrew : Qu * U₂ - UStar2 = (splitFirstRowEquiv p n).symm (x - 0, T - TStar) := by
              rw [← splitFirstRow_sub]; congr 1
              exact ((splitFirstRowEquiv p n).symm_apply_apply (Qu * U₂)).symm
            rw [hrew, frobeniusSq_splitFirstRow, sub_zero]
            have hsq : vecNormSq x + frobeniusSq (T - TStar) ≤
                (Real.sqrt (vecNormSq x) + Real.sqrt (frobeniusSq (T - TStar))) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (frobeniusSq_nonneg _)]
              have hcross : 0 ≤ 2 * Real.sqrt (vecNormSq x) *
                  Real.sqrt (frobeniusSq (T - TStar)) := by positivity
              linarith
            calc Real.sqrt (vecNormSq x + frobeniusSq (T - TStar))
                ≤ Real.sqrt (vecNormSq x) + Real.sqrt (frobeniusSq (T - TStar)) :=
                  (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
              _ ≤ 3 * h + h := add_le_add hx_norm hT_dist
              _ = 4 * h := by ring
          have h1 : U₂ - UStar2 = Quᵀ * ((Qu * U₂ - UStar2) - (Qu * UStar2 - UStar2)) := by
            simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hQu, Matrix.one_mul]; abel
          have hQuT_orth : (Quᵀ)ᵀ * Quᵀ = 1 := by simpa using hQuQt
          rw [h1, frobeniusSq_orth_mul Quᵀ hQuT_orth]
          have htri := sqrt_frobeniusSq_sub_le (Qu * U₂ - UStar2) (Qu * UStar2 - UStar2)
          have hrot := frobeniusSq_householderMat_mul_sub_le hu_ne (by linarith) UStar2
          have hmul : 2 * Real.sqrt (vecNormSq (u - e0 p)) * Real.sqrt (frobeniusSq UStar2) ≤ 4 * R * h := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hu_dist (by norm_num : (0 : ℝ) ≤ 2)) hUStar2_norm
              (Real.sqrt_nonneg _) (by positivity)
            linarith
          linarith
        have hV₂_dist : Real.sqrt (frobeniusSq (V₂ - VStar2)) ≤ (2 + 10 * R) * h := by
          have hQv_diff : Real.sqrt (frobeniusSq (Qv * V₂ - VStar2)) ≤ 2 * h := by
            have hrew : Qv * V₂ - VStar2 = (splitFirstRowEquiv q n).symm (y - 0, S - SStar) := by
              rw [← splitFirstRow_sub]; congr 1
              exact ((splitFirstRowEquiv q n).symm_apply_apply (Qv * V₂)).symm
            rw [hrew, frobeniusSq_splitFirstRow, sub_zero]
            have hsq : vecNormSq y + frobeniusSq (S - SStar) ≤
                (Real.sqrt (vecNormSq y) + Real.sqrt (frobeniusSq (S - SStar))) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (frobeniusSq_nonneg _)]
              have hcross : 0 ≤ 2 * Real.sqrt (vecNormSq y) *
                  Real.sqrt (frobeniusSq (S - SStar)) := by positivity
              linarith
            calc Real.sqrt (vecNormSq y + frobeniusSq (S - SStar))
                ≤ Real.sqrt (vecNormSq y) + Real.sqrt (frobeniusSq (S - SStar)) :=
                  (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
              _ ≤ h + h := add_le_add hy_norm hS_dist
              _ = 2 * h := by ring
          have h1 : V₂ - VStar2 = Qvᵀ * ((Qv * V₂ - VStar2) - (Qv * VStar2 - VStar2)) := by
            simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hQv, Matrix.one_mul]; abel
          have hQvT_orth : (Qvᵀ)ᵀ * Qvᵀ = 1 := by simpa using hQvQt
          rw [h1, frobeniusSq_orth_mul Qvᵀ hQvT_orth]
          have htri := sqrt_frobeniusSq_sub_le (Qv * V₂ - VStar2) (Qv * VStar2 - VStar2)
          have hrot := frobeniusSq_householderMat_mul_sub_le hv_ne hv0_nn VStar2
          have hmul : 2 * Real.sqrt (vecNormSq (v - e0 q)) * Real.sqrt (frobeniusSq VStar2) ≤ 10 * R * h := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hv_dist (by norm_num : (0 : ℝ) ≤ 2)) hVStar2_norm
              (Real.sqrt_nonneg _) (by positivity)
            linarith
          linarith
        refine ⟨?_, ?_⟩
        · unfold paramFrobBall paramDist
          rw [Set.mem_ofPred_eq, splitBothFirstColsEquiv_symm_apply]
          simp only [UStar, VStar, splitFirstCol_sub, frobeniusSq_splitFirstCol]
          have hsum_le : vecNormSq (u - e0 p) + frobeniusSq (U₂ - UStar2) +
              (vecNormSq (v - e0 q) + frobeniusSq (V₂ - VStar2)) ≤
              (2 * h + (4 + 4 * R) * h + 5 * h + (2 + 10 * R) * h) ^ 2 := by
            have h1 : vecNormSq (u - e0 p) ≤ (2 * h) ^ 2 := (Real.sqrt_le_left (by positivity)).mp hu_dist
            have h2 : frobeniusSq (U₂ - UStar2) ≤ ((4 + 4 * R) * h) ^ 2 :=
              (Real.sqrt_le_left (by positivity)).mp hU₂_dist
            have h3 : vecNormSq (v - e0 q) ≤ (5 * h) ^ 2 := (Real.sqrt_le_left (by positivity)).mp hv_dist
            have h4 : frobeniusSq (V₂ - VStar2) ≤ ((2 + 10 * R) * h) ^ 2 :=
              (Real.sqrt_le_left (by positivity)).mp hV₂_dist
            nlinarith only [h1, h2, h3, h4, hh_pos, hR1]
          calc Real.sqrt (vecNormSq (u - e0 p) + frobeniusSq (U₂ - UStar2) +
                (vecNormSq (v - e0 q) + frobeniusSq (V₂ - VStar2)))
              ≤ 2 * h + (4 + 4 * R) * h + 5 * h + (2 + 10 * R) * h :=
                (Real.sqrt_le_left (by positivity)).mpr hsum_le
            _ = (13 + 14 * R) * h := by ring
            _ ≤ ρ := by
                simp only [h]
                rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 32 * (1 + R))]
                nlinarith only [hρ_pos, hR1]
        · have haligned := indefSymLoss_zero_aligned u U₂ v V₂
          rw [splitBothFirstColsEquiv_symm_apply]
          change indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
            ((splitFirstColEquiv (p + 1) n).symm (u, U₂),
             (splitFirstColEquiv (q + 1) n).symm (v, V₂)) ≤ ε
          rw [haligned]
          have hxy_diff : Real.sqrt (vecNormSq (x - y)) ≤ 2 * d := by
            have hident : a • (x - y) = (a • x - b • y) + (b - a) • y := by
              ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
            have ha_mul : a * Real.sqrt (vecNormSq (x - y)) = Real.sqrt (vecNormSq (a • (x - y))) := by
              rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (by linarith)]
            have htri := sqrt_vecNormSq_add_le (a • x - b • y) ((b - a) • y)
            rw [← hident, ← ha_mul] at htri
            have h1 : Real.sqrt (vecNormSq (a • x - b • y)) ≤ d := Real.sqrt_le_iff.mpr ⟨hd_pos.le, hxy_sq⟩
            have h2 : Real.sqrt (vecNormSq ((b - a) • y)) ≤ d * h := by
              rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
              exact mul_le_mul hab_diff hy_norm (Real.sqrt_nonneg _) hd_pos.le
            nlinarith only [htri, h1, h2, Real.sqrt_nonneg (vecNormSq (x - y)), ha_ge, hh_le8, hd_pos]
          have hrank1 : Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤ d := by
            calc Real.sqrt (frobeniusSq (Matrix.vecMulVec x x - Matrix.vecMulVec y y))
                ≤ (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) :=
                  frobeniusSq_vecMulVec_sub_le x y
              _ ≤ (3 * h + h) * (2 * d) :=
                  mul_le_mul (add_le_add hx_norm hy_norm) hxy_diff (Real.sqrt_nonneg _) (by positivity)
              _ = 8 * h * d := by ring
              _ ≤ 1 * d := mul_le_mul_of_nonneg_right (by linarith [hh_le8]) hd_pos.le
              _ = d := one_mul d
          have hblock_sq : frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) ≤
              4 * d ^ 2 := by
            have hdecomp : Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y =
                (Tᵀ * T - Sᵀ * S) + (Matrix.vecMulVec x x - Matrix.vecMulVec y y) := by abel
            have hTS_n : Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S)) ≤ d := by
              have h1 : frobeniusSq (Tᵀ * T - Sᵀ * S) ≤ d ^ 2 := by
                unfold indefSymLoss indefSymMap at hTS_loss
                rw [sub_zero] at hTS_loss
                have : d ^ 2 = (1 / 16 : ℝ) * ε := by simp only [d]; rw [div_pow, ht_sq]; ring
                linarith
              exact Real.sqrt_le_iff.mpr ⟨hd_pos.le, h1⟩
            have hsum : Real.sqrt (frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y)) ≤
                2 * d := by
              rw [hdecomp]
              linarith [sqrt_frobeniusSq_add_le (Tᵀ * T - Sᵀ * S)
                (Matrix.vecMulVec x x - Matrix.vecMulVec y y)]
            calc frobeniusSq _ = (Real.sqrt (frobeniusSq _)) ^ 2 := (Real.sq_sqrt (frobeniusSq_nonneg _)).symm
              _ ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
              _ = 4 * d ^ 2 := by ring
          have ha2b2_sq : (a ^ 2 - b ^ 2) ^ 2 ≤ d ^ 2 := by
            have habs : |a ^ 2 - b ^ 2| ≤ d := by rw [ha2, hb2, abs_le]; constructor <;> linarith
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hd2 : d ^ 2 = ε / 16 := by simp only [d]; rw [div_pow, ht_sq]; ring
          change (a ^ 2 - b ^ 2) ^ 2 + 2 * vecNormSq (a • x - b • y) +
            frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) ≤ ε
          linarith
      have hxy_meas : MeasurableSet xySet := by
        have h1 : Continuous fun yx : (Fin n → ℝ) × (Fin n → ℝ) => vecNormSq yx.1 := by
          unfold vecNormSq; exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fst).pow 2
        have h2 : Continuous fun yx : (Fin n → ℝ) × (Fin n → ℝ) => vecNormSq (a • yx.2 - b • yx.1) := by
          unfold vecNormSq
          exact continuous_finsetSum _ fun j _ =>
            (((continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
              (continuous_const.mul ((continuous_apply j).comp continuous_fst))).pow 2)
        exact ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).measurableSet
      have hxy_vol : ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n)) ≤
          (volume.prod volume) xySet := by
        rw [Measure.prod_apply hxy_meas]
        have hy_meas : MeasurableSet {y : Fin n → ℝ | vecNormSq y ≤ h ^ 2} := by
          have hcont : Continuous (vecNormSq (q := n)) := by
            unfold vecNormSq; exact continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
          exact (isClosed_le hcont continuous_const).measurableSet
        calc ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n))
            = ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n) *
                volume {y : Fin n → ℝ | vecNormSq y ≤ h ^ 2} := by
              have hnn : 0 ≤ (d / 2) ^ n * unitBallVolReal n :=
                mul_nonneg (by positivity) (unitBallVolReal_pos n).le
              rw [volume_vecNormSq_le n hh_pos.le, ← ENNReal.ofReal_mul hnn, mul_comm]
          _ = ∫⁻ y, Set.indicator {y : Fin n → ℝ | vecNormSq y ≤ h ^ 2}
                (fun _ => ENNReal.ofReal ((d / 2) ^ n * unitBallVolReal n)) y :=
              (lintegral_indicator_const hy_meas _).symm
          _ ≤ ∫⁻ y, volume (Prod.mk y ⁻¹' xySet) := by
              refine lintegral_mono fun y => ?_
              by_cases hy : vecNormSq y ≤ h ^ 2
              · have hy' : y ∈ {y : Fin n → ℝ | vecNormSq y ≤ h ^ 2} := hy
                simp only [Set.indicator_of_mem hy']
                have heq : Prod.mk y ⁻¹' xySet = {x : Fin n → ℝ | vecNormSq (a • x - b • y) ≤ d ^ 2} := by
                  ext x; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
                rw [heq, volume_vecNormSq_shifted_le n (by linarith) hd_pos.le]
                apply ENNReal.ofReal_le_ofReal
                refine mul_le_mul_of_nonneg_right ?_ (unitBallVolReal_pos n).le
                exact pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_left hd_pos.le (by linarith) (by linarith)) n
              · have hy' : y ∉ {y : Fin n → ℝ | vecNormSq y ≤ h ^ 2} := hy
                rw [Set.indicator_of_notMem hy']; exact bot_le
      calc ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n)) *
              paramVolume p q n tsSet
          ≤ (volume.prod volume) xySet * paramVolume p q n tsSet := by gcongr
        _ = ((volume.prod volume).prod (paramVolume p q n)) (xySet ×ˢ tsSet) := (Measure.prod_prod _ _).symm
        _ = paramVolume (p + 1) (q + 1) n (eQ ⁻¹' (eRow ⁻¹' (eXYTS ⁻¹' (xySet ×ˢ tsSet)))) := by
            rw [hmpQ.measure_preimage_equiv, hmp_row.measure_preimage_equiv,
              hmp_XYTS.measure_preimage_equiv]
        _ ≤ paramVolume (p + 1) (q + 1) n (Prod.mk (u, v) ⁻¹' (eSplit.symm ⁻¹' Sball)) :=
            measure_mono hsub
    -- Lower bound `(volume.prod volume) admUV`
    have hadm_vol : ENNReal.ofReal ((2 * h * (h ^ p * unitBallVolReal p)) *
        ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d))) ≤ (volume.prod volume) admUV :=
      iso_lower_admVol_ge p q hh_pos hh_le8 hd_pos hd_le_h hd_le8 hadm_meas
    calc ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) h |
                indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ (1 / 16) * ε}
        = (ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) h |
                indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ (1 / 16) * ε}) *
          ENNReal.ofReal ((2 * h * (h ^ p * unitBallVolReal p)) *
            ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d))) := by
          have hnn : 0 ≤ (2 * h * (h ^ p * unitBallVolReal p)) *
              ((h ^ q * unitBallVolReal q) * ((2 / 3 : ℝ) * d)) :=
            mul_nonneg
              (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hh_pos.le p) (unitBallVolReal_pos p).le))
              (mul_nonneg (mul_nonneg (pow_nonneg hh_pos.le q) (unitBallVolReal_pos q).le) (by positivity))
          conv_rhs => rw [mul_comm (ENNReal.ofReal _ * _), ← mul_assoc, ← ENNReal.ofReal_mul hnn]
          congr 2; rw [← ht_pow]; simp only [c_l, d]
          rw [show t / 4 / 2 = (1 / 8 : ℝ) * t by ring, mul_pow]; ring
      _ ≤ (ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n)) *
            paramVolume p q n
              {w' ∈ paramFrobBall (TStar, SStar) h |
                indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ (1 / 16) * ε}) *
          (volume.prod volume) admUV := by gcongr
      _ = ∫⁻ uv, Set.indicator admUV
            (fun _ => ENNReal.ofReal ((h ^ n * unitBallVolReal n) * ((d / 2) ^ n * unitBallVolReal n)) *
              paramVolume p q n
                {w' ∈ paramFrobBall (TStar, SStar) h |
                  indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ (1 / 16) * ε}) uv :=
          (lintegral_indicator_const hadm_meas _).symm
      _ ≤ ∫⁻ uv, paramVolume (p + 1) (q + 1) n (Prod.mk uv ⁻¹' (eSplit.symm ⁻¹' Sball)) := by
          refine lintegral_mono fun uv => ?_
          by_cases hm : uv ∈ admUV
          · rw [Set.indicator_of_mem hm]; exact hfib uv hm
          · rw [Set.indicator_of_notMem hm]; exact bot_le

/-- Two-sided Frobenius-ball volume recursion for a canonical isotropic pivot (`M₀ = 0`) at
`W_* = ((e₀; (0; T_*)), (e₀; (0; S_*)))`. Uses two near-identity Householder rotations with
NO radial blow-up! -/
theorem local_isotropic_pivot_ball {p q n : ℕ}
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv (q + 1) n).symm (e0 q, (splitFirstRowEquiv q n).symm (0, SStar))
    let R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
    let h := ρ / (32 * (1 + R))
    let ρ' := 2 * (1 + 2 * R) * ρ
    (∃ C_u C_t ε_u : ℝ, 0 < C_u ∧ 0 < C_t ∧ 0 < ε_u ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_u →
        paramVolume (p + 1) (q + 1) (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ |
            indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε} ≤
        ENNReal.ofReal (C_u * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) ρ' |
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ C_t * ε}) ∧
    (∃ c_l c_t ε_l : ℝ, 0 < c_l ∧ 0 < c_t ∧ 0 < ε_l ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_l →
        ENNReal.ofReal (c_l * ε ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          paramVolume p q n
            {w' ∈ paramFrobBall (TStar, SStar) h |
              indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ) w' ≤ c_t * ε} ≤
        paramVolume (p + 1) (q + 1) (n + 1)
          {w ∈ paramFrobBall (UStar, VStar) ρ |
            indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) w ≤ ε}) :=
  ⟨local_isotropic_pivot_upper TStar SStar hρ_pos hρ4,
   local_isotropic_pivot_lower TStar SStar hρ_pos hρ4⟩

/-- Small-ball scaling transfer across a canonical isotropic pivot (`M₀ = 0`). -/
theorem local_isotropic_pivot_scaling {p q n : ℕ}
    (TStar : Matrix (Fin p) (Fin n) ℝ) (SStar : Matrix (Fin q) (Fin n) ℝ)
    {lam_res : ℝ} {m_res : ℕ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hRes : ∀ ρ_r : ℝ, 0 < ρ_r → ρ_r < ρ₁ →
      HasVolumeScaling (paramVolume p q n)
        (indefSymLoss (0 : Matrix (Fin n) (Fin n) ℝ))
        (paramFrobBall (TStar, SStar) ρ_r) lam_res m_res) :
    let UStar := (splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, TStar))
    let VStar := (splitFirstColEquiv (q + 1) n).symm (e0 q, (splitFirstRowEquiv q n).symm (0, SStar))
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume (p + 1) (q + 1) (n + 1))
        (indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
        (paramFrobBall (UStar, VStar) ρ) ((((n + 1 : ℕ) : ℝ) / 2) + lam_res) m_res := by
  intro UStar VStar
  set R := 1 + Real.sqrt (frobeniusSq TStar + frobeniusSq SStar)
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg (frobeniusSq TStar + frobeniusSq SStar)]
  let ρ₀ := min (1 / 4) (ρ₁ / (2 * (1 + 2 * R)))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (div_pos hρ₁ (by linarith))
  refine ⟨ρ₀, hρ₀_pos, fun ρ hρ hρ_lt => ?_⟩
  have hρ4 : ρ ≤ 1 / 4 := (lt_of_lt_of_le hρ_lt (min_le_left _ _)).le
  have hρ'_lt : 2 * (1 + 2 * R) * ρ < ρ₁ := by
    have h1 : ρ < ρ₁ / (2 * (1 + 2 * R)) := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    exact (lt_div_iff₀' (by linarith)).mp h1
  have hh_lt : ρ / (32 * (1 + R)) < ρ₁ := by
    have h1 : ρ / (32 * (1 + R)) < 2 * (1 + 2 * R) * ρ := by
      have hden : (1 : ℝ) < 32 * (1 + R) := by linarith
      have : ρ / (32 * (1 + R)) < ρ := div_lt_self hρ hden
      nlinarith
    exact h1.trans hρ'_lt
  obtain ⟨⟨C_u, C_t, ε_u, hCu, hCt, hεu, hUp⟩, ⟨c_l, c_t, ε_l, hcl, hct, hεl, hLow⟩⟩ :=
    local_isotropic_pivot_ball TStar SStar hρ hρ4
  exact hasVolumeScaling_of_pivot_recursion hcl hct hCu hCt hεl hεu hLow hUp
    (hRes _ (div_pos hρ (by linarith)) hh_lt) (hRes _ (mul_pos (by linarith) hρ) hρ'_lt)

end IndefiniteSymmetricRlct
