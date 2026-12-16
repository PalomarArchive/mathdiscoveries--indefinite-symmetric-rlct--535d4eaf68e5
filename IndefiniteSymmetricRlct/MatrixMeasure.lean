/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.ShellAndRadial
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Measure-Theoretic Primitives for `matrixVolume` and `paramVolume`

Provides general `[Fintype]` measure-preserving equivalences and linear-map Jacobian formulas for
entrywise Lebesgue measure on matrices and parameter pairs:
- Transpose (`Equiv.piComm`), row/column permutations, sign flips, translations, and scalings.
- Left and right multiplication by invertible matrices (`|det A|⁻¹ ^ n`, `|det G|⁻¹ ^ m`),
  including orthogonal matrices (`|det Q| = 1`) and `O(p, q)` stacked transformations
  on `Fin p ⊕ Fin q`.
- Measure-preserving first-row and first-column splittings (`splitFirstRowEquiv`,
  `splitFirstColEquiv`) for Fubini/Tonelli peeling.
- Exact cube volume `paramVolume p q N (paramBox p q N R) = (2R)^{(p+q)N}`.
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory Set
open scoped Matrix ENNReal NNReal

/-! ### 1. Basic `matrixVolume` and `paramVolume` properties -/

lemma matrixVolume_apply (m n : ℕ) (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n s = volume (Matrix.of ⁻¹' s) :=
  (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).map_apply s

lemma measurePreserving_matrixOfEquiv (m n : ℕ) :
    MeasurePreserving (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ)
      volume (matrixVolume m n) :=
  ⟨(Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable, rfl⟩

lemma measurePreserving_matrixOfEquiv_symm (m n : ℕ) :
    MeasurePreserving (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).symm
      (matrixVolume m n) volume :=
  (measurePreserving_matrixOfEquiv m n).symm

instance sigmaFinite_matrixVolume (m n : ℕ) : SigmaFinite (matrixVolume m n) := by
  let e := Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ
  let S := (volume : Measure (Fin m → Fin n → ℝ)).toFiniteSpanningSetsIn
  refine ⟨⟨{
    set := fun k => e '' S.set k
    set_mem := fun _ => trivial
    finite := fun k => by
      rw [matrixVolume_apply]
      have hpre : Matrix.of ⁻¹' (e '' S.set k) = S.set k := by
        ext x
        simp [e, Matrix.coe_ofMeasurableEquiv]
      rw [hpre]
      exact S.finite k
    spanning := by
      rw [← Set.image_iUnion, S.spanning, Set.image_univ_of_surjective e.surjective]
  }⟩⟩

lemma matrixVolume_univ_zero_rows (n : ℕ) :
    matrixVolume 0 n Set.univ = 1 := by
  rw [matrixVolume_apply, Set.preimage_univ]
  change (Measure.pi fun _ : Fin 0 => (volume : Measure (Fin n → ℝ))) Set.univ = 1
  rw [Measure.pi_univ]
  simp

lemma matrixVolume_univ_zero_cols (m : ℕ) :
    matrixVolume m 0 Set.univ = 1 := by
  rw [matrixVolume_apply, Set.preimage_univ]
  change (Measure.pi fun _ : Fin m =>
    (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = 1
  rw [Measure.pi_univ]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Measure.pi_univ]
  simp

lemma paramVolume_apply_prod (p q N : ℕ) (s : Set (Matrix (Fin p) (Fin N) ℝ))
    (t : Set (Matrix (Fin q) (Fin N) ℝ)) :
    paramVolume p q N (s ×ˢ t) = matrixVolume p N s * matrixVolume q N t :=
  Measure.prod_prod s t

lemma measurePreserving_paramVolume_swap (p q N : ℕ) :
    MeasurePreserving (Prod.swap :
      Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ →
      Matrix (Fin q) (Fin N) ℝ × Matrix (Fin p) (Fin N) ℝ)
      (paramVolume p q N) (paramVolume q p N) :=
  Measure.measurePreserving_swap

/-- For `q = 0`, `U ↦ (U, 0)` is measure-preserving from `matrixVolume p N` to `paramVolume p 0 N`. -/
lemma measurePreserving_pairZero (p N : ℕ) :
    MeasurePreserving (fun U : Matrix (Fin p) (Fin N) ℝ =>
      (U, (0 : Matrix (Fin 0) (Fin N) ℝ)))
      (matrixVolume p N) (paramVolume p 0 N) := by
  classical
  have hmeas : Measurable (fun U : Matrix (Fin p) (Fin N) ℝ =>
      (U, (0 : Matrix (Fin 0) (Fin N) ℝ))) :=
    measurable_id.prodMk measurable_const
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, paramVolume, Measure.prod_apply hs]
  have h0 : ∀ U : Matrix (Fin p) (Fin N) ℝ,
      matrixVolume 0 N (Prod.mk U ⁻¹' s) =
        if (U, (0 : Matrix (Fin 0) (Fin N) ℝ)) ∈ s then 1 else 0 := by
    intro U
    split_ifs with h
    · have huniv : Prod.mk U ⁻¹' s = Set.univ := by
        ext V
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hV : V = 0 := Subsingleton.elim V 0
        rwa [hV]
      rw [huniv, matrixVolume_univ_zero_rows]
    · have hemp : Prod.mk U ⁻¹' s = ∅ := by
        ext V
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        have hV : V = 0 := Subsingleton.elim V 0
        rwa [hV]
      rw [hemp, measure_empty]
  simp_rw [h0]
  have hfun : (fun U : Matrix (Fin p) (Fin N) ℝ =>
      if (U, (0 : Matrix (Fin 0) (Fin N) ℝ)) ∈ s then (1 : ℝ≥0∞) else 0) =
      Set.indicator ((fun U : Matrix (Fin p) (Fin N) ℝ =>
        (U, (0 : Matrix (Fin 0) (Fin N) ℝ))) ⁻¹' s) 1 := by
    ext U
    by_cases h : (U, (0 : Matrix (Fin 0) (Fin N) ℝ)) ∈ s <;> simp [Set.indicator, h]
  rw [hfun, lintegral_indicator_one (hmeas hs)]

/-! ### 2. General `[Fintype]` `piComm` and linear-map scaling -/

/-- `Equiv.piComm` as a `MeasurableEquiv` on `ι → κ → ℝ`. -/
def piCommME (ι κ : Type*) : (ι → κ → ℝ) ≃ᵐ (κ → ι → ℝ) where
  toFun f j i := f i j
  invFun g i j := g j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply i).comp (measurable_pi_apply j)

@[simp] lemma piCommME_apply {ι κ : Type*} (f : ι → κ → ℝ) (j : κ) (i : ι) :
    piCommME ι κ f j i = f i j := rfl

@[simp] lemma piCommME_symm_apply {ι κ : Type*} (g : κ → ι → ℝ) (i : ι) (j : κ) :
    (piCommME ι κ).symm g i j = g j i := rfl

/-- Currying `(ι × κ → ℝ) ≃ᵐ (ι → κ → ℝ)`. -/
def piCurryME (ι κ : Type*) : (ι × κ → ℝ) ≃ᵐ (ι → κ → ℝ) where
  toFun f i j := f (i, j)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurable_pi_apply (i, j)
  measurable_invFun := Measurable.of_eval fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

lemma volume_preserving_piCurry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (piCurryME ι κ) volume volume := by
  refine ⟨(piCurryME ι κ).measurable, ?_⟩
  change Measure.map (piCurryME ι κ) (Measure.pi fun _ : ι × κ => (volume : Measure ℝ)) =
    Measure.pi fun _ : ι => Measure.pi fun _ : κ => (volume : Measure ℝ)
  refine (Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => (volume : Measure ℝ).toFiniteSpanningSetsIn)
    fun s hs => ?_).symm
  have ht : ∀ i : ι, ∃ t : κ → Set ℝ, (∀ j, MeasurableSet (t j)) ∧ s i = Set.univ.pi t := by
    intro i
    rcases hs i with ⟨t, ht_meas, ht_eq⟩
    exact ⟨t, fun j => ht_meas j trivial, ht_eq.symm⟩
  choose t ht_meas ht_eq using ht
  have hs_eq : Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi (t i) := by
    ext g; simp [ht_eq]
  have hpre : (piCurryME ι κ) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun p : ι × κ => t p.1 p.2 := by
    ext f
    simp only [Set.mem_preimage, hs_eq, Set.mem_univ_pi, piCurryME, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Prod.forall]
  rw [(piCurryME ι κ).map_apply, hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ht_eq i, Measure.pi_pi]

lemma volume_preserving_piComm (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (piCommME ι κ) volume volume := by
  have h1 : MeasurePreserving (piCurryME ι κ).symm volume volume :=
    (volume_preserving_piCurry ι κ).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : κ × ι => ℝ) (Equiv.prodComm ι κ)) volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : κ × ι => (volume : Measure ℝ))
      (Equiv.prodComm ι κ)
  have h3 : MeasurePreserving (piCurryME κ ι) volume volume :=
    volume_preserving_piCurry κ ι
  have hcomp : (piCurryME κ ι : (κ × ι → ℝ) → (κ → ι → ℝ)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : κ × ι => ℝ) (Equiv.prodComm ι κ)) ∘
      (piCurryME ι κ).symm = piCommME ι κ := by
    funext f j i
    simp [piCurryME, piCommME, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hcomp]
  exact h3.comp (h2.comp h1)

lemma sigmaFinite_smul_of_ne_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    SigmaFinite (c • μ) := by
  let S := μ.toFiniteSpanningSetsIn
  refine ⟨⟨{
    set := S.set
    set_mem := fun _ => trivial
    finite := fun k => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (S.finite k)
    spanning := S.spanning
  }⟩⟩

lemma pi_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Measure.pi (fun _ : ι => c • μ) = (c ^ Fintype.card ι) • Measure.pi (fun _ : ι => μ) := by
  have : SigmaFinite (c • μ) := sigmaFinite_smul_of_ne_top μ hc
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- Left multiplication by an invertible `ι × ι` matrix `A` on `ι → κ → ℝ` rescales Lebesgue
measure by `|det A|⁻¹ ^ card κ` on preimages. -/
lemma volume_preimage_leftMul_pi {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) (s : Set (ι → κ → ℝ)) :
    volume ((fun (X : ι → κ → ℝ) => Matrix.of.symm (A * Matrix.of X)) ⁻¹' s) =
      ENNReal.ofReal (|A.det|⁻¹ ^ Fintype.card κ) * volume s := by
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by
    rwa [LinearMap.det_toLin']
  have hmap1 : Measure.map (Matrix.toLin' A) (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal |A.det⁻¹| • (volume : Measure (ι → ℝ)) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, LinearMap.det_toLin']
  have : SigmaFinite (Measure.map (Matrix.toLin' A) (volume : Measure (ι → ℝ))) := by
    rw [hmap1]
    exact sigmaFinite_smul_of_ne_top volume ENNReal.ofReal_ne_top
  let e := piCommME ι κ
  have hmp : MeasurePreserving e volume volume := volume_preserving_piComm ι κ
  let g : (κ → ι → ℝ) → (κ → ι → ℝ) := fun Y j => (Matrix.toLin' A) (Y j)
  have hmap_g : Measure.map g (volume : Measure (κ → ι → ℝ)) =
      (ENNReal.ofReal |A.det⁻¹| ^ Fintype.card κ) • (volume : Measure (κ → ι → ℝ)) := by
    have h1 : Measure.pi (fun _ : κ => Measure.map (Matrix.toLin' A) (volume : Measure (ι → ℝ))) =
        Measure.map g (Measure.pi fun _ : κ => (volume : Measure (ι → ℝ))) :=
      (Measure.pi_map_pi (μ := fun _ : κ => (volume : Measure (ι → ℝ)))
        (f := fun _ : κ => (Matrix.toLin' A : (ι → ℝ) → (ι → ℝ)))
        (fun _ => (Matrix.toLin' A).continuous_of_finiteDimensional.measurable.aemeasurable)).symm
    change Measure.map g (Measure.pi fun _ : κ => (volume : Measure (ι → ℝ))) = _
    rw [← h1]
    simp_rw [hmap1]
    exact pi_smul_const (volume : Measure (ι → ℝ)) ENNReal.ofReal_ne_top
  have hconj : ∀ X : ι → κ → ℝ,
      e (Matrix.of.symm (A * Matrix.of X)) = g (e X) := by
    intro X
    funext j i
    simp [e, g, Matrix.toLin'_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  let gME : (κ → ι → ℝ) ≃ᵐ (κ → ι → ℝ) :=
    (ContinuousLinearEquiv.piCongrRight fun _ : κ =>
      ((Matrix.toLin' A).equivOfDetNeZero hdet).toContinuousLinearEquiv).toHomeomorph.toMeasurableEquiv
  have hg_eq : (gME : (κ → ι → ℝ) → (κ → ι → ℝ)) = g := rfl
  have hpre : (fun X : ι → κ → ℝ => Matrix.of.symm (A * Matrix.of X)) ⁻¹' s =
      e ⁻¹' (gME ⁻¹' (e.symm ⁻¹' s)) := by
    ext X
    simp only [Set.mem_preimage, hg_eq, ← hconj, e.symm_apply_apply]
  rw [hpre, hmp.measure_preimage_equiv]
  have hmap_apply : volume (gME ⁻¹' (e.symm ⁻¹' s)) =
      Measure.map gME volume (e.symm ⁻¹' s) :=
    (gME.map_apply _).symm
  rw [hmap_apply, hg_eq, hmap_g, Measure.smul_apply, smul_eq_mul,
    hmp.symm.measure_preimage_equiv]
  congr 1
  rw [← ENNReal.ofReal_pow (abs_nonneg _), abs_inv]

lemma matrixVolume_preimage_transpose (m n : ℕ) (s : Set (Matrix (Fin n) (Fin m) ℝ)) :
    matrixVolume m n (Matrix.transpose ⁻¹' s) = matrixVolume n m s := by
  rw [matrixVolume_apply, matrixVolume_apply]
  have hmp := volume_preserving_piComm (Fin m) (Fin n)
  have hpre : Matrix.of ⁻¹' (Matrix.transpose ⁻¹' s) =
      (piCommME (Fin m) (Fin n)) ⁻¹' (Matrix.of ⁻¹' s) := rfl
  rw [hpre]
  exact hmp.measure_preimage_equiv (Matrix.of ⁻¹' s)

lemma matrixVolume_preimage_mul_left {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.det ≠ 0) (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X => A * X) ⁻¹' s) =
      ENNReal.ofReal (|A.det|⁻¹ ^ n) * matrixVolume m n s := by
  rw [matrixVolume_apply, matrixVolume_apply]
  have hpre : Matrix.of ⁻¹' ((fun X : Matrix (Fin m) (Fin n) ℝ => A * X) ⁻¹' s) =
      (fun X : Fin m → Fin n → ℝ => Matrix.of.symm (A * Matrix.of X)) ⁻¹' (Matrix.of ⁻¹' s) := rfl
  rw [hpre]
  simpa [Fintype.card_fin] using
    volume_preimage_leftMul_pi (κ := Fin n) A hA (Matrix.of ⁻¹' s)

lemma matrixVolume_preimage_mul_right {m n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.det ≠ 0) (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X => X * G) ⁻¹' s) =
      ENNReal.ofReal (|G.det|⁻¹ ^ m) * matrixVolume m n s := by
  have hGt : Gᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hpre : (fun X : Matrix (Fin m) (Fin n) ℝ => X * G) ⁻¹' s =
      Matrix.transpose ⁻¹' ((fun Y : Matrix (Fin n) (Fin m) ℝ => Gᵀ * Y) ⁻¹'
        (Matrix.transpose ⁻¹' s)) := by
    ext X
    simp only [Set.mem_preimage, ← Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hpre, matrixVolume_preimage_transpose, matrixVolume_preimage_mul_left Gᵀ hGt,
    matrixVolume_preimage_transpose, Matrix.det_transpose]

lemma abs_det_eq_one_of_orth {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    |Q.det| = 1 := by
  have hdet_sq : Q.det ^ 2 = 1 := by
    have h := congr_arg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq Q.det]
  rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]

lemma matrixVolume_preimage_orth_left {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Qᵀ * Q = 1) (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X => Q * X) ⁻¹' s) = matrixVolume m n s := by
  have habs := abs_det_eq_one_of_orth hQ
  have hne : Q.det ≠ 0 := by intro h0; rw [h0] at habs; norm_num at habs
  rw [matrixVolume_preimage_mul_left Q hne, habs, inv_one, one_pow, ENNReal.ofReal_one, one_mul]

lemma matrixVolume_preimage_orth_right {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X => X * Q) ⁻¹' s) = matrixVolume m n s := by
  have habs := abs_det_eq_one_of_orth hQ
  have hne : Q.det ≠ 0 := by intro h0; rw [h0] at habs; norm_num at habs
  rw [matrixVolume_preimage_mul_right Q hne, habs, inv_one, one_pow, ENNReal.ofReal_one, one_mul]

lemma matrixVolume_smul {m n : ℕ} {r : ℝ} (hr : r ≠ 0) (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X => r • X) ⁻¹' s) =
      ENNReal.ofReal (|r|⁻¹ ^ (m * n)) * matrixVolume m n s := by
  have hA : (r • (1 : Matrix (Fin m) (Fin m) ℝ)).det = r ^ m := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hne : (r • (1 : Matrix (Fin m) (Fin m) ℝ)).det ≠ 0 := by
    rw [hA]; exact pow_ne_zero m hr
  have hfun : (fun X : Matrix (Fin m) (Fin n) ℝ => r • X) =
      (fun X => (r • (1 : Matrix (Fin m) (Fin m) ℝ)) * X) := by
    funext X; simp
  rw [hfun, matrixVolume_preimage_mul_left _ hne, hA, abs_pow, inv_pow, ← pow_mul, inv_pow]

lemma matrixVolume_preimage_add_right {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X => X + C) ⁻¹' s) = matrixVolume m n s := by
  rw [matrixVolume_apply, matrixVolume_apply]
  exact measure_preimage_add_right volume (Matrix.of.symm C) (Matrix.of ⁻¹' s)

lemma matrixVolume_preimage_permRows {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X : Matrix (Fin m) (Fin n) ℝ => Matrix.of fun i j => X (σ i) j) ⁻¹' s) =
      matrixVolume m n s := by
  rw [matrixVolume_apply, matrixVolume_apply]
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Fin n → ℝ) σ.symm) volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))
      σ.symm
  have hpre : Matrix.of ⁻¹'
      ((fun X : Matrix (Fin m) (Fin n) ℝ => Matrix.of fun i j => X (σ i) j) ⁻¹' s) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Fin n → ℝ) σ.symm) ⁻¹'
        (Matrix.of ⁻¹' s) := by
    ext f
    simp only [Set.mem_preimage]
    have hfun : (Matrix.of fun i j => Matrix.of f (σ i) j) =
        Matrix.of (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Fin n → ℝ) σ.symm f) := by
      ext i j
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]
  rw [hpre]
  exact hmp.measure_preimage_equiv (Matrix.of ⁻¹' s)

lemma matrixVolume_preimage_permCols {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X : Matrix (Fin m) (Fin n) ℝ => Matrix.of fun i j => X i (τ j)) ⁻¹' s) =
      matrixVolume m n s := by
  have hpre : (fun X : Matrix (Fin m) (Fin n) ℝ => Matrix.of fun i j => X i (τ j)) ⁻¹' s =
      Matrix.transpose ⁻¹'
        ((fun Y : Matrix (Fin n) (Fin m) ℝ => Matrix.of fun j i => Y (τ j) i) ⁻¹'
          (Matrix.transpose ⁻¹' s)) := rfl
  rw [hpre, matrixVolume_preimage_transpose, matrixVolume_preimage_permRows τ,
    matrixVolume_preimage_transpose]

lemma matrixVolume_preimage_neg {m n : ℕ} (s : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixVolume m n ((fun X : Matrix (Fin m) (Fin n) ℝ => -X) ⁻¹' s) =
      matrixVolume m n s := by
  have h := matrixVolume_smul (m := m) (n := n) (r := -1) (by norm_num) s
  simpa using h

/-! ### 3. Stacked `O(p, q)` and `paramVolume` transformations -/

/-- Measurable equivalence stacking `(U, V)` into `(Fin p ⊕ Fin q) → Fin N → ℝ`. -/
def stackME (p q N : ℕ) :
    (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ≃ᵐ
      ((Fin p ⊕ Fin q) → Fin N → ℝ) :=
  ((Matrix.ofMeasurableEquiv (Fin p) (Fin N) ℝ).symm.prodCongr
    (Matrix.ofMeasurableEquiv (Fin q) (Fin N) ℝ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => Fin N → ℝ)).symm

@[simp] lemma stackME_apply_inl {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (i : Fin p) (j : Fin N) :
    stackME p q N w (Sum.inl i) j = w.1 i j := rfl

@[simp] lemma stackME_apply_inr {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (i : Fin q) (j : Fin N) :
    stackME p q N w (Sum.inr i) j = w.2 i j := rfl

@[simp] lemma stackME_apply {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    stackME p q N w = stackedMatrix w := by
  funext x j
  cases x <;> rfl

@[simp] lemma stackME_symm_fst {p q N : ℕ} (W : (Fin p ⊕ Fin q) → Fin N → ℝ)
    (i : Fin p) (j : Fin N) :
    ((stackME p q N).symm W).1 i j = W (Sum.inl i) j := rfl

@[simp] lemma stackME_symm_snd {p q N : ℕ} (W : (Fin p ⊕ Fin q) → Fin N → ℝ)
    (i : Fin q) (j : Fin N) :
    ((stackME p q N).symm W).2 i j = W (Sum.inr i) j := rfl

lemma measurePreserving_stackME (p q N : ℕ) :
    MeasurePreserving (stackME p q N) (paramVolume p q N) volume := by
  have h1 : MeasurePreserving
      ((Matrix.ofMeasurableEquiv (Fin p) (Fin N) ℝ).symm.prodCongr
        (Matrix.ofMeasurableEquiv (Fin q) (Fin N) ℝ).symm)
      (paramVolume p q N) (volume.prod volume) :=
    (measurePreserving_matrixOfEquiv_symm p N).prod (measurePreserving_matrixOfEquiv_symm q N)
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => Fin N → ℝ)).symm
      (volume.prod volume) volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm _
  exact h2.comp h1

/-- Left multiplication of the stacked matrix `[U; V]` by any invertible `(p + q) × (p + q)`
matrix `L` rescales `paramVolume p q N` by `|det L|⁻¹ ^ N` on preimages. -/
lemma paramVolume_preimage_stack_mul_left {p q N : ℕ}
    (L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hL : L.det ≠ 0)
    (s : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)) :
    paramVolume p q N
      ((fun w => (stackME p q N).symm (Matrix.of.symm (L * Matrix.of (stackME p q N w)))) ⁻¹' s) =
      ENNReal.ofReal (|L.det|⁻¹ ^ N) * paramVolume p q N s := by
  have hmp := measurePreserving_stackME p q N
  have hpre : (fun w => (stackME p q N).symm
      (Matrix.of.symm (L * Matrix.of (stackME p q N w)))) ⁻¹' s =
      (stackME p q N) ⁻¹'
        ((fun X => Matrix.of.symm (L * Matrix.of X)) ⁻¹' ((stackME p q N).symm ⁻¹' s)) := rfl
  rw [hpre, hmp.measure_preimage_equiv]
  have hvol := volume_preimage_leftMul_pi (ι := Fin p ⊕ Fin q) (κ := Fin N) L hL
    ((stackME p q N).symm ⁻¹' s)
  simp only [Fintype.card_fin] at hvol
  rw [hvol, hmp.symm.measure_preimage_equiv]

lemma paramVolume_preimage_mul_right {p q N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.det ≠ 0) (s : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)) :
    paramVolume p q N ((fun w => (w.1 * G, w.2 * G)) ⁻¹' s) =
      ENNReal.ofReal (|G.det|⁻¹ ^ (p + q)) * paramVolume p q N s := by
  have hmp := measurePreserving_stackME p q N
  have hpre : (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ =>
      (w.1 * G, w.2 * G)) ⁻¹' s =
      (stackME p q N) ⁻¹'
        ((fun X : (Fin p ⊕ Fin q) → Fin N → ℝ => Matrix.of.symm (Matrix.of X * G)) ⁻¹'
          ((stackME p q N).symm ⁻¹' s)) := by
    ext w
    simp only [Set.mem_preimage]
    have hmul : (stackME p q N).symm (Matrix.of.symm (Matrix.of (stackME p q N w) * G)) =
        (w.1 * G, w.2 * G) := by
      ext i j <;> rfl
    rw [hmul]
  rw [hpre, hmp.measure_preimage_equiv]
  have hGt : Gᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let eT := piCommME (Fin p ⊕ Fin q) (Fin N)
  have hmpT : MeasurePreserving eT volume volume :=
    volume_preserving_piComm (Fin p ⊕ Fin q) (Fin N)
  have hpreT : (fun X : (Fin p ⊕ Fin q) → Fin N → ℝ => Matrix.of.symm (Matrix.of X * G)) ⁻¹'
      ((stackME p q N).symm ⁻¹' s) =
      eT ⁻¹' ((fun Y : Fin N → (Fin p ⊕ Fin q) → ℝ => Matrix.of.symm (Gᵀ * Matrix.of Y)) ⁻¹'
        (eT.symm ⁻¹' ((stackME p q N).symm ⁻¹' s))) := by
    ext X
    simp only [Set.mem_preimage]
    have h1 : eT.symm (Matrix.of.symm (Gᵀ * Matrix.of (eT X))) =
        Matrix.of.symm (Matrix.of X * G) := by
      funext x j
      simp only [eT, piCommME_symm_apply, piCommME_apply, Matrix.of_symm_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1]
  rw [hpreT, hmpT.measure_preimage_equiv,
    volume_preimage_leftMul_pi Gᵀ hGt, hmpT.symm.measure_preimage_equiv,
    hmp.symm.measure_preimage_equiv]
  simp [Matrix.det_transpose, Fintype.card_sum, Fintype.card_fin]

lemma paramVolume_smul {p q N : ℕ} {r : ℝ} (hr : r ≠ 0)
    (s : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)) :
    paramVolume p q N ((fun w => (r • w.1, r • w.2)) ⁻¹' s) =
      ENNReal.ofReal (|r|⁻¹ ^ ((p + q) * N)) * paramVolume p q N s := by
  have hA : (r • (1 : Matrix (Fin N) (Fin N) ℝ)).det = r ^ N := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hne : (r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0 := by
    rw [hA]; exact pow_ne_zero N hr
  have hfun : (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ =>
      (r • w.1, r • w.2)) =
      (fun w => (w.1 * (r • (1 : Matrix (Fin N) (Fin N) ℝ)),
        w.2 * (r • (1 : Matrix (Fin N) (Fin N) ℝ)))) := by
    funext w; simp
  rw [hfun, paramVolume_preimage_mul_right _ hne, hA, abs_pow, inv_pow, ← pow_mul, inv_pow,
    mul_comm N (p + q)]

lemma paramVolume_preimage_add_right {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)
    (s : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)) :
    paramVolume p q N ((fun w => (w.1 + W₀.1, w.2 + W₀.2)) ⁻¹' s) =
      paramVolume p q N s := by
  have hmp := measurePreserving_stackME p q N
  have hpre : (fun w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ =>
      (w.1 + W₀.1, w.2 + W₀.2)) ⁻¹' s =
      (stackME p q N) ⁻¹'
        ((fun X => X + stackME p q N W₀) ⁻¹' ((stackME p q N).symm ⁻¹' s)) := by
    ext w
    simp only [Set.mem_preimage]
    have hadd : (stackME p q N).symm (stackME p q N w + stackME p q N W₀) =
        (w.1 + W₀.1, w.2 + W₀.2) := by
      ext i j <;> rfl
    rw [hadd]
  rw [hpre, hmp.measure_preimage_equiv, measure_preimage_add_right,
    hmp.symm.measure_preimage_equiv]

/-! ### 4. First-row and first-column measure-preserving splittings -/

/-- Measurable equivalence splitting off the first row of a `(m + 1) × n` matrix. -/
def splitFirstRowEquiv (m n : ℕ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ ≃ᵐ (Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.ofMeasurableEquiv (Fin (m + 1)) (Fin n) ℝ).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0).trans <|
      (MeasurableEquiv.refl (Fin n → ℝ)).prodCongr (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ)

lemma splitFirstRowEquiv_apply {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    splitFirstRowEquiv m n M = (M 0, Matrix.of fun i j => M i.succ j) := by
  ext j <;> rfl

lemma splitFirstRowEquiv_symm_apply {m n : ℕ} (r : Fin n → ℝ) (T : Matrix (Fin m) (Fin n) ℝ) :
    (splitFirstRowEquiv m n).symm (r, T) = Matrix.of (Fin.cons r T) := by
  apply (splitFirstRowEquiv m n).injective
  rw [MeasurableEquiv.apply_symm_apply, splitFirstRowEquiv_apply]
  ext j <;> rfl

lemma measurePreserving_splitFirstRow (m n : ℕ) :
    MeasurePreserving (splitFirstRowEquiv m n)
      (matrixVolume (m + 1) n) (volume.prod (matrixVolume m n)) := by
  have h1 := measurePreserving_matrixOfEquiv_symm (m + 1) n
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => Fin n → ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
    (measurePreserving_matrixOfEquiv m n)
  exact h3.comp (h2.comp h1)

/-- Measurable equivalence splitting off the first column of an `m × (n + 1)` matrix. -/
def splitFirstColEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ ≃ᵐ (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ :=
  let eT : Matrix (Fin m) (Fin (n + 1)) ℝ ≃ᵐ Matrix (Fin (n + 1)) (Fin m) ℝ :=
    (Matrix.ofMeasurableEquiv (Fin m) (Fin (n + 1)) ℝ).symm.trans <|
      (piCommME (Fin m) (Fin (n + 1))).trans <|
        Matrix.ofMeasurableEquiv (Fin (n + 1)) (Fin m) ℝ
  let eT' : Matrix (Fin n) (Fin m) ℝ ≃ᵐ Matrix (Fin m) (Fin n) ℝ :=
    (Matrix.ofMeasurableEquiv (Fin n) (Fin m) ℝ).symm.trans <|
      (piCommME (Fin n) (Fin m)).trans <|
        Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ
  eT.trans <| (splitFirstRowEquiv n m).trans <|
    (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr eT'

lemma splitFirstColEquiv_apply {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    splitFirstColEquiv m n M = (fun i => M i 0, Matrix.of fun i j => M i j.succ) := by
  ext i <;> rfl

lemma splitFirstColEquiv_symm_apply {m n : ℕ} (c : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (splitFirstColEquiv m n).symm (c, B) =
      Matrix.of fun i j => Fin.cases (c i) (fun k => B i k) j := by
  apply (splitFirstColEquiv m n).injective
  rw [MeasurableEquiv.apply_symm_apply, splitFirstColEquiv_apply]
  ext i
  · simp
  · simp

lemma measurePreserving_splitFirstCol (m n : ℕ) :
    MeasurePreserving (splitFirstColEquiv m n)
      (matrixVolume m (n + 1)) (volume.prod (matrixVolume m n)) := by
  have hT1 : MeasurePreserving
      ((Matrix.ofMeasurableEquiv (Fin m) (Fin (n + 1)) ℝ).symm.trans <|
        (piCommME (Fin m) (Fin (n + 1))).trans <|
          Matrix.ofMeasurableEquiv (Fin (n + 1)) (Fin m) ℝ)
      (matrixVolume m (n + 1)) (matrixVolume (n + 1) m) :=
    (measurePreserving_matrixOfEquiv (n + 1) m).comp <|
      (volume_preserving_piComm (Fin m) (Fin (n + 1))).comp
        (measurePreserving_matrixOfEquiv_symm m (n + 1))
  have hT2 : MeasurePreserving
      ((Matrix.ofMeasurableEquiv (Fin n) (Fin m) ℝ).symm.trans <|
        (piCommME (Fin n) (Fin m)).trans <|
          Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ)
      (matrixVolume n m) (matrixVolume m n) :=
    (measurePreserving_matrixOfEquiv m n).comp <|
      (volume_preserving_piComm (Fin n) (Fin m)).comp
        (measurePreserving_matrixOfEquiv_symm n m)
  exact ((MeasurePreserving.id volume).prod hT2).comp
    ((measurePreserving_splitFirstRow n m).comp hT1)

/-! ### 5. Exact cube volume and compactness -/

lemma matrixVolume_box (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    matrixVolume m n {M : Matrix (Fin m) (Fin n) ℝ | ∀ i j, |M i j| ≤ R} =
      ENNReal.ofReal ((2 * R) ^ (m * n)) := by
  rw [matrixVolume_apply]
  have hset : Matrix.of ⁻¹' {M : Matrix (Fin m) (Fin n) ℝ | ∀ i j, |M i j| ≤ R} =
      Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin n => Set.Icc (-R) R := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rfl
  rw [hset]
  change (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  have hrow : ∀ _ : Fin m,
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin n => Set.Icc (-R) R) =
      ENNReal.ofReal ((2 * R) ^ n) := by
    intro _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
  refine (Finset.prod_congr rfl fun k _ => hrow k).trans ?_
  rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (pow_nonneg (by linarith) n),
    ← pow_mul, mul_comm n m]

lemma paramVolume_box (p q N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    paramVolume p q N (paramBox p q N R) = ENNReal.ofReal ((2 * R) ^ ((p + q) * N)) := by
  have hprod : paramBox p q N R =
      {U : Matrix (Fin p) (Fin N) ℝ | ∀ i j, |U i j| ≤ R} ×ˢ
      {V : Matrix (Fin q) (Fin N) ℝ | ∀ i j, |V i j| ≤ R} := rfl
  rw [hprod, paramVolume_apply_prod, matrixVolume_box p N hR, matrixVolume_box q N hR,
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ← pow_add, ← add_mul]

lemma isCompact_paramBox (p q N : ℕ) (R : ℝ) : IsCompact (paramBox p q N R) := by
  have hprod : paramBox p q N R =
      {U : Matrix (Fin p) (Fin N) ℝ | ∀ i j, |U i j| ≤ R} ×ˢ
      {V : Matrix (Fin q) (Fin N) ℝ | ∀ i j, |V i j| ≤ R} := rfl
  rw [hprod]
  have hbox : ∀ m n : ℕ, IsCompact {M : Matrix (Fin m) (Fin n) ℝ | ∀ i j, |M i j| ≤ R} := by
    intro m n
    have hcont : Continuous (Matrix.of : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) :=
      continuous_id
    have himg : {M : Matrix (Fin m) (Fin n) ℝ | ∀ i j, |M i j| ≤ R} =
        Matrix.of '' (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin n => Set.Icc (-R) R) := by
      ext M
      constructor
      · intro h
        refine ⟨Matrix.of.symm M, ?_, rfl⟩
        intro i _ j _
        exact abs_le.mp (h i j)
      · rintro ⟨f, hf, rfl⟩ i j
        exact abs_le.mpr (hf i trivial j trivial)
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).image hcont
  exact (hbox p N).prod (hbox q N)

end IndefiniteSymmetricRlct
