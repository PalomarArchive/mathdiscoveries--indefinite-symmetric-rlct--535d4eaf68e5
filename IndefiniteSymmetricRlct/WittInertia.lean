/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.LinearAlgebra

/-!
# Spectral Congruence, Sylvester's Law of Inertia, Closed Rank Strata, and `O(p, q)` Witt Completion

Provides:
- Symmetry of matrices satisfying `HasRealInertiaSignature` and uniqueness of `(r₊, r₋)`
  (Sylvester's law of inertia).
- Spectral construction of a minimal-rank zero strictly inside `paramBox p q N R` whenever
  `R > √|μ_i(M₀)|` for all eigenvalues `μ_i` of `M₀`.
- Closedness of `{A | A.rank ≤ k}` via the Gram-determinant characterization.
- Elementary `O(p, q)` Witt completion sending any zero of `stdInertiaMatrix N r₊ r₋` to
  canonical block form while preserving `paramVolume` and `indefSymMap` identically.
- Complete zero-fiber rank classification (`nonzeroTarget_zero_rank_classification`).
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open scoped Matrix

/-! ### 1. Basic `stdInertiaMatrix` and `HasRealInertiaSignature` properties -/

lemma stdInertiaMatrix_transpose (N rPlus rMinus : ℕ) :
    (stdInertiaMatrix N rPlus rMinus)ᵀ = stdInertiaMatrix N rPlus rMinus := by
  simp [stdInertiaMatrix]

lemma stdInertiaMatrix_isHermitian (N rPlus rMinus : ℕ) :
    (stdInertiaMatrix N rPlus rMinus).IsHermitian := by
  simpa [Matrix.IsHermitian] using stdInertiaMatrix_transpose N rPlus rMinus

lemma stdInertiaMatrix_rank {N rPlus rMinus : ℕ} (hr : rPlus + rMinus ≤ N) :
    (stdInertiaMatrix N rPlus rMinus).rank = rPlus + rMinus := by
  classical
  unfold stdInertiaMatrix
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun i : Fin N =>
        (if (i : ℕ) < rPlus then (1 : ℝ)
         else if (i : ℕ) < rPlus + rMinus then -1
         else 0) ≠ 0) =
      Finset.univ.filter fun i : Fin N => (i : ℕ) < rPlus + rMinus := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2
    · constructor
      · intro _; omega
      · intro _; norm_num
    · constructor
      · intro _; exact h2
      · intro _; norm_num
    · simp only [ne_eq, not_true_eq_false, false_iff, not_lt]; omega
  rw [hfilter]
  have hcard : (Finset.univ.filter fun i : Fin N => (i : ℕ) < rPlus + rMinus).card =
      rPlus + rMinus := by
    let f : Fin (rPlus + rMinus) → Fin N := fun k => ⟨k.1, lt_of_lt_of_le k.2 hr⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congr_arg Fin.val h)
    have himg : Finset.univ.image f =
        Finset.univ.filter fun i : Fin N => (i : ℕ) < rPlus + rMinus := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      constructor
      · rintro ⟨k, rfl⟩; exact k.2
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
  exact hcard

lemma HasRealInertiaSignature.transpose_eq {N rPlus rMinus : ℕ}
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (h : HasRealInertiaSignature M₀ rPlus rMinus) :
    M₀ᵀ = M₀ := by
  rcases h with ⟨_, G, hG, hEq⟩
  have hGt : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  have h1 : Gᵀ * M₀ᵀ * G = Gᵀ * M₀ * G := by
    calc Gᵀ * M₀ᵀ * G = (Gᵀ * M₀ * G)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (stdInertiaMatrix N rPlus rMinus)ᵀ := by rw [hEq]
      _ = stdInertiaMatrix N rPlus rMinus := stdInertiaMatrix_transpose _ _ _
      _ = Gᵀ * M₀ * G := hEq.symm
  have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  have hGtinv : (Gᵀ)⁻¹ * Gᵀ = 1 := Matrix.nonsing_inv_mul Gᵀ hGt
  calc M₀ᵀ = 1 * M₀ᵀ * 1 := by simp
    _ = ((Gᵀ)⁻¹ * Gᵀ) * M₀ᵀ * (G * G⁻¹) := by rw [hGtinv, hGinv]
    _ = (Gᵀ)⁻¹ * (Gᵀ * M₀ᵀ * G) * G⁻¹ := by simp [Matrix.mul_assoc]
    _ = (Gᵀ)⁻¹ * (Gᵀ * M₀ * G) * G⁻¹ := by rw [h1]
    _ = ((Gᵀ)⁻¹ * Gᵀ) * M₀ * (G * G⁻¹) := by simp [Matrix.mul_assoc]
    _ = 1 * M₀ * 1 := by rw [hGtinv, hGinv]
    _ = M₀ := by simp

lemma HasRealInertiaSignature.isHermitian {N rPlus rMinus : ℕ}
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (h : HasRealInertiaSignature M₀ rPlus rMinus) :
    M₀.IsHermitian := by
  simpa [Matrix.IsHermitian] using h.transpose_eq

lemma HasRealInertiaSignature.rank_eq {N rPlus rMinus : ℕ}
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (h : HasRealInertiaSignature M₀ rPlus rMinus) :
    M₀.rank = rPlus + rMinus := by
  rcases h with ⟨hr, G, hG, hEq⟩
  have hGt : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  rw [← stdInertiaMatrix_rank hr, ← hEq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hGt]

/-- Helper for Sylvester's law of inertia: if `Pᵀ D₁ P = D₂` with `P` invertible, then `r₁ ≤ r₂`. -/
lemma sylvester_le {N r₁ s₁ r₂ s₂ : ℕ} (h1 : r₁ + s₁ ≤ N) (_h2 : r₂ + s₂ ≤ N)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P.det)
    (hEq : Pᵀ * stdInertiaMatrix N r₁ s₁ * P = stdInertiaMatrix N r₂ s₂) :
    r₁ ≤ r₂ := by
  set D₁ := stdInertiaMatrix N r₁ s₁
  set D₂ := stdInertiaMatrix N r₂ s₂
  let f₁ : Fin r₁ → (Fin N → ℝ) := fun i => Pi.single ⟨i.1, by omega⟩ (1 : ℝ)
  let f₂ : Fin (N - r₂) → (Fin N → ℝ) := fun j => Pi.single ⟨r₂ + j.1, by omega⟩ (1 : ℝ)
  let V₁ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range f₁)
  let U₂ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range f₂)
  let W₂ : Submodule ℝ (Fin N → ℝ) := Submodule.map (Matrix.toLin' P) U₂
  have hlin₁ : LinearIndependent ℝ f₁ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congr_fun hc ⟨i.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f₁,
      Pi.single_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hki
      have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨k.1, by omega⟩ := by
        intro heq; apply hki
        have hv : i.1 = k.1 := congr_arg (Fin.val : Fin N → ℕ) heq
        exact Fin.ext hv.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hlin₂ : LinearIndependent ℝ f₂ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congr_fun hc ⟨r₂ + j.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f₂,
      Pi.single_apply] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro k _ hkj
      have hne : (⟨r₂ + j.1, by omega⟩ : Fin N) ≠ ⟨r₂ + k.1, by omega⟩ := by
        intro heq; apply hkj
        have hv : r₂ + j.1 = r₂ + k.1 := congr_arg Fin.val heq
        exact Fin.ext (by omega)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hdim₁ : Module.finrank ℝ V₁ = r₁ := by
    rw [finrank_span_eq_card hlin₁, Fintype.card_fin]
  have hdimU₂ : Module.finrank ℝ U₂ = N - r₂ := by
    rw [finrank_span_eq_card hlin₂, Fintype.card_fin]
  let eP : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' P) (Matrix.toLin' P⁻¹)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec])
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec])
  have hdim₂ : Module.finrank ℝ W₂ = N - r₂ := by
    change Module.finrank ℝ (Submodule.map eP.toLinearMap U₂) = N - r₂
    rw [LinearEquiv.finrank_map_eq eP U₂, hdimU₂]
  have hpos : ∀ x ∈ V₁, x ≠ 0 → 0 < dotProduct x (D₁.mulVec x) := by
    intro x hx hne
    have hsupp : ∀ i : Fin N, r₁ ≤ i.1 → x i = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩ i hi
        simp only [f₁, Pi.single_apply]
        have : i ≠ ⟨k.1, by omega⟩ := fun h => by
          have hv : (i : ℕ) = k.1 := congr_arg Fin.val h
          omega
        simp [this]
      · intro i _; rfl
      · intro a b _ _ ha hb i hi; simp [ha i hi, hb i hi]
      · intro c a _ ha i hi; simp [ha i hi]
    have hquad : dotProduct x (D₁.mulVec x) = vecNormSq x := by
      simp only [dotProduct, vecNormSq, D₁, stdInertiaMatrix, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : (i : ℕ) < r₁
      · simp [hi, sq]
      · have hx0 : x i = 0 := hsupp i (by omega)
        simp [hx0]
    rw [hquad]
    exact lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm (mt vecNormSq_eq_zero.mp hne))
  have hnonpos : ∀ x ∈ W₂, dotProduct x (D₁.mulVec x) ≤ 0 := by
    rintro x ⟨y, hy, rfl⟩
    have hsupp : ∀ i : Fin N, (i : ℕ) < r₂ → y i = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩ i hi
        simp only [f₂, Pi.single_apply]
        have : i ≠ ⟨r₂ + k.1, by omega⟩ := fun h => by
          have hv : (i : ℕ) = r₂ + k.1 := congr_arg Fin.val h
          omega
        simp [this]
      · intro i _; rfl
      · intro a b _ _ ha hb i hi; simp [ha i hi, hb i hi]
      · intro c a _ ha i hi; simp [ha i hi]
    have hquad : dotProduct (Matrix.toLin' P y) (D₁.mulVec (Matrix.toLin' P y)) =
        dotProduct y (D₂.mulVec y) := by
      simp only [Matrix.toLin'_apply]
      have h1 : dotProduct (P.mulVec y) (D₁.mulVec (P.mulVec y)) =
          dotProduct y (Pᵀ.mulVec (D₁.mulVec (P.mulVec y))) := by
        symm
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEq]
    rw [hquad]
    simp only [dotProduct, D₂, stdInertiaMatrix, Matrix.mulVec_diagonal]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : (i : ℕ) < r₂
    · simp [hsupp i hi]
    · simp only [hi, ↓reduceIte]
      split_ifs
      · nlinarith [sq_nonneg (y i)]
      · simp
  have hdisj : V₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rw [Submodule.mem_bot]
    by_contra hne
    linarith [hpos x hx1 hne, hnonpos x hx2]
  have hle : Module.finrank ℝ V₁ + Module.finrank ℝ W₂ ≤ N := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ W₂
    rw [hdisj, finrank_bot, add_zero] at hsum
    have htop : Module.finrank ℝ ↥(V₁ ⊔ W₂) ≤ N := by
      simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (V₁ ⊔ W₂)
    omega
  rw [hdim₁, hdim₂] at hle
  omega

/-- Sylvester's Law of Inertia: real inertia signature `(r₊, r₋)` is uniquely determined by `M₀`. -/
theorem sylvester_inertia_unique {N r₁ s₁ r₂ s₂ : ℕ} {M₀ : Matrix (Fin N) (Fin N) ℝ}
    (h1 : HasRealInertiaSignature M₀ r₁ s₁) (h2 : HasRealInertiaSignature M₀ r₂ s₂) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hrank : r₁ + s₁ = r₂ + s₂ := by
    rw [← h1.rank_eq, h2.rank_eq]
  rcases h1 with ⟨hr1, G₁, hG₁, hEq1⟩
  rcases h2 with ⟨hr2, G₂, hG₂, hEq2⟩
  let P := G₁⁻¹ * G₂
  have hP : IsUnit P.det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det G₁ hG₁).mul hG₂
  have hPeq : Pᵀ * stdInertiaMatrix N r₁ s₁ * P = stdInertiaMatrix N r₂ s₂ := by
    rw [← hEq1]
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
    have h1l : G₁⁻¹ * G₁ = 1 := Matrix.nonsing_inv_mul G₁ hG₁
    have h1t : G₁ᵀ * (G₁⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1l, Matrix.transpose_one]
    have h1l' : G₁ * G₁⁻¹ = 1 := Matrix.mul_nonsing_inv G₁ hG₁
    have h1t' : (G₁⁻¹)ᵀ * G₁ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1l', Matrix.transpose_one]
    calc G₂ᵀ * ((G₁⁻¹)ᵀ * (G₁ᵀ * (M₀ * (G₁ * (G₁⁻¹ * G₂)))))
        = G₂ᵀ * (((G₁⁻¹)ᵀ * G₁ᵀ) * (M₀ * ((G₁ * G₁⁻¹) * G₂))) := by simp [Matrix.mul_assoc]
      _ = G₂ᵀ * M₀ * G₂ := by rw [h1t', h1l']; simp [Matrix.mul_assoc]
      _ = stdInertiaMatrix N r₂ s₂ := hEq2
  let Q := G₂⁻¹ * G₁
  have hQ : IsUnit Q.det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det G₂ hG₂).mul hG₁
  have hQeq : Qᵀ * stdInertiaMatrix N r₂ s₂ * Q = stdInertiaMatrix N r₁ s₁ := by
    rw [← hEq2]
    simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2l' : G₂ * G₂⁻¹ = 1 := Matrix.mul_nonsing_inv G₂ hG₂
    have h2t' : (G₂⁻¹)ᵀ * G₂ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h2l', Matrix.transpose_one]
    calc G₁ᵀ * ((G₂⁻¹)ᵀ * (G₂ᵀ * (M₀ * (G₂ * (G₂⁻¹ * G₁)))))
        = G₁ᵀ * (((G₂⁻¹)ᵀ * G₂ᵀ) * (M₀ * ((G₂ * G₂⁻¹) * G₁))) := by simp [Matrix.mul_assoc]
      _ = G₁ᵀ * M₀ * G₁ := by rw [h2t', h2l']; simp [Matrix.mul_assoc]
      _ = stdInertiaMatrix N r₁ s₁ := hEq1
  have hle1 : r₁ ≤ r₂ := sylvester_le hr1 hr2 hP hPeq
  have hle2 : r₂ ≤ r₁ := sylvester_le hr2 hr1 hQ hQeq
  omega

/-- Spectral congruence: every real Hermitian matrix `M₀` has `HasRealInertiaSignature` with
`(r₊, r₋)` equal to the counts of strictly positive and strictly negative eigenvalues. -/
lemma spectral_inertia_signature {N : ℕ} {M₀ : Matrix (Fin N) (Fin N) ℝ} (hM : M₀.IsHermitian) :
    let posSet := Finset.univ.filter fun i : Fin N => 0 < hM.eigenvalues i
    let negSet := Finset.univ.filter fun i : Fin N => hM.eigenvalues i < 0
    HasRealInertiaSignature M₀ posSet.card negSet.card := by
  classical
  intro posSet negSet
  let zeroSet := Finset.univ.filter fun i : Fin N => hM.eigenvalues i = 0
  have hdisj_pn : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    linarith
  have hdisj_pnz : Disjoint (posSet ∪ negSet) zeroSet := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [posSet, negSet, zeroSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1 hi2
    rcases hi1 with h | h <;> linarith
  have hunion : (posSet ∪ negSet) ∪ zeroSet = Finset.univ := by
    ext i
    simp only [posSet, negSet, zeroSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy (hM.eigenvalues i) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hcard_sum : posSet.card + negSet.card + zeroSet.card = N := by
    calc posSet.card + negSet.card + zeroSet.card
        = (posSet ∪ negSet).card + zeroSet.card := by rw [Finset.card_union_of_disjoint hdisj_pn]
      _ = ((posSet ∪ negSet) ∪ zeroSet).card := (Finset.card_union_of_disjoint hdisj_pnz).symm
      _ = N := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  -- Build a bijection `σ : Fin N ≃ Fin N` ordering `posSet`, then `negSet`, then `zeroSet`.
  have hePos_card : Fintype.card {i : Fin N // i ∈ posSet} = posSet.card := Fintype.card_coe posSet
  have heNeg_card : Fintype.card {i : Fin N // i ∈ negSet} = negSet.card := Fintype.card_coe negSet
  have heZero_card : Fintype.card {i : Fin N // i ∈ zeroSet} = zeroSet.card := Fintype.card_coe zeroSet
  let eqPos : Fin posSet.card ≃ {i : Fin N // i ∈ posSet} :=
    (Fintype.equivFinOfCardEq hePos_card).symm
  let eqNeg : Fin negSet.card ≃ {i : Fin N // i ∈ negSet} :=
    (Fintype.equivFinOfCardEq heNeg_card).symm
  let eqZero : Fin zeroSet.card ≃ {i : Fin N // i ∈ zeroSet} :=
    (Fintype.equivFinOfCardEq heZero_card).symm
  let eFin : Fin N ≃ (Fin posSet.card ⊕ Fin negSet.card) ⊕ Fin zeroSet.card :=
    (finCongr hcard_sum.symm).trans
      ((finSumFinEquiv.symm).trans ((finSumFinEquiv.symm).sumCongr (Equiv.refl _)))
  let σFun : Fin N → Fin N := fun k =>
    match eFin k with
    | Sum.inl (Sum.inl a) => (eqPos a).1
    | Sum.inl (Sum.inr b) => (eqNeg b).1
    | Sum.inr c => (eqZero c).1
  have hσ_inj : Function.Injective σFun := by
    intro k₁ k₂ hEq
    apply eFin.injective
    rcases h1 : eFin k₁ with (a₁ | b₁) | c₁ <;> rcases h2 : eFin k₂ with (a₂ | b₂) | c₂
    · simp only [σFun, h1, h2] at hEq
      exact congr_arg (Sum.inl ∘ Sum.inl) (eqPos.injective (Subtype.ext hEq))
    · simp only [σFun, h1, h2] at hEq
      exfalso
      have hp := (eqPos a₁).2; have hn := (eqNeg b₂).2
      rw [hEq] at hp
      exact Finset.disjoint_left.mp hdisj_pn hp hn
    · simp only [σFun, h1, h2] at hEq
      exfalso
      have hp := (eqPos a₁).2; have hz := (eqZero c₂).2
      rw [hEq] at hp
      exact Finset.disjoint_left.mp hdisj_pnz (Finset.mem_union_left _ hp) hz
    · simp only [σFun, h1, h2] at hEq
      exfalso
      have hn := (eqNeg b₁).2; have hp := (eqPos a₂).2
      rw [hEq] at hn
      exact Finset.disjoint_left.mp hdisj_pn hp hn
    · simp only [σFun, h1, h2] at hEq
      exact congr_arg (Sum.inl ∘ Sum.inr) (eqNeg.injective (Subtype.ext hEq))
    · simp only [σFun, h1, h2] at hEq
      exfalso
      have hn := (eqNeg b₁).2; have hz := (eqZero c₂).2
      rw [hEq] at hn
      exact Finset.disjoint_left.mp hdisj_pnz (Finset.mem_union_right _ hn) hz
    · simp only [σFun, h1, h2] at hEq
      exfalso
      have hz := (eqZero c₁).2; have hp := (eqPos a₂).2
      rw [hEq] at hz
      exact Finset.disjoint_left.mp hdisj_pnz (Finset.mem_union_left _ hp) hz
    · simp only [σFun, h1, h2] at hEq
      exfalso
      have hz := (eqZero c₁).2; have hn := (eqNeg b₂).2
      rw [hEq] at hz
      exact Finset.disjoint_left.mp hdisj_pnz (Finset.mem_union_right _ hn) hz
    · simp only [σFun, h1, h2] at hEq
      exact congr_arg Sum.inr (eqZero.injective (Subtype.ext hEq))
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_sign : ∀ k : Fin N,
      ((k : ℕ) < posSet.card → 0 < hM.eigenvalues (σ k)) ∧
      (posSet.card ≤ (k : ℕ) → (k : ℕ) < posSet.card + negSet.card → hM.eigenvalues (σ k) < 0) ∧
      (posSet.card + negSet.card ≤ (k : ℕ) → hM.eigenvalues (σ k) = 0) := by
    intro k
    have hmem : ∀ a : Fin posSet.card, 0 < hM.eigenvalues (eqPos a).1 := fun a =>
      (Finset.mem_filter.mp (eqPos a).2).2
    have hmemN : ∀ b : Fin negSet.card, hM.eigenvalues (eqNeg b).1 < 0 := fun b =>
      (Finset.mem_filter.mp (eqNeg b).2).2
    have hmemZ : ∀ c : Fin zeroSet.card, hM.eigenvalues (eqZero c).1 = 0 := fun c =>
      (Finset.mem_filter.mp (eqZero c).2).2
    have heFin_cases :
        (∀ hk : (k : ℕ) < posSet.card,
          ∃ a : Fin posSet.card, eFin k = Sum.inl (Sum.inl a)) ∧
        (∀ hk1 : posSet.card ≤ (k : ℕ), ∀ hk2 : (k : ℕ) < posSet.card + negSet.card,
          ∃ b : Fin negSet.card, eFin k = Sum.inl (Sum.inr b)) ∧
        (∀ hk : posSet.card + negSet.card ≤ (k : ℕ),
          ∃ c : Fin zeroSet.card, eFin k = Sum.inr c) := by
      refine ⟨fun hk => ?_, fun hk1 hk2 => ?_, fun hk => ?_⟩
      · refine ⟨⟨k.1, hk⟩, ?_⟩
        apply eFin.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        simp [eFin]
      · refine ⟨⟨k.1 - posSet.card, by omega⟩, ?_⟩
        apply eFin.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        simp [eFin]; omega
      · refine ⟨⟨k.1 - (posSet.card + negSet.card), by omega⟩, ?_⟩
        apply eFin.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        simp [eFin]; omega
    refine ⟨fun hk => ?_, fun hk1 hk2 => ?_, fun hk => ?_⟩
    · obtain ⟨a, ha⟩ := heFin_cases.1 hk
      change 0 < hM.eigenvalues (σFun k)
      simp only [σFun, ha]
      exact hmem a
    · obtain ⟨b, hb⟩ := heFin_cases.2.1 hk1 hk2
      change hM.eigenvalues (σFun k) < 0
      simp only [σFun, hb]
      exact hmemN b
    · obtain ⟨c, hc⟩ := heFin_cases.2.2 hk
      change hM.eigenvalues (σFun k) = 0
      simp only [σFun, hc]
      exact hmemZ c
  let U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUtMU : Uᵀ * M₀ * U = Matrix.diagonal hM.eigenvalues := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  let Pσ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => if i = σ j then 1 else 0
  let sc : Fin N → ℝ := fun k =>
    if hM.eigenvalues (σ k) = 0 then 1 else (Real.sqrt |hM.eigenvalues (σ k)|)⁻¹
  let G : Matrix (Fin N) (Fin N) ℝ := U * Pσ * Matrix.diagonal sc
  have hPσ_orth : Pσᵀ * Pσ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Pσ, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, σ.injective.ne hij]
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsc_ne : ∀ k, sc k ≠ 0 := by
    intro k
    unfold sc
    split_ifs with h0
    · norm_num
    · exact inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr h0)).ne'
  have hG_det : IsUnit G.det := by
    have hUdet : U.det ≠ 0 := by
      have habs := abs_det_eq_one_of_orth hU_orth
      intro h0; rw [h0] at habs; norm_num at habs
    have hPdet : Pσ.det ≠ 0 := by
      have habs := abs_det_eq_one_of_orth hPσ_orth
      intro h0; rw [h0] at habs; norm_num at habs
    have hDdet : (Matrix.diagonal sc).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hsc_ne k
    rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hUdet hPdet) hDdet
  have hGtMG : Gᵀ * M₀ * G = stdInertiaMatrix N posSet.card negSet.card := by
    have h1 : Gᵀ * M₀ * G =
        Matrix.diagonal sc * (Pσᵀ * (Uᵀ * M₀ * U) * Pσ) * Matrix.diagonal sc := by
      simp only [G, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [h1, hUtMU]
    have h2 : Pσᵀ * Matrix.diagonal hM.eigenvalues * Pσ =
        Matrix.diagonal (fun k => hM.eigenvalues (σ k)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Pσ,
        Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [stdInertiaMatrix, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hlt1 : (i : ℕ) < posSet.card
      · have hpos := (hσ_sign i).1 hlt1
        have hne : hM.eigenvalues (σ i) ≠ 0 := hpos.ne'
        simp only [hlt1, ↓reduceIte, sc, hne, abs_of_pos hpos]
        have hsq : Real.sqrt (hM.eigenvalues (σ i)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsq2 : Real.sqrt (hM.eigenvalues (σ i)) ^ 2 = hM.eigenvalues (σ i) :=
          Real.sq_sqrt hpos.le
        field_simp [hsq]; linarith
      · by_cases hlt2 : (i : ℕ) < posSet.card + negSet.card
        · have hneg := (hσ_sign i).2.1 (by omega) hlt2
          have hne : hM.eigenvalues (σ i) ≠ 0 := hneg.ne
          simp only [hlt1, hlt2, ↓reduceIte, sc, hne, abs_of_neg hneg]
          have hsq : Real.sqrt (-hM.eigenvalues (σ i)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by linarith)).ne'
          have hsq2 : Real.sqrt (-hM.eigenvalues (σ i)) ^ 2 = -hM.eigenvalues (σ i) :=
            Real.sq_sqrt (by linarith)
          field_simp [hsq]; linarith
        · have hzero := (hσ_sign i).2.2 (by omega)
          simp [hlt1, hlt2, hzero, sc]
    · simp [hij]
  exact ⟨by omega, G, hG_det, hGtMG⟩

/-- Spectral cube witness for Theorem 1B: if `R > √|μ_i(M₀)|` for every eigenvalue `μ_i`, then
there exists a minimal-rank zero `W_*` (`stackedRank W_* = r₊ + r₋`) strictly in the interior of
`paramBox p q N R`. -/
theorem exists_minRank_zero_in_box {p q N rPlus rMinus : ℕ}
    (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    (hM : M₀.IsHermitian) {R : ℝ} (hR : 0 < R)
    (hEig : ∀ i : Fin N, Real.sqrt |hM.eigenvalues i| < R) :
    ∃ WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      WStar ∈ interior (paramBox p q N R) ∧
      indefSymMap WStar.1 WStar.2 = M₀ ∧
      stackedRank WStar = rPlus + rMinus := by
  classical
  let posSet := Finset.univ.filter fun i : Fin N => 0 < hM.eigenvalues i
  let negSet := Finset.univ.filter fun i : Fin N => hM.eigenvalues i < 0
  have hspec := spectral_inertia_signature hM
  obtain ⟨hpos_card, hneg_card⟩ := sylvester_inertia_unique hSig hspec
  have hcp : Fintype.card {i : Fin N // i ∈ posSet} = rPlus := by
    rw [Fintype.card_coe, ← hpos_card]
  have hcn : Fintype.card {i : Fin N // i ∈ negSet} = rMinus := by
    rw [Fintype.card_coe, ← hneg_card]
  let eqPos : Fin rPlus ≃ {i : Fin N // i ∈ posSet} := (Fintype.equivFinOfCardEq hcp).symm
  let eqNeg : Fin rMinus ≃ {i : Fin N // i ∈ negSet} := (Fintype.equivFinOfCardEq hcn).symm
  let Q : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hQ_col_norm : ∀ j i : Fin N, |Q i j| ≤ 1 := by
    intro j i
    have hnorm1 : vecNormSq (fun r => Q r j) = 1 := by
      have hjj := congr_fun (congr_fun hQtQ j) j
      simpa [vecNormSq, Matrix.mul_apply, Matrix.transpose_apply, sq] using hjj
    have hsq : (Q i j) ^ 2 ≤ 1 := by
      rw [← hnorm1]; exact sq_apply_le_vecNormSq _ i
    nlinarith [sq_abs (Q i j), abs_nonneg (Q i j)]
  let UStar : Matrix (Fin p) (Fin N) ℝ := Matrix.of fun a j =>
    if ha : (a : ℕ) < rPlus then
      Real.sqrt (hM.eigenvalues (eqPos ⟨a.1, ha⟩).1) * Q j (eqPos ⟨a.1, ha⟩).1
    else 0
  let VStar : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun b j =>
    if hb : (b : ℕ) < rMinus then
      Real.sqrt (-hM.eigenvalues (eqNeg ⟨b.1, hb⟩).1) * Q j (eqNeg ⟨b.1, hb⟩).1
    else 0
  refine ⟨(UStar, VStar), ?_, ?_, ?_⟩
  · -- Strictly inside the open box `(-R, R)^D ⊆ interior (paramBox p q N R)`
    let openBox : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :=
      {w | (∀ i j, |w.1 i j| < R) ∧ (∀ i j, |w.2 i j| < R)}
    have hopen : IsOpen openBox := by
      have h1 : IsOpen {U : Matrix (Fin p) (Fin N) ℝ | ∀ i j, |U i j| < R} := by
        have heq : {U : Matrix (Fin p) (Fin N) ℝ | ∀ i j, |U i j| < R} =
            ⋂ i : Fin p, ⋂ j : Fin N, {U | |U i j| < R} := by ext U; simp
        rw [heq]
        refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
        have hcont : Continuous fun U : Matrix (Fin p) (Fin N) ℝ => |U i j| :=
          continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))
        exact isOpen_lt hcont continuous_const
      have h2 : IsOpen {V : Matrix (Fin q) (Fin N) ℝ | ∀ i j, |V i j| < R} := by
        have heq : {V : Matrix (Fin q) (Fin N) ℝ | ∀ i j, |V i j| < R} =
            ⋂ i : Fin q, ⋂ j : Fin N, {V | |V i j| < R} := by ext V; simp
        rw [heq]
        refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
        have hcont : Continuous fun V : Matrix (Fin q) (Fin N) ℝ => |V i j| :=
          continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))
        exact isOpen_lt hcont continuous_const
      exact h1.prod h2
    have hsub : openBox ⊆ paramBox p q N R := fun w hw =>
      ⟨fun i j => (hw.1 i j).le, fun i j => (hw.2 i j).le⟩
    have hmem : (UStar, VStar) ∈ openBox := by
      refine ⟨fun a j => ?_, fun b j => ?_⟩
      · simp only [UStar, Matrix.of_apply]
        split_ifs with ha
        · set idx := (eqPos ⟨a.1, ha⟩).1
          have hpos : 0 < hM.eigenvalues idx := (Finset.mem_filter.mp (eqPos ⟨a.1, ha⟩).2).2
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (hM.eigenvalues idx) * |Q j idx|
              ≤ Real.sqrt (hM.eigenvalues idx) * 1 :=
                mul_le_mul_of_nonneg_left (hQ_col_norm idx j) (Real.sqrt_nonneg _)
            _ = Real.sqrt |hM.eigenvalues idx| := by rw [mul_one, abs_of_pos hpos]
            _ < R := hEig idx
        · simpa using hR
      · simp only [VStar, Matrix.of_apply]
        split_ifs with hb
        · set idx := (eqNeg ⟨b.1, hb⟩).1
          have hneg : hM.eigenvalues idx < 0 := (Finset.mem_filter.mp (eqNeg ⟨b.1, hb⟩).2).2
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (-hM.eigenvalues idx) * |Q j idx|
              ≤ Real.sqrt (-hM.eigenvalues idx) * 1 :=
                mul_le_mul_of_nonneg_left (hQ_col_norm idx j) (Real.sqrt_nonneg _)
            _ = Real.sqrt |hM.eigenvalues idx| := by rw [mul_one, abs_of_neg hneg]
            _ < R := hEig idx
        · simpa using hR
    exact interior_maximal hsub hopen hmem
  · -- `UStarᵀ * UStar - VStarᵀ * VStar = M₀` via spectral theorem
    have hspec_eq : M₀ = Q * Matrix.diagonal hM.eigenvalues * Qᵀ := by
      have h := hM.spectral_theorem
      simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
    rw [hspec_eq]
    ext i j
    simp only [indefSymMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hUsum : ∑ a : Fin p, UStar a i * UStar a j =
        ∑ k ∈ posSet, hM.eigenvalues k * Q i k * Q j k := by
      have hsplit : ∑ a : Fin p, UStar a i * UStar a j =
          ∑ a : Fin rPlus,
            hM.eigenvalues (eqPos a).1 * Q i (eqPos a).1 * Q j (eqPos a).1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
          (fun a : Fin rPlus => (⟨a.1, lt_of_lt_of_le a.2 hrp⟩ : Fin p))))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hpos : 0 < hM.eigenvalues (eqPos a).1 := (Finset.mem_filter.mp (eqPos a).2).2
          have ha_eta : (⟨a.1, a.2⟩ : Fin rPlus) = a := Fin.eta a a.2
          simp only [UStar, Matrix.of_apply, a.2, ↓reduceDIte, ha_eta]
          have hsq : Real.sqrt (hM.eigenvalues (eqPos a).1) *
              Real.sqrt (hM.eigenvalues (eqPos a).1) = hM.eigenvalues (eqPos a).1 :=
            Real.mul_self_sqrt hpos.le
          calc Real.sqrt (hM.eigenvalues (eqPos a).1) * Q i (eqPos a).1 *
                (Real.sqrt (hM.eigenvalues (eqPos a).1) * Q j (eqPos a).1)
              = (Real.sqrt (hM.eigenvalues (eqPos a).1) * Real.sqrt (hM.eigenvalues (eqPos a).1)) *
                  Q i (eqPos a).1 * Q j (eqPos a).1 := by ring
            _ = hM.eigenvalues (eqPos a).1 * Q i (eqPos a).1 * Q j (eqPos a).1 := by rw [hsq]
        · intro a _ hnot
          have hge : ¬ (a : ℕ) < rPlus := by
            intro hlt
            apply hnot
            exact Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, rfl⟩
          simp [UStar, hge]
      rw [hsplit]
      calc ∑ a : Fin rPlus, hM.eigenvalues (eqPos a).1 * Q i (eqPos a).1 * Q j (eqPos a).1
          = ∑ x : {k : Fin N // k ∈ posSet}, hM.eigenvalues x.1 * Q i x.1 * Q j x.1 :=
            Fintype.sum_equiv eqPos _ _ fun _ => rfl
        _ = ∑ k ∈ posSet, hM.eigenvalues k * Q i k * Q j k :=
            Finset.sum_coe_sort posSet (fun k => hM.eigenvalues k * Q i k * Q j k)
    have hVsum : ∑ b : Fin q, VStar b i * VStar b j =
        ∑ k ∈ negSet, (-hM.eigenvalues k) * Q i k * Q j k := by
      have hsplit : ∑ b : Fin q, VStar b i * VStar b j =
          ∑ b : Fin rMinus,
            (-hM.eigenvalues (eqNeg b).1) * Q i (eqNeg b).1 * Q j (eqNeg b).1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
          (fun b : Fin rMinus => (⟨b.1, lt_of_lt_of_le b.2 hrm⟩ : Fin q))))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hneg : hM.eigenvalues (eqNeg b).1 < 0 := (Finset.mem_filter.mp (eqNeg b).2).2
          have hb_eta : (⟨b.1, b.2⟩ : Fin rMinus) = b := Fin.eta b b.2
          simp only [VStar, Matrix.of_apply, b.2, ↓reduceDIte, hb_eta]
          have hsq : Real.sqrt (-hM.eigenvalues (eqNeg b).1) *
              Real.sqrt (-hM.eigenvalues (eqNeg b).1) = -hM.eigenvalues (eqNeg b).1 :=
            Real.mul_self_sqrt (by linarith)
          calc Real.sqrt (-hM.eigenvalues (eqNeg b).1) * Q i (eqNeg b).1 *
                (Real.sqrt (-hM.eigenvalues (eqNeg b).1) * Q j (eqNeg b).1)
              = (Real.sqrt (-hM.eigenvalues (eqNeg b).1) * Real.sqrt (-hM.eigenvalues (eqNeg b).1)) *
                  Q i (eqNeg b).1 * Q j (eqNeg b).1 := by ring
            _ = -hM.eigenvalues (eqNeg b).1 * Q i (eqNeg b).1 * Q j (eqNeg b).1 := by rw [hsq]
        · intro b _ hnot
          have hge : ¬ (b : ℕ) < rMinus := by
            intro hlt
            apply hnot
            exact Finset.mem_image.mpr ⟨⟨b.1, hlt⟩, Finset.mem_univ _, rfl⟩
          simp [VStar, hge]
      rw [hsplit]
      calc ∑ b : Fin rMinus, (-hM.eigenvalues (eqNeg b).1) * Q i (eqNeg b).1 * Q j (eqNeg b).1
          = ∑ x : {k : Fin N // k ∈ negSet}, (-hM.eigenvalues x.1) * Q i x.1 * Q j x.1 :=
            Fintype.sum_equiv eqNeg _ _ fun _ => rfl
        _ = ∑ k ∈ negSet, (-hM.eigenvalues k) * Q i k * Q j k :=
            Finset.sum_coe_sort negSet (fun k => (-hM.eigenvalues k) * Q i k * Q j k)
    rw [hUsum, hVsum]
    have hdisj : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith
    have hneg_pull : ∑ k ∈ negSet, (-hM.eigenvalues k) * Q i k * Q j k =
        -(∑ k ∈ negSet, hM.eigenvalues k * Q i k * Q j k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hneg_pull, sub_neg_eq_add, ← Finset.sum_union hdisj]
    symm
    calc ∑ k : Fin N, Q i k * hM.eigenvalues k * Q j k
        = ∑ k : Fin N, hM.eigenvalues k * Q i k * Q j k :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ posSet ∪ negSet, hM.eigenvalues k * Q i k * Q j k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or, not_lt] at hk
          have h0 : hM.eigenvalues k = 0 := le_antisymm hk.1 hk.2
          simp [h0]
  · -- `stackedRank (UStar, VStar) = rPlus + rMinus`
    let J : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1))
    have hmap : indefSymMap UStar VStar = M₀ := by
      have hspec_eq : M₀ = Q * Matrix.diagonal hM.eigenvalues * Qᵀ := by
        simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hM.spectral_theorem
      rw [hspec_eq]
      ext i j
      simp only [indefSymMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hUsum : ∑ a : Fin p, UStar a i * UStar a j =
          ∑ k ∈ posSet, hM.eigenvalues k * Q i k * Q j k := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
          (fun a : Fin rPlus => (⟨a.1, lt_of_lt_of_le a.2 hrp⟩ : Fin p))))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))]
          calc ∑ a : Fin rPlus, UStar ⟨a.1, lt_of_lt_of_le a.2 hrp⟩ i *
                UStar ⟨a.1, lt_of_lt_of_le a.2 hrp⟩ j
              = ∑ a : Fin rPlus, hM.eigenvalues (eqPos a).1 * Q i (eqPos a).1 * Q j (eqPos a).1 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                have hpos : 0 < hM.eigenvalues (eqPos a).1 := (Finset.mem_filter.mp (eqPos a).2).2
                have ha_eta : (⟨a.1, a.2⟩ : Fin rPlus) = a := Fin.eta a a.2
                simp only [UStar, Matrix.of_apply, a.2, ↓reduceDIte, ha_eta]
                have hsq : Real.sqrt (hM.eigenvalues (eqPos a).1) *
                    Real.sqrt (hM.eigenvalues (eqPos a).1) = hM.eigenvalues (eqPos a).1 :=
                  Real.mul_self_sqrt hpos.le
                calc Real.sqrt (hM.eigenvalues (eqPos a).1) * Q i (eqPos a).1 *
                      (Real.sqrt (hM.eigenvalues (eqPos a).1) * Q j (eqPos a).1)
                    = (Real.sqrt (hM.eigenvalues (eqPos a).1) * Real.sqrt (hM.eigenvalues (eqPos a).1)) *
                        Q i (eqPos a).1 * Q j (eqPos a).1 := by ring
                  _ = hM.eigenvalues (eqPos a).1 * Q i (eqPos a).1 * Q j (eqPos a).1 := by rw [hsq]
            _ = ∑ x : {k : Fin N // k ∈ posSet}, hM.eigenvalues x.1 * Q i x.1 * Q j x.1 :=
                Fintype.sum_equiv eqPos _ _ fun _ => rfl
            _ = ∑ k ∈ posSet, hM.eigenvalues k * Q i k * Q j k :=
                Finset.sum_coe_sort posSet (fun k => hM.eigenvalues k * Q i k * Q j k)
        · intro a _ hnot
          have hge : ¬ (a : ℕ) < rPlus := fun hlt =>
            hnot (Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp [UStar, hge]
      have hVsum : ∑ b : Fin q, VStar b i * VStar b j =
          -(∑ k ∈ negSet, hM.eigenvalues k * Q i k * Q j k) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
          (fun b : Fin rMinus => (⟨b.1, lt_of_lt_of_le b.2 hrm⟩ : Fin q))))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))]
          calc ∑ b : Fin rMinus, VStar ⟨b.1, lt_of_lt_of_le b.2 hrm⟩ i *
                VStar ⟨b.1, lt_of_lt_of_le b.2 hrm⟩ j
              = ∑ b : Fin rMinus,
                  -(hM.eigenvalues (eqNeg b).1 * Q i (eqNeg b).1 * Q j (eqNeg b).1) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hneg : hM.eigenvalues (eqNeg b).1 < 0 := (Finset.mem_filter.mp (eqNeg b).2).2
                have hb_eta : (⟨b.1, b.2⟩ : Fin rMinus) = b := Fin.eta b b.2
                simp only [VStar, Matrix.of_apply, b.2, ↓reduceDIte, hb_eta]
                have hsq : Real.sqrt (-hM.eigenvalues (eqNeg b).1) *
                    Real.sqrt (-hM.eigenvalues (eqNeg b).1) = -hM.eigenvalues (eqNeg b).1 :=
                  Real.mul_self_sqrt (by linarith)
                calc Real.sqrt (-hM.eigenvalues (eqNeg b).1) * Q i (eqNeg b).1 *
                      (Real.sqrt (-hM.eigenvalues (eqNeg b).1) * Q j (eqNeg b).1)
                    = (Real.sqrt (-hM.eigenvalues (eqNeg b).1) * Real.sqrt (-hM.eigenvalues (eqNeg b).1)) *
                        Q i (eqNeg b).1 * Q j (eqNeg b).1 := by ring
                  _ = -(hM.eigenvalues (eqNeg b).1 * Q i (eqNeg b).1 * Q j (eqNeg b).1) := by
                      rw [hsq]; ring
            _ = ∑ x : {k : Fin N // k ∈ negSet},
                  -(hM.eigenvalues x.1 * Q i x.1 * Q j x.1) :=
                Fintype.sum_equiv eqNeg _ _ fun _ => rfl
            _ = ∑ k ∈ negSet, -(hM.eigenvalues k * Q i k * Q j k) :=
                Finset.sum_coe_sort negSet (fun k => -(hM.eigenvalues k * Q i k * Q j k))
        · intro b _ hnot
          have hge : ¬ (b : ℕ) < rMinus := fun hlt =>
            hnot (Finset.mem_image.mpr ⟨⟨b.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp [VStar, hge]
      rw [hUsum, hVsum, sub_neg_eq_add]
      have hdisj : Disjoint posSet negSet := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        linarith
      rw [← Finset.sum_union hdisj]
      symm
      calc ∑ k : Fin N, Q i k * hM.eigenvalues k * Q j k
          = ∑ k : Fin N, hM.eigenvalues k * Q i k * Q j k :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ posSet ∪ negSet, hM.eigenvalues k * Q i k * Q j k := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, not_or, not_lt] at hk
            have h0 : hM.eigenvalues k = 0 := le_antisymm hk.1 hk.2
            simp [h0]
    have hM0_eq : (stackedMatrix (UStar, VStar))ᵀ * J * stackedMatrix (UStar, VStar) = M₀ := by
      rw [← hmap]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg, neg_mul, indefSymMap, Matrix.sub_apply,
        sub_eq_add_neg, Finset.sum_neg_distrib]
      rfl
    have hge : rPlus + rMinus ≤ stackedRank (UStar, VStar) := by
      rw [← hSig.rank_eq, ← hM0_eq]
      exact Matrix.rank_mul_le_right _ _
    have hle : stackedRank (UStar, VStar) ≤ rPlus + rMinus := by
      let E : Matrix (Fin p ⊕ Fin q) (Fin rPlus ⊕ Fin rMinus) ℝ := Matrix.of fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl a' => if (a : ℕ) = a'.1 then 1 else 0
        | Sum.inr b, Sum.inr b' => if (b : ℕ) = b'.1 then 1 else 0
        | _, _ => 0
      let B : Matrix (Fin rPlus ⊕ Fin rMinus) (Fin N) ℝ := Matrix.of fun y j =>
        match y with
        | Sum.inl a => UStar ⟨a.1, lt_of_lt_of_le a.2 hrp⟩ j
        | Sum.inr b => VStar ⟨b.1, lt_of_lt_of_le b.2 hrm⟩ j
      have hfac : stackedMatrix (UStar, VStar) = E * B := by
        ext x j
        cases x with
        | inl a =>
          change UStar a j = (E * B) (Sum.inl a) j
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, E, B, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, add_zero]
          by_cases ha : (a : ℕ) < rPlus
          · rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin rPlus)]
            · simp
            · intro k _ hk
              have hne : (a : ℕ) ≠ k.1 := fun h => hk (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h0 : UStar a j = 0 := by simp [UStar, ha]
            rw [h0]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : (a : ℕ) ≠ k.1 := by omega
            simp [hne]
        | inr b =>
          change VStar b j = (E * B) (Sum.inr b) j
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, E, B, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add]
          by_cases hb : (b : ℕ) < rMinus
          · rw [Finset.sum_eq_single (⟨b.1, hb⟩ : Fin rMinus)]
            · simp
            · intro k _ hk
              have hne : (b : ℕ) ≠ k.1 := fun h => hk (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h0 : VStar b j = 0 := by simp [VStar, hb]
            rw [h0]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : (b : ℕ) ≠ k.1 := by omega
            simp [hne]
      calc stackedRank (UStar, VStar) = (E * B).rank := by rw [stackedRank, hfac]
        _ ≤ B.rank := Matrix.rank_mul_le_right E B
        _ ≤ Module.finrank ℝ (Fin rPlus ⊕ Fin rMinus → ℝ) := Submodule.finrank_le _
        _ = rPlus + rMinus := by simp [Fintype.card_sum]
    omega

/-! ### 2. Closedness of rank-bounded matrix strata -/

/-- The set of real `m × n` matrices of rank at most `k` is closed. -/
theorem isClosed_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (k : ℕ) :
    IsClosed {A : Matrix m n ℝ | A.rank ≤ k} := by
  have hcompl : {A : Matrix m n ℝ | A.rank ≤ k}ᶜ =
      ⋃ V : Matrix n (Fin (k + 1)) ℝ, {A : Matrix m n ℝ | ((A * V)ᵀ * (A * V)).det ≠ 0} := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
    constructor
    · intro hlt
      have hge : k + 1 ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) := hlt
      let bRange := Module.finBasis ℝ (LinearMap.range A.mulVecLin)
      let eSub : Fin (k + 1) → Fin (Module.finrank ℝ (LinearMap.range A.mulVecLin)) :=
        fun j => ⟨j.1, lt_of_lt_of_le j.2 hge⟩
      have heSub : Function.Injective eSub :=
        fun a b h => Fin.ext (by simpa [eSub] using congr_arg Fin.val h)
      have hlift : ∀ j : Fin (k + 1), ∃ v : n → ℝ, A.mulVec v = (bRange (eSub j)).1 := fun j =>
        (bRange (eSub j)).2
      choose v hv using hlift
      let V : Matrix n (Fin (k + 1)) ℝ := Matrix.of fun i j => v j i
      refine ⟨V, ?_⟩
      have hAV_cols : (A * V).col = fun j : Fin (k + 1) => (bRange (eSub j)).1 := by
        funext j i
        have := congr_fun (hv j) i
        simpa [V, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      have hlin : LinearIndependent ℝ (A * V).col := by
        rw [hAV_cols]
        have h1 : LinearIndependent ℝ (fun j : Fin (k + 1) => bRange (eSub j)) :=
          bRange.linearIndependent.comp eSub heSub
        exact h1.map' (Submodule.subtype _) (Submodule.ker_subtype _)
      have hrank_AV : (A * V).rank = k + 1 := by
        rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hlin, Fintype.card_fin]
      have hrank_gram : ((A * V)ᵀ * (A * V)).rank = k + 1 := by
        rw [Matrix.rank_transpose_mul_self, hrank_AV]
      by_contra hdet0
      have hker : LinearMap.ker (Matrix.toLin' ((A * V)ᵀ * (A * V))) ≠ ⊥ := by
        rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin']
        exact hdet0
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.toLin' ((A * V)ᵀ * (A * V)))) := by
        by_contra hle0
        have h0 : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' ((A * V)ᵀ * (A * V)))) = 0 := by omega
        exact hker (Submodule.finrank_eq_zero.mp h0)
      have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' ((A * V)ᵀ * (A * V)))
      have htop : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := by simp
      have hrr : Module.finrank ℝ (LinearMap.range (Matrix.toLin' ((A * V)ᵀ * (A * V)))) = k + 1 := by
        have hlin_eq : Matrix.toLin' ((A * V)ᵀ * (A * V)) = ((A * V)ᵀ * (A * V)).mulVecLin :=
          LinearMap.ext fun y => Matrix.toLin'_apply _ y
        rw [hlin_eq]
        exact hrank_gram
      omega
    · rintro ⟨V, hdet⟩
      have h1 : ((A * V)ᵀ * (A * V)).rank = k + 1 := by
        simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
      have h2 : (A * V).rank = k + 1 := by
        rwa [Matrix.rank_transpose_mul_self] at h1
      have h3 : (A * V).rank ≤ A.rank := Matrix.rank_mul_le_left A V
      omega
  rw [← isOpen_compl_iff, hcompl]
  refine isOpen_iUnion fun V => ?_
  have hcont : Continuous (fun A : Matrix m n ℝ => ((A * V)ᵀ * (A * V)).det) := by
    have hentry : ∀ i j, Continuous (fun A : Matrix m n ℝ => A i j) := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    have hmul : Continuous fun A : Matrix m n ℝ => A * V := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun r _ => (hentry i r).mul continuous_const
    have hgram : Continuous fun A : Matrix m n ℝ => (A * V)ᵀ * (A * V) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun r _ =>
        (((continuous_apply i).comp (continuous_apply r)).comp hmul).mul
          (((continuous_apply j).comp (continuous_apply r)).comp hmul)
    exact hgram.matrix_det
  exact isOpen_ne.preimage hcont

/-! ### 3. Elementary `O(p, q)` Witt completion and zero-fiber rank classification -/

/-- Indefinite signature metric matrix `J_{p,q} = diag(I_p, -I_q)` on `Fin p ⊕ Fin q`. -/
def stdJ (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1))

lemma stdJ_transpose (p q : ℕ) : (stdJ p q)ᵀ = stdJ p q := by simp [stdJ]

lemma stdJ_mul_self (p q : ℕ) : stdJ p q * stdJ p q = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; cases x <;> simp [stdJ]
  · simp [stdJ, hxy]

lemma stackedMatrix_transpose_mul_J_mul {p q N : ℕ}
    (W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    (stackedMatrix W)ᵀ * stdJ p q * stackedMatrix W = indefSymMap W.1 W.2 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stdJ, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg, neg_mul, indefSymMap, Matrix.sub_apply,
    sub_eq_add_neg, Finset.sum_neg_distrib]
  rfl

lemma abs_det_eq_one_of_J_orth {p q : ℕ} {L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hL : Lᵀ * stdJ p q * L = stdJ p q) : |L.det| = 1 := by
  have hJdet : (stdJ p q).det ≠ 0 := by
    rw [stdJ, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => by cases x <;> norm_num
  have h1 := congr_arg Matrix.det hL
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have hsq : L.det ^ 2 = 1 := by
    have : L.det ^ 2 * (stdJ p q).det = 1 * (stdJ p q).det := by linarith
    exact mul_right_cancel₀ hJdet this
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

/-- Elementary `O(p, q)` Witt completion: for any zero `W` of `stdInertiaMatrix N r₊ r₋`,
there exists `L ∈ O(p, q)` (`Lᵀ J L = J`, `|det L| = 1`) transforming `stackedMatrix W` to
canonical frame form (standard positive/negative basis vectors in the first `r` columns and
zero top `r₊`/`r₋` rows in the last `N - r` columns). -/
theorem witt_completion_std {p q N rPlus rMinus : ℕ}
    (hrp : rPlus ≤ p) (hrm : rMinus ≤ q) (hrN : rPlus + rMinus ≤ N)
    {W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hZero : indefSymMap W.1 W.2 = stdInertiaMatrix N rPlus rMinus) :
    ∃ L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ,
      Lᵀ * stdJ p q * L = stdJ p q ∧
      |L.det| = 1 ∧
      (∀ (j : Fin N) (hj : (j : ℕ) < rPlus) (x : Fin p ⊕ Fin q),
        (L * stackedMatrix W) x j = if x = Sum.inl ⟨j.1, lt_of_lt_of_le hj hrp⟩ then 1 else 0) ∧
      (∀ (j : Fin N) (hj1 : rPlus ≤ (j : ℕ)) (hj2 : (j : ℕ) < rPlus + rMinus) (x : Fin p ⊕ Fin q),
        (L * stackedMatrix W) x j =
          if x = Sum.inr ⟨j.1 - rPlus, by omega⟩ then 1 else 0) ∧
      (∀ (j : Fin N), rPlus + rMinus ≤ (j : ℕ) →
        (∀ (i : Fin p), (i : ℕ) < rPlus → (L * stackedMatrix W) (Sum.inl i) j = 0) ∧
        (∀ (i : Fin q), (i : ℕ) < rMinus → (L * stackedMatrix W) (Sum.inr i) j = 0)) := by
  classical
  set r := rPlus + rMinus
  set J := stdJ p q
  set M := stackedMatrix W
  have hMJM : Mᵀ * J * M = stdInertiaMatrix N rPlus rMinus := by
    rw [stackedMatrix_transpose_mul_J_mul, hZero]
  let W₁ : Matrix (Fin p ⊕ Fin q) (Fin r) ℝ :=
    Matrix.of fun x j => M x ⟨j.1, lt_of_lt_of_le j.2 hrN⟩
  let D₁ : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun j : Fin r => if (j : ℕ) < rPlus then (1 : ℝ) else -1
  have hD₁_sq : D₁ * D₁ = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : (i : ℕ) < rPlus <;> simp [D₁, h]
    · simp [D₁, hij]
  have hW₁_gram : W₁ᵀ * J * W₁ = D₁ := by
    ext i j
    have h := congr_fun (congr_fun hMJM ⟨i.1, lt_of_lt_of_le i.2 hrN⟩)
      ⟨j.1, lt_of_lt_of_le j.2 hrN⟩
    have h1 : (W₁ᵀ * J * W₁) i j =
        (Mᵀ * J * M) ⟨i.1, lt_of_lt_of_le i.2 hrN⟩ ⟨j.1, lt_of_lt_of_le j.2 hrN⟩ := by
      simp [W₁, Matrix.mul_apply]
    rw [h1, h]
    by_cases hij : i = j
    · subst hij
      have hlt : (i : ℕ) < rPlus + rMinus := i.2
      by_cases hi : (i : ℕ) < rPlus <;> simp [D₁, stdInertiaMatrix, hi, hlt]
    · have hne : (⟨i.1, lt_of_lt_of_le i.2 hrN⟩ : Fin N) ≠ ⟨j.1, lt_of_lt_of_le j.2 hrN⟩ :=
        fun heq => hij (Fin.ext (by simpa using congr_arg Fin.val heq))
      simp [D₁, stdInertiaMatrix, hij, hne]
  -- Projection `P = W₁ * D₁ * W₁ᵀ * J` onto `E = im(W₁)` along `E⊥ = ker(W₁ᵀ * J)`
  let Eperp : Submodule ℝ ((Fin p ⊕ Fin q) → ℝ) := LinearMap.ker (Matrix.toLin' (W₁ᵀ * J))
  let Pmat : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := W₁ * D₁ * W₁ᵀ * J
  have hP_W₁ : Pmat * W₁ = W₁ := by
    calc W₁ * D₁ * W₁ᵀ * J * W₁
        = W₁ * D₁ * (W₁ᵀ * J * W₁) := by simp [Matrix.mul_assoc]
      _ = W₁ * (D₁ * D₁) := by rw [hW₁_gram, Matrix.mul_assoc]
      _ = W₁ := by rw [hD₁_sq, Matrix.mul_one]
  have hW₁_inj : Function.Injective (Matrix.toLin' W₁) := by
    intro u v huv
    have h1 : (W₁ᵀ * J * W₁).mulVec u = (W₁ᵀ * J * W₁).mulVec v := by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at huv
      simp only [← Matrix.mulVec_mulVec, huv]
    rw [hW₁_gram] at h1
    have h2 := congr_arg D₁.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD₁_sq, Matrix.one_mulVec,
      Matrix.one_mulVec] at h2
  have hW₁J_surj : Function.Surjective (Matrix.toLin' (W₁ᵀ * J)) := by
    intro y
    refine ⟨(W₁ * D₁).mulVec y, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    calc (W₁ᵀ * J * (W₁ * D₁)).mulVec y
        = ((W₁ᵀ * J * W₁) * D₁).mulVec y := by simp [Matrix.mul_assoc]
      _ = (D₁ * D₁).mulVec y := by rw [hW₁_gram]
      _ = y := by rw [hD₁_sq, Matrix.one_mulVec]
  have hdim_Eperp : Module.finrank ℝ Eperp = (p - rPlus) + (q - rMinus) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (W₁ᵀ * J))
    have hrange : LinearMap.range (Matrix.toLin' (W₁ᵀ * J)) = ⊤ :=
      LinearMap.range_eq_top.mpr hW₁J_surj
    rw [hrange, finrank_top] at hnull
    have hd1 : Module.finrank ℝ ((Fin p ⊕ Fin q) → ℝ) = p + q := by
      simp [Fintype.card_sum]
    have hd2 : Module.finrank ℝ (Fin r → ℝ) = r := by simp
    rw [hd1, hd2] at hnull
    change r + Module.finrank ℝ Eperp = p + q at hnull
    omega
  set m := (p - rPlus) + (q - rMinus)
  let bE : Module.Basis (Fin m) ℝ Eperp := Module.finBasisOfFinrankEq ℝ Eperp hdim_Eperp
  let Bmat : Matrix (Fin p ⊕ Fin q) (Fin m) ℝ := Matrix.of fun x k => (bE k).1 x
  let Smat : Matrix (Fin m) (Fin m) ℝ := Bmatᵀ * J * Bmat
  have hJt : Jᵀ = J := stdJ_transpose p q
  have hS_herm : Smat.IsHermitian := by
    change Smatᵀ = Smat
    simp only [Smat, Matrix.transpose_mul, Matrix.transpose_transpose, hJt, Matrix.mul_assoc]
  -- Nondegeneracy of `Smat` on `Eperp`
  have hS_inj : ∀ c : Fin m → ℝ, Smat.mulVec c = 0 → c = 0 := by
    intro c hc
    set v : (Fin p ⊕ Fin q) → ℝ := Bmat.mulVec c
    have hv_mem : v ∈ Eperp := by
      have hv_sum : v = (∑ k : Fin m, c k • bE k).1 := by
        funext x
        simp only [v, Bmat, Matrix.mulVec, dotProduct, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum,
          SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hv_sum]; exact (∑ k : Fin m, c k • bE k).2
    have hJv_perp_E : (W₁ᵀ * J).mulVec v = 0 := hv_mem
    have hJv_perp_B : (Bmatᵀ * J).mulVec v = 0 := by
      simpa [Smat, v, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hc
    have hJv_zero : J.mulVec v = 0 := by
      have hdot_all : ∀ w : (Fin p ⊕ Fin q) → ℝ, dotProduct w (J.mulVec v) = 0 := by
        intro w
        set w1 : (Fin p ⊕ Fin q) → ℝ := Pmat.mulVec w
        set w2 : (Fin p ⊕ Fin q) → ℝ := w - w1
        have hw2_mem : w2 ∈ Eperp := by
          change (W₁ᵀ * J).mulVec (w - Pmat.mulVec w) = 0
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
          have hcomp : W₁ᵀ * J * Pmat = W₁ᵀ * J := by
            calc W₁ᵀ * J * (W₁ * D₁ * W₁ᵀ * J)
                = (W₁ᵀ * J * W₁) * D₁ * W₁ᵀ * J := by simp [Matrix.mul_assoc]
              _ = (D₁ * D₁) * W₁ᵀ * J := by rw [hW₁_gram, Matrix.mul_assoc]
              _ = W₁ᵀ * J := by rw [hD₁_sq, Matrix.one_mul]
          rw [hcomp, sub_self]
        have hw1_dot : dotProduct w1 (J.mulVec v) = 0 := by
          have : w1 = W₁.mulVec ((D₁ * W₁ᵀ * J).mulVec w) := by
            simp [w1, Pmat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [this]
          have htr : dotProduct (W₁.mulVec ((D₁ * W₁ᵀ * J).mulVec w)) (J.mulVec v) =
              dotProduct ((D₁ * W₁ᵀ * J).mulVec w) (W₁ᵀ.mulVec (J.mulVec v)) := by
            symm
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          rw [htr, Matrix.mulVec_mulVec, hJv_perp_E, dotProduct_zero]
        have hw2_dot : dotProduct w2 (J.mulVec v) = 0 := by
          let coords := bE.repr ⟨w2, hw2_mem⟩
          have hw2_eq : w2 = Bmat.mulVec coords := by
            have hsum := bE.sum_repr ⟨w2, hw2_mem⟩
            have hval := congr_arg Subtype.val hsum
            funext x
            have hx := congr_fun hval x
            change (⟨w2, hw2_mem⟩ : Eperp).1 x = (Bmat.mulVec coords) x
            rw [← hx]
            simp only [Bmat, Matrix.mulVec, dotProduct, Matrix.of_apply, coords,
              AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun k _ => mul_comm _ _
          rw [hw2_eq]
          have htr : dotProduct (Bmat.mulVec coords) (J.mulVec v) =
              dotProduct coords (Bmatᵀ.mulVec (J.mulVec v)) := by
            symm
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          rw [htr, Matrix.mulVec_mulVec, hJv_perp_B, dotProduct_zero]
        have hdecomp : w = w1 + w2 := by simp [w2]
        rw [hdecomp, add_dotProduct, hw1_dot, hw2_dot, add_zero]
      have h0 := hdot_all (J.mulVec v)
      funext x
      have hsum : ∑ y : Fin p ⊕ Fin q, (J.mulVec v y) ^ 2 = 0 := by
        simpa [dotProduct, sq] using h0
      have hsq : (J.mulVec v x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hsum x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hsq
    have hv_zero : v = 0 := by
      calc v = (J * J).mulVec v := by rw [stdJ_mul_self, Matrix.one_mulVec]
        _ = J.mulVec (J.mulVec v) := (Matrix.mulVec_mulVec v J J).symm
        _ = 0 := by rw [hJv_zero, Matrix.mulVec_zero]
    have hsum0 : ∑ k : Fin m, c k • bE k = 0 := by
      apply Subtype.ext
      funext x
      have hx := congr_fun hv_zero x
      simp only [v, Bmat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hx
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      rw [← hx]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact funext fun k => by
      have := Fintype.linearIndependent_iff.mp bE.linearIndependent c hsum0 k
      exact this
  -- Diagonalize `Smat` using `spectral_inertia_signature`
  let sPos := Finset.univ.filter fun k : Fin m => 0 < hS_herm.eigenvalues k
  let sNeg := Finset.univ.filter fun k : Fin m => hS_herm.eigenvalues k < 0
  have hS_sig := spectral_inertia_signature hS_herm
  have hS_rank : Smat.rank = m := by
    have hker : LinearMap.ker (Matrix.toLin' Smat) = ⊥ :=
      LinearMap.ker_eq_bot'.mpr hS_inj
    have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Smat)
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnull
    exact hnull
  have hS_sum : sPos.card + sNeg.card = m := by
    rw [← hS_sig.rank_eq, hS_rank]
  rcases hS_sig with ⟨_, Gs, hGs, hGs_eq⟩
  -- Build a full congruence of `J` from `W₁` and `Bmat * Gs` to determine `sPos.card = p - rPlus`
  let BG : Matrix (Fin p ⊕ Fin q) (Fin m) ℝ := Bmat * Gs
  have hBG_gram : BGᵀ * J * BG = stdInertiaMatrix m sPos.card sNeg.card := by
    calc (Bmat * Gs)ᵀ * J * (Bmat * Gs)
        = Gsᵀ * (Bmatᵀ * J * Bmat) * Gs := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = stdInertiaMatrix m sPos.card sNeg.card := hGs_eq
  have hW₁_BG_orth : W₁ᵀ * J * BG = 0 := by
    ext i k
    have hB_orth : W₁ᵀ * J * Bmat = 0 := by
      ext a b
      have hb : (W₁ᵀ * J).mulVec (bE b).1 = 0 := (bE b).2
      have hba := congr_fun hb a
      simpa [Bmat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hba
    calc (W₁ᵀ * J * (Bmat * Gs)) i k
        = ((W₁ᵀ * J * Bmat) * Gs) i k := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hB_orth, Matrix.zero_mul]; rfl
  -- Combine `W₁` and `BG` into an invertible `(p + q) × (p + q)` matrix `C0`
  have hdim_sum : r + m = p + q := by omega
  let ePQ : Fin (p + q) ≃ Fin p ⊕ Fin q := finSumFinEquiv.symm
  let eRM : Fin (p + q) ≃ Fin r ⊕ Fin m := (finCongr hdim_sum.symm).trans finSumFinEquiv.symm
  -- First compute `sPos.card = p - rPlus` and `sNeg.card = q - rMinus` via Sylvester on `J`
  let ePosNeg : Fin (p + q) ≃ (Fin rPlus ⊕ Fin sPos.card) ⊕ (Fin rMinus ⊕ Fin sNeg.card) :=
    (finCongr (show p + q = (rPlus + sPos.card) + (rMinus + sNeg.card) by omega)).trans
      (finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm))
  let C0 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := Matrix.of fun row col =>
    match ePosNeg col with
    | Sum.inl (Sum.inl a) => W₁ (ePQ row) ⟨a.1, by omega⟩
    | Sum.inl (Sum.inr a) => BG (ePQ row) ⟨a.1, by omega⟩
    | Sum.inr (Sum.inl b) => W₁ (ePQ row) ⟨rPlus + b.1, by omega⟩
    | Sum.inr (Sum.inr b) => BG (ePQ row) ⟨sPos.card + b.1, by omega⟩
  let Jfin : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := stdInertiaMatrix (p + q) p q
  have hJfin_eq : ∀ x y : Fin (p + q), Jfin x y = J (ePQ x) (ePQ y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Jfin, stdInertiaMatrix, J, stdJ, Matrix.diagonal_apply, ↓reduceIte]
      by_cases hx : (x : ℕ) < p
      · have he : ePQ x = Sum.inl ⟨x.1, hx⟩ := by
          apply ePQ.symm.injective; rw [Equiv.symm_apply_apply]; apply Fin.ext; simp [ePQ]
        simp [hx, he]
      · have hx2 : (x : ℕ) < p + q := x.2
        have he : ePQ x = Sum.inr ⟨x.1 - p, by omega⟩ := by
          apply ePQ.symm.injective; rw [Equiv.symm_apply_apply]; apply Fin.ext; simp [ePQ]; omega
        simp [hx, hx2, he]
    · simp [Jfin, stdInertiaMatrix, J, stdJ, hxy, ePQ.injective.ne hxy]
  have hC0_gram : C0ᵀ * Jfin * C0 =
      stdInertiaMatrix (p + q) (rPlus + sPos.card) (rMinus + sNeg.card) := by
    have hBG_W₁_orth : BGᵀ * J * W₁ = 0 := by
      have h := congr_arg Matrix.transpose hW₁_BG_orth
      simpa [Matrix.transpose_mul, hJt, Matrix.mul_assoc] using h
    have hdot : ∀ c₁ c₂ : Fin (p + q),
        (C0ᵀ * Jfin * C0) c₁ c₂ =
          ∑ x : Fin p ⊕ Fin q, (J x x) * (C0 (ePQ.symm x) c₁) * (C0 (ePQ.symm x) c₂) := by
      intro c₁ c₂
      have hmul : (C0ᵀ * Jfin * C0) c₁ c₂ =
          ∑ r : Fin (p + q), Jfin r r * C0 r c₁ * C0 r c₂ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Jfin, stdInertiaMatrix,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [hmul]
      refine (Fintype.sum_equiv ePQ.symm _ _ fun x => ?_).symm
      rw [hJfin_eq, Equiv.apply_symm_apply]
    have hW₁_entry : ∀ i j : Fin r,
        ∑ x : Fin p ⊕ Fin q, J x x * W₁ x i * W₁ x j = D₁ i j := by
      intro i j
      have h := congr_fun (congr_fun hW₁_gram i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    have hBG_entry : ∀ i j : Fin m,
        ∑ x : Fin p ⊕ Fin q, J x x * BG x i * BG x j =
          stdInertiaMatrix m sPos.card sNeg.card i j := by
      intro i j
      have h := congr_fun (congr_fun hBG_gram i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    have hcross1 : ∀ i : Fin r, ∀ j : Fin m,
        ∑ x : Fin p ⊕ Fin q, J x x * W₁ x i * BG x j = 0 := by
      intro i j
      have h := congr_fun (congr_fun hW₁_BG_orth i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    have hcross2 : ∀ i : Fin m, ∀ j : Fin r,
        ∑ x : Fin p ⊕ Fin q, J x x * BG x i * W₁ x j = 0 := by
      intro i j
      have h := congr_fun (congr_fun hBG_W₁_orth i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    ext c₁ c₂
    rw [hdot]
    have hdiag_val : ∀ c : Fin (p + q),
        ((c : ℕ) < rPlus + sPos.card ↔ (ePosNeg c).isLeft) := by
      intro c
      constructor
      · intro hlt
        by_cases h1 : (c : ℕ) < rPlus
        · have : ePosNeg c = Sum.inl (Sum.inl ⟨c.1, h1⟩) := by
            apply ePosNeg.symm.injective; rw [Equiv.symm_apply_apply]; apply Fin.ext; simp [ePosNeg]
          simp [this]
        · have : ePosNeg c = Sum.inl (Sum.inr ⟨c.1 - rPlus, by omega⟩) := by
            apply ePosNeg.symm.injective; rw [Equiv.symm_apply_apply]; apply Fin.ext; simp [ePosNeg]; omega
          simp [this]
      · intro hL
        rcases h : ePosNeg c with (a | a) | (b | b)
        · have hc := congr_arg ePosNeg.symm h
          rw [Equiv.symm_apply_apply] at hc
          have hv := congr_arg Fin.val hc
          simp [ePosNeg] at hv; omega
        · have hc := congr_arg ePosNeg.symm h
          rw [Equiv.symm_apply_apply] at hc
          have hv := congr_arg Fin.val hc
          simp [ePosNeg] at hv; omega
        · simp [h] at hL
        · simp [h] at hL
    rcases h1 : ePosNeg c₁ with (a₁ | a₁) | (b₁ | b₁) <;>
    rcases h2 : ePosNeg c₂ with (a₂ | a₂) | (b₂ | b₂) <;>
    simp only [C0, Matrix.of_apply, Equiv.apply_symm_apply, h1, h2]
    · rw [hW₁_entry]
      by_cases hc : c₁ = c₂
      · subst hc
        have hlt : (c₁ : ℕ) < rPlus + sPos.card := (hdiag_val c₁).mpr (by simp [h1])
        have ha : a₁ = a₂ := by
          have := h1.symm.trans h2; injection this with h'; injection h'
        subst ha
        simp [D₁, stdInertiaMatrix, a₁.2, hlt]
      · have ha : a₁ ≠ a₂ := fun heq => hc (ePosNeg.injective (by rw [h1, h2, heq]))
        have hne : (⟨a₁.1, by omega⟩ : Fin r) ≠ ⟨a₂.1, by omega⟩ :=
          fun heq => ha (Fin.ext (by simpa using congr_arg Fin.val heq))
        simp [D₁, stdInertiaMatrix, hc, hne]
    · rw [hcross1]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hW₁_entry]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      have hne' : (⟨a₁.1, by omega⟩ : Fin r) ≠ ⟨rPlus + b₂.1, by omega⟩ :=
        fun heq => by have := congr_arg Fin.val heq; dsimp at this; omega
      simp [D₁, stdInertiaMatrix, hne, hne']
    · rw [hcross1]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hcross2]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hBG_entry]
      by_cases hc : c₁ = c₂
      · subst hc
        have hlt : (c₁ : ℕ) < rPlus + sPos.card := (hdiag_val c₁).mpr (by simp [h1])
        have ha : a₁ = a₂ := by
          have := h1.symm.trans h2; injection this with h'; injection h'
        subst ha
        simp [stdInertiaMatrix, a₁.2, hlt]
      · have ha : a₁ ≠ a₂ := fun heq => hc (ePosNeg.injective (by rw [h1, h2, heq]))
        have hne : (⟨a₁.1, by omega⟩ : Fin m) ≠ ⟨a₂.1, by omega⟩ :=
          fun heq => ha (Fin.ext (by simpa using congr_arg Fin.val heq))
        simp [stdInertiaMatrix, hc, hne]
    · rw [hcross2]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hBG_entry]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      have hne' : (⟨a₁.1, by omega⟩ : Fin m) ≠ ⟨sPos.card + b₂.1, by omega⟩ :=
        fun heq => by have := congr_arg Fin.val heq; dsimp at this; omega
      simp [stdInertiaMatrix, hne, hne']
    · rw [hW₁_entry]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      have hne' : (⟨rPlus + b₁.1, by omega⟩ : Fin r) ≠ ⟨a₂.1, by omega⟩ :=
        fun heq => by have := congr_arg Fin.val heq; dsimp at this; omega
      simp [D₁, stdInertiaMatrix, hne, hne']
    · rw [hcross1]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hW₁_entry]
      by_cases hc : c₁ = c₂
      · subst hc
        have hnlt : ¬ (c₁ : ℕ) < rPlus + sPos.card := by
          intro hlt; have := (hdiag_val c₁).mp hlt; simp [h1] at this
        have hlt2 : (c₁ : ℕ) < (rPlus + sPos.card) + (rMinus + sNeg.card) := by omega
        have hb : b₁ = b₂ := by
          have := h1.symm.trans h2; injection this with h'; injection h'
        subst hb
        have hge : ¬ rPlus + b₁.1 < rPlus := by omega
        simp [D₁, stdInertiaMatrix, hnlt, hlt2, hge]
      · have hb : b₁ ≠ b₂ := fun heq => hc (ePosNeg.injective (by rw [h1, h2, heq]))
        have hne : (⟨rPlus + b₁.1, by omega⟩ : Fin r) ≠ ⟨rPlus + b₂.1, by omega⟩ :=
          fun heq => hb (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
        simp [D₁, stdInertiaMatrix, hc, hne]
    · rw [hcross1]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hcross2]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hBG_entry]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      have hne' : (⟨sPos.card + b₁.1, by omega⟩ : Fin m) ≠ ⟨a₂.1, by omega⟩ :=
        fun heq => by have := congr_arg Fin.val heq; dsimp at this; omega
      simp [stdInertiaMatrix, hne, hne']
    · rw [hcross2]
      have hne : c₁ ≠ c₂ := fun heq => by rw [heq, h2] at h1; cases h1
      simp [stdInertiaMatrix, hne]
    · rw [hBG_entry]
      by_cases hc : c₁ = c₂
      · subst hc
        have hnlt : ¬ (c₁ : ℕ) < rPlus + sPos.card := by
          intro hlt; have := (hdiag_val c₁).mp hlt; simp [h1] at this
        have hlt2 : (c₁ : ℕ) < (rPlus + sPos.card) + (rMinus + sNeg.card) := by omega
        have hb : b₁ = b₂ := by
          have := h1.symm.trans h2; injection this with h'; injection h'
        subst hb
        have hge : ¬ sPos.card + b₁.1 < sPos.card := by omega
        have hltm : sPos.card + b₁.1 < sPos.card + sNeg.card := by omega
        simp [stdInertiaMatrix, hnlt, hlt2, hge, hltm]
      · have hb : b₁ ≠ b₂ := fun heq => hc (ePosNeg.injective (by rw [h1, h2, heq]))
        have hne : (⟨sPos.card + b₁.1, by omega⟩ : Fin m) ≠ ⟨sPos.card + b₂.1, by omega⟩ :=
          fun heq => hb (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
        simp [stdInertiaMatrix, hc, hne]
  have hC0_det : IsUnit C0.det := by
    have hdet_rhs : (stdInertiaMatrix (p + q) (rPlus + sPos.card) (rMinus + sNeg.card)).det ≠ 0 := by
      rw [stdInertiaMatrix, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      have hk : (k : ℕ) < (rPlus + sPos.card) + (rMinus + sNeg.card) := by omega
      split_ifs <;> norm_num
    have h1 := congr_arg Matrix.det hC0_gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    rw [isUnit_iff_ne_zero]
    intro h0; rw [h0, zero_mul, zero_mul] at h1; exact hdet_rhs h1.symm
  have hSigJ1 : HasRealInertiaSignature Jfin p q :=
    ⟨le_rfl, 1, by simp, by simp [Jfin]⟩
  have hSigJ2 : HasRealInertiaSignature Jfin (rPlus + sPos.card) (rMinus + sNeg.card) :=
    ⟨by omega, C0, hC0_det, hC0_gram⟩
  obtain ⟨hP_eq, hQ_eq⟩ := sylvester_inertia_unique hSigJ1 hSigJ2
  have hsPos_eq : sPos.card = p - rPlus := by omega
  have hsNeg_eq : sNeg.card = q - rMinus := by omega
  -- Now construct `C : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ` with `Cᵀ * J * C = J`
  -- directly putting `rPlus` columns of `W₁` into `inl (0..rPlus-1)`, `sPos.card` columns of `BG`
  -- into `inl (rPlus..p-1)`, `rMinus` columns of `W₁` into `inr (0..rMinus-1)`, and `sNeg.card`
  -- columns of `BG` into `inr (rMinus..q-1)`.
  let C : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.of fun x y =>
    match y with
    | Sum.inl i =>
      if hi : (i : ℕ) < rPlus then W₁ x ⟨i.1, by omega⟩
      else BG x ⟨i.1 - rPlus, by omega⟩
    | Sum.inr j =>
      if hj : (j : ℕ) < rMinus then W₁ x ⟨rPlus + j.1, by omega⟩
      else BG x ⟨sPos.card + (j.1 - rMinus), by omega⟩
  have hC_gram : Cᵀ * J * C = J := by
    -- Express `C` via `C0` conjugated by the permutation `ePQ` (and block reindexing)
    have hW₁_entry : ∀ i j : Fin r,
        ∑ x : Fin p ⊕ Fin q, J x x * W₁ x i * W₁ x j = D₁ i j := by
      intro i j
      have h := congr_fun (congr_fun hW₁_gram i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    have hBG_entry : ∀ i j : Fin m,
        ∑ x : Fin p ⊕ Fin q, J x x * BG x i * BG x j =
          stdInertiaMatrix m sPos.card sNeg.card i j := by
      intro i j
      have h := congr_fun (congr_fun hBG_gram i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    have hBG_W₁_orth : BGᵀ * J * W₁ = 0 := by
      have h := congr_arg Matrix.transpose hW₁_BG_orth
      simpa [Matrix.transpose_mul, hJt, Matrix.mul_assoc] using h
    have hcross1 : ∀ i : Fin r, ∀ j : Fin m,
        ∑ x : Fin p ⊕ Fin q, J x x * W₁ x i * BG x j = 0 := by
      intro i j
      have h := congr_fun (congr_fun hW₁_BG_orth i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    have hcross2 : ∀ i : Fin m, ∀ j : Fin r,
        ∑ x : Fin p ⊕ Fin q, J x x * BG x i * W₁ x j = 0 := by
      intro i j
      have h := congr_fun (congr_fun hBG_W₁_orth i) j
      simp only [J, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => by
        simp only [J, stdJ, Matrix.diagonal_apply, ↓reduceIte]; ring
    ext y₁ y₂
    have hmul : (Cᵀ * J * C) y₁ y₂ = ∑ x : Fin p ⊕ Fin q, J x x * C x y₁ * C x y₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J, stdJ, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul]
    rcases y₁ with i₁ | j₁ <;> rcases y₂ with i₂ | j₂
    · simp only [C, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [hW₁_entry]
        by_cases heq : i₁ = i₂
        · subst heq; simp [D₁, J, stdJ, h1]
        · have hne : (⟨i₁.1, by omega⟩ : Fin r) ≠ ⟨i₂.1, by omega⟩ :=
            fun h => heq (Fin.ext (by simpa using congr_arg Fin.val h))
          simp [D₁, J, stdJ, heq, hne]
      · rw [hcross1]
        have hne : i₁ ≠ i₂ := fun h => by subst h; exact h2 h1
        simp [J, stdJ, hne]
      · rw [hcross2]
        have hne : i₁ ≠ i₂ := fun h => by subst h; exact h1 h2
        simp [J, stdJ, hne]
      · rw [hBG_entry]
        by_cases heq : i₁ = i₂
        · subst heq
          have hlt : i₁.1 - rPlus < sPos.card := by omega
          simp [stdInertiaMatrix, J, stdJ, hlt]
        · have hne : (⟨i₁.1 - rPlus, by omega⟩ : Fin m) ≠ ⟨i₂.1 - rPlus, by omega⟩ :=
            fun h => heq (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          simp [stdInertiaMatrix, J, stdJ, heq, hne]
    · simp only [C, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [hW₁_entry]
        have hne : (⟨i₁.1, by omega⟩ : Fin r) ≠ ⟨rPlus + j₂.1, by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        simp [D₁, J, stdJ, hne]
      · rw [hcross1]; simp [J, stdJ]
      · rw [hcross2]; simp [J, stdJ]
      · rw [hBG_entry]
        have hne : (⟨i₁.1 - rPlus, by omega⟩ : Fin m) ≠ ⟨sPos.card + (j₂.1 - rMinus), by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        simp [stdInertiaMatrix, J, stdJ, hne]
    · simp only [C, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [hW₁_entry]
        have hne : (⟨rPlus + j₁.1, by omega⟩ : Fin r) ≠ ⟨i₂.1, by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        simp [D₁, J, stdJ, hne]
      · rw [hcross1]; simp [J, stdJ]
      · rw [hcross2]; simp [J, stdJ]
      · rw [hBG_entry]
        have hne : (⟨sPos.card + (j₁.1 - rMinus), by omega⟩ : Fin m) ≠ ⟨i₂.1 - rPlus, by omega⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        simp [stdInertiaMatrix, J, stdJ, hne]
    · simp only [C, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [hW₁_entry]
        by_cases heq : j₁ = j₂
        · subst heq
          have hge : ¬ rPlus + j₁.1 < rPlus := by omega
          simp [D₁, J, stdJ, hge]
        · have hne : (⟨rPlus + j₁.1, by omega⟩ : Fin r) ≠ ⟨rPlus + j₂.1, by omega⟩ :=
            fun h => heq (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          simp [D₁, J, stdJ, heq, hne]
      · rw [hcross1]
        have hne : j₁ ≠ j₂ := fun h => by subst h; exact h2 h1
        simp [J, stdJ, hne]
      · rw [hcross2]
        have hne : j₁ ≠ j₂ := fun h => by subst h; exact h1 h2
        simp [J, stdJ, hne]
      · rw [hBG_entry]
        by_cases heq : j₁ = j₂
        · subst heq
          have hge : ¬ sPos.card + (j₁.1 - rMinus) < sPos.card := by omega
          have hlt : sPos.card + (j₁.1 - rMinus) < sPos.card + sNeg.card := by omega
          simp [stdInertiaMatrix, J, stdJ, hge, hlt]
        · have hne : (⟨sPos.card + (j₁.1 - rMinus), by omega⟩ : Fin m) ≠
              ⟨sPos.card + (j₂.1 - rMinus), by omega⟩ :=
            fun h => heq (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          simp [stdInertiaMatrix, J, stdJ, heq, hne]
  -- Define `L := J * Cᵀ * J` (which equals `C⁻¹` since `Cᵀ * J * C = J` and `J² = 1`!)
  let L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := J * Cᵀ * J
  have hLC : L * C = 1 := by
    calc (J * Cᵀ * J) * C = J * (Cᵀ * J * C) := by simp [Matrix.mul_assoc]
      _ = J * J := by rw [hC_gram]
      _ = 1 := stdJ_mul_self p q
  have hCL : C * L = 1 := mul_eq_one_comm.mp hLC
  have hL_gram : Lᵀ * J * L = J := by
    calc Lᵀ * J * L = Lᵀ * (Cᵀ * J * C) * L := by rw [hC_gram]
      _ = (C * L)ᵀ * J * (C * L) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J := by rw [hCL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨L, hL_gram, abs_det_eq_one_of_J_orth hL_gram, ?_, ?_, ?_⟩
  · -- Columns `j < rPlus`: `M · j = C · (Sum.inl ⟨j, _⟩)` so `(L * M) x j = (L * C) x (inl j) = δ`
    intro j hj x
    have hcol : ∀ z, M z j = C z (Sum.inl ⟨j.1, lt_of_lt_of_le hj hrp⟩) := fun z => by
      simp [C, W₁, hj]
    calc (L * M) x j = ∑ z, L x z * M z j := rfl
      _ = ∑ z, L x z * C z (Sum.inl ⟨j.1, lt_of_lt_of_le hj hrp⟩) :=
          Finset.sum_congr rfl fun z _ => by rw [hcol z]
      _ = (L * C) x (Sum.inl ⟨j.1, lt_of_lt_of_le hj hrp⟩) := rfl
      _ = if x = Sum.inl ⟨j.1, lt_of_lt_of_le hj hrp⟩ then 1 else 0 := by
          rw [hLC]; simp [Matrix.one_apply]
  · -- Columns `rPlus ≤ j < rPlus + rMinus`: `M · j = C · (Sum.inr ⟨j - rPlus, _⟩)`
    intro j hj1 hj2 x
    have hcol : ∀ z, M z j = C z (Sum.inr ⟨j.1 - rPlus, by omega⟩) := fun z => by
      have hlt : j.1 - rPlus < rMinus := by omega
      have heq : (⟨rPlus + (j.1 - rPlus), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      simp [C, W₁, hlt, heq]
    calc (L * M) x j = ∑ z, L x z * M z j := rfl
      _ = ∑ z, L x z * C z (Sum.inr ⟨j.1 - rPlus, by omega⟩) :=
          Finset.sum_congr rfl fun z _ => by rw [hcol z]
      _ = (L * C) x (Sum.inr ⟨j.1 - rPlus, by omega⟩) := rfl
      _ = if x = Sum.inr ⟨j.1 - rPlus, by omega⟩ then 1 else 0 := by
          rw [hLC]; simp [Matrix.one_apply]
  · -- Columns `rPlus + rMinus ≤ j`: `(L * M) = J * Cᵀ * J * M`, rows `< rPlus` / `< rMinus` vanish!
    intro j hj
    have hLM : L * M = J * (Cᵀ * J * M) := by simp [L, Matrix.mul_assoc]
    constructor
    · intro i hi
      have hcol : ∀ z, C z (Sum.inl i) = M z ⟨i.1, by omega⟩ := fun z => by
        simp [C, W₁, hi]
      have h0 : (Cᵀ * J * M) (Sum.inl i) j = 0 := by
        have h1 : (Cᵀ * J * M) (Sum.inl i) j = (Mᵀ * J * M) ⟨i.1, by omega⟩ j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun w _ => by rw [hcol w]
        rw [h1, hMJM]
        have hne : (⟨i.1, by omega⟩ : Fin N) ≠ j := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [stdInertiaMatrix, hne]
      rw [hLM, Matrix.mul_apply, Finset.sum_eq_single (Sum.inl i)]
      · rw [h0, mul_zero]
      · intro x _ hx; simp [J, stdJ, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i hi
      have hcol : ∀ z, C z (Sum.inr i) = M z ⟨rPlus + i.1, by omega⟩ := fun z => by
        simp [C, W₁, hi]
      have h0 : (Cᵀ * J * M) (Sum.inr i) j = 0 := by
        have h1 : (Cᵀ * J * M) (Sum.inr i) j = (Mᵀ * J * M) ⟨rPlus + i.1, by omega⟩ j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun w _ => by rw [hcol w]
        rw [h1, hMJM]
        have hne : (⟨rPlus + i.1, by omega⟩ : Fin N) ≠ j := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [stdInertiaMatrix, hne]
      rw [hLM, Matrix.mul_apply, Finset.sum_eq_single (Sum.inr i)]
      · rw [h0, mul_zero]
      · intro x _ hx; simp [J, stdJ, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Rank of a block-diagonal matrix `fromBlocks I_r 0 0 B` equals `r + B.rank`. -/
lemma rank_fromBlocks_one_zero {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} (B : Matrix m n ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 B).rank = r + B.rank := by
  let A := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) n ℝ)
    (0 : Matrix m (Fin r) ℝ) B
  let e : (Fin r ⊕ m → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) × (m → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin r) m ℝ ℝ
  have hrange : Submodule.map e.toLinearMap (LinearMap.range A.mulVecLin) =
      Submodule.prod (⊤ : Submodule ℝ (Fin r → ℝ)) (LinearMap.range B.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_top,
      true_and]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      refine ⟨fun j => z (Sum.inr j), ?_⟩
      have hv := congr_arg Prod.snd hz
      funext i
      have hvi := congr_fun hv i
      simpa [e, A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hvi
    · rintro ⟨w, hw⟩
      refine ⟨A.mulVec (Sum.elim u w), ⟨Sum.elim u w, rfl⟩, ?_⟩
      apply Prod.ext
      · funext i
        simp [e, A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
          ite_mul, one_mul, zero_mul]
      · funext i
        have hi := congr_fun hw i
        simpa [e, A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
  let eProd : ↥(Submodule.prod (⊤ : Submodule ℝ (Fin r → ℝ)) (LinearMap.range B.mulVecLin)) ≃ₗ[ℝ]
      (Fin r → ℝ) × ↥(LinearMap.range B.mulVecLin) := {
    toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
    invFun := fun y => ⟨(y.1, y.2.1), ⟨trivial, y.2.2⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      Module.finrank ℝ (Submodule.map e.toLinearMap (LinearMap.range A.mulVecLin)) :=
    (LinearEquiv.finrank_map_eq e _).symm
  rw [Matrix.rank, h1, hrange, LinearEquiv.finrank_eq eProd, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin]
  rfl

/-- If `Tᵀ * T = Sᵀ * S` for real matrices `T, S`, then `stackedRank (T, S) = T.rank = S.rank`. -/
lemma stackedRank_eq_of_gram_eq {p q n : ℕ}
    (T : Matrix (Fin p) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ)
    (hEq : Tᵀ * T = Sᵀ * S) :
    stackedRank (T, S) = T.rank ∧ T.rank = S.rank := by
  have hTS : T.rank = S.rank := by
    rw [← Matrix.rank_transpose_mul_self T, hEq, Matrix.rank_transpose_mul_self S]
  have hgram : (stackedMatrix (T, S))ᵀ * stackedMatrix (T, S) = (2 : ℝ) • (Tᵀ * T) := by
    ext i j
    have hij := congr_fun (congr_fun hEq i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type] at hij ⊢
    change (∑ k, T k i * T k j) + (∑ k, S k i * S k j) = 2 * ∑ k, T k i * T k j
    linarith
  have hrank_2 : ((2 : ℝ) • (Tᵀ * T)).rank = (Tᵀ * T).rank := by
    have hmul : (2 : ℝ) • (Tᵀ * T) = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (Tᵀ * T) := by
      simp
    rw [hmul]
    refine Matrix.rank_mul_eq_right_of_isUnit_det _ _ ?_
    rw [isUnit_iff_ne_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    positivity
  have hstack : stackedRank (T, S) = T.rank := by
    unfold stackedRank
    rw [← Matrix.rank_transpose_mul_self, hgram, hrank_2, Matrix.rank_transpose_mul_self]
  exact ⟨hstack, hTS⟩

/-- Theorem 1A (Rank Classification of the Zero Fiber): for any real symmetric target `M₀` of
inertia `(r₊, r₋)` with `r₊ ≤ p`, `r₋ ≤ q`, every real zero `W` satisfies
`r ≤ rank(W) ≤ r + min (min (p - r₊) (q - r₋)) (N - r)`, and every integer `s ∈ {0, ..., k}`
is attained by a zero of stacked rank `r + s`. -/
theorem nonzeroTarget_zero_rank_classification {p q N rPlus rMinus : ℕ}
    (_hpq : 1 ≤ p + q) (_hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus) :
    (∀ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      indefSymMap W.1 W.2 = M₀ →
        rPlus + rMinus ≤ stackedRank W ∧
        stackedRank W ≤ rPlus + rMinus +
          min (min (p - rPlus) (q - rMinus)) (N - (rPlus + rMinus))) ∧
    (∀ s : ℕ, s ≤ min (min (p - rPlus) (q - rMinus)) (N - (rPlus + rMinus)) →
      ∃ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
        indefSymMap W.1 W.2 = M₀ ∧ stackedRank W = rPlus + rMinus + s) := by
  rcases hSig with ⟨hrN, G, hG, hGeq⟩
  set r := rPlus + rMinus
  set p' := p - rPlus
  set q' := q - rMinus
  set N' := N - r
  have hrank_G : ∀ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      stackedRank (W.1 * G, W.2 * G) = stackedRank W := by
    intro W
    have hmul : stackedMatrix (W.1 * G, W.2 * G) = stackedMatrix W * G := by
      ext x j; cases x <;> rfl
    unfold stackedRank
    rw [hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG]
  have hmap_G : ∀ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      indefSymMap (W.1 * G) (W.2 * G) = Gᵀ * indefSymMap W.1 W.2 * G := by
    intro W
    simp [indefSymMap, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  constructor
  · -- Part 1: every zero has `r ≤ stackedRank W ≤ r + min (min p' q') N'`
    intro W hZero
    let WG := (W.1 * G, W.2 * G)
    have hWG_zero : indefSymMap WG.1 WG.2 = stdInertiaMatrix N rPlus rMinus := by
      rw [hmap_G, hZero, hGeq]
    obtain ⟨L, hL_gram, hL_abs, hcolP, hcolN, hcolR⟩ := witt_completion_std hrp hrm hrN hWG_zero
    have hL_unit : IsUnit L.det := by
      rw [isUnit_iff_ne_zero]; intro h0; rw [h0] at hL_abs; norm_num at hL_abs
    set LW := L * stackedMatrix WG
    have hrank_eq : stackedRank W = LW.rank := by
      rw [← hrank_G W]
      unfold stackedRank
      exact (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL_unit).symm
    let T : Matrix (Fin p') (Fin N') ℝ :=
      Matrix.of fun i j => LW (Sum.inl ⟨rPlus + i.1, by omega⟩) ⟨r + j.1, by omega⟩
    let S : Matrix (Fin q') (Fin N') ℝ :=
      Matrix.of fun i j => LW (Sum.inr ⟨rMinus + i.1, by omega⟩) ⟨r + j.1, by omega⟩
    -- Reindex `LW` into block-diagonal form `fromBlocks I_r 0 0 (stackedMatrix (T, S))`
    let eRow : Fin r ⊕ (Fin p' ⊕ Fin q') ≃ Fin p ⊕ Fin q := {
      toFun := fun x => match x with
        | Sum.inl k =>
          if hk : (k : ℕ) < rPlus then Sum.inl ⟨k.1, by omega⟩
          else Sum.inr ⟨k.1 - rPlus, by omega⟩
        | Sum.inr (Sum.inl i) => Sum.inl ⟨rPlus + i.1, by omega⟩
        | Sum.inr (Sum.inr j) => Sum.inr ⟨rMinus + j.1, by omega⟩
      invFun := fun y => match y with
        | Sum.inl i =>
          if hi : (i : ℕ) < rPlus then Sum.inl ⟨i.1, by omega⟩
          else Sum.inr (Sum.inl ⟨i.1 - rPlus, by omega⟩)
        | Sum.inr j =>
          if hj : (j : ℕ) < rMinus then Sum.inl ⟨rPlus + j.1, by omega⟩
          else Sum.inr (Sum.inr ⟨j.1 - rMinus, by omega⟩)
      left_inv := fun x => by
        rcases x with k | (i | j)
        · by_cases hk : (k : ℕ) < rPlus
          · simp [hk]
          · have hlt : k.1 - rPlus < rMinus := by omega
            simp only [hk, ↓reduceDIte, hlt]
            congr 1; apply Fin.ext; simp only []; omega
        · have hge : ¬ rPlus + i.1 < rPlus := by omega
          simp only [hge, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only []; omega
        · have hge : ¬ rMinus + j.1 < rMinus := by omega
          simp only [hge, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only []; omega
      right_inv := fun y => by
        rcases y with i | j
        · by_cases hi : (i : ℕ) < rPlus
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; simp only []; omega
        · by_cases hj : (j : ℕ) < rMinus
          · have hge : ¬ rPlus + j.1 < rPlus := by omega
            simp only [hj, ↓reduceDIte, hge]
            congr 1; apply Fin.ext; simp only []; omega
          · simp only [hj, ↓reduceDIte]; congr 1; apply Fin.ext; simp only []; omega
    }
    let eCol : Fin r ⊕ Fin N' ≃ Fin N :=
      finSumFinEquiv.trans (finCongr (by omega))
    have heCol_inl : ∀ c : Fin r, (eCol (Sum.inl c) : ℕ) = c.1 := fun c => by simp [eCol]
    have heCol_inr : ∀ d : Fin N', (eCol (Sum.inr d) : ℕ) = r + d.1 := fun d => by simp [eCol]
    have hreidx : LW.submatrix eRow eCol =
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 (stackedMatrix (T, S)) := by
      ext x y
      rcases x with k | (i | j) <;> rcases y with c | d
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        by_cases hc : (c : ℕ) < rPlus
        · have hcN : ((eCol (Sum.inl c) : Fin N) : ℕ) < rPlus := by rw [heCol_inl]; exact hc
          rw [hcolP (eCol (Sum.inl c)) hcN]
          by_cases hk : (k : ℕ) < rPlus
          · simp only [eRow, Equiv.coe_fn_mk, hk, ↓reduceDIte, Sum.inl.injEq]
            by_cases hkc : k = c
            · subst hkc; simp [eCol]
            · have hne : (⟨k.1, by omega⟩ : Fin p) ≠ ⟨(eCol (Sum.inl c)).1, by omega⟩ := by
                intro heq; apply hkc; apply Fin.ext
                have := congr_arg Fin.val heq; simp only [heCol_inl] at this; exact this
              simp [hkc, hne]
          · have hkc : k ≠ c := fun h => by subst h; exact hk hc
            simp [eRow, hk, hkc]
        · have hcN1 : rPlus ≤ ((eCol (Sum.inl c) : Fin N) : ℕ) := by rw [heCol_inl]; omega
          have hcN2 : ((eCol (Sum.inl c) : Fin N) : ℕ) < rPlus + rMinus := by rw [heCol_inl]; exact c.2
          rw [hcolN (eCol (Sum.inl c)) hcN1 hcN2]
          by_cases hk : (k : ℕ) < rPlus
          · have hkc : k ≠ c := fun h => by subst h; exact hc hk
            simp [eRow, hk, hkc]
          · simp only [eRow, Equiv.coe_fn_mk, hk, ↓reduceDIte, Sum.inr.injEq]
            by_cases hkc : k = c
            · subst hkc; simp [eCol]
            · have hne : (⟨k.1 - rPlus, by omega⟩ : Fin q) ≠
                  ⟨(eCol (Sum.inl c)).1 - rPlus, by omega⟩ := by
                intro heq; apply hkc; apply Fin.ext
                have hv : k.1 - rPlus = (eCol (Sum.inl c)).1 - rPlus := congr_arg Fin.val heq
                rw [heCol_inl] at hv; omega
              simp [hkc, hne]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hdN : rPlus + rMinus ≤ ((eCol (Sum.inr d) : Fin N) : ℕ) := by rw [heCol_inr]; omega
        by_cases hk : (k : ℕ) < rPlus
        · simp only [eRow, Equiv.coe_fn_mk, hk, ↓reduceDIte]
          exact (hcolR (eCol (Sum.inr d)) hdN).1 ⟨k.1, by omega⟩ hk
        · simp only [eRow, Equiv.coe_fn_mk, hk, ↓reduceDIte]
          exact (hcolR (eCol (Sum.inr d)) hdN).2 ⟨k.1 - rPlus, by omega⟩ (by show k.1 - rPlus < rMinus; omega)
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        by_cases hc : (c : ℕ) < rPlus
        · have hcN : ((eCol (Sum.inl c) : Fin N) : ℕ) < rPlus := by rw [heCol_inl]; exact hc
          rw [hcolP (eCol (Sum.inl c)) hcN]
          have hne : (⟨rPlus + i.1, by omega⟩ : Fin p) ≠ ⟨(eCol (Sum.inl c)).1, by omega⟩ := by
            intro heq; have hv : rPlus + i.1 = (eCol (Sum.inl c)).1 := congr_arg Fin.val heq
            rw [heCol_inl] at hv; omega
          simp [eRow, hne]
        · have hcN1 : rPlus ≤ ((eCol (Sum.inl c) : Fin N) : ℕ) := by rw [heCol_inl]; omega
          have hcN2 : ((eCol (Sum.inl c) : Fin N) : ℕ) < rPlus + rMinus := by rw [heCol_inl]; exact c.2
          rw [hcolN (eCol (Sum.inl c)) hcN1 hcN2]
          simp [eRow]
      · change LW (Sum.inl ⟨rPlus + i.1, _⟩) (eCol (Sum.inr d)) = T i d
        have hd_eq : eCol (Sum.inr d) = ⟨r + d.1, by omega⟩ := Fin.ext (heCol_inr d)
        rw [hd_eq]; rfl
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        by_cases hc : (c : ℕ) < rPlus
        · have hcN : ((eCol (Sum.inl c) : Fin N) : ℕ) < rPlus := by rw [heCol_inl]; exact hc
          rw [hcolP (eCol (Sum.inl c)) hcN]
          simp [eRow]
        · have hcN1 : rPlus ≤ ((eCol (Sum.inl c) : Fin N) : ℕ) := by rw [heCol_inl]; omega
          have hcN2 : ((eCol (Sum.inl c) : Fin N) : ℕ) < rPlus + rMinus := by rw [heCol_inl]; exact c.2
          rw [hcolN (eCol (Sum.inl c)) hcN1 hcN2]
          have hne : (⟨rMinus + j.1, by omega⟩ : Fin q) ≠
              ⟨(eCol (Sum.inl c)).1 - rPlus, by omega⟩ := by
            intro heq; have hv : rMinus + j.1 = (eCol (Sum.inl c)).1 - rPlus := congr_arg Fin.val heq
            rw [heCol_inl] at hv; omega
          simp [eRow, hne]
      · change LW (Sum.inr ⟨rMinus + j.1, _⟩) (eCol (Sum.inr d)) = S j d
        have hd_eq : eCol (Sum.inr d) = ⟨r + d.1, by omega⟩ := Fin.ext (heCol_inr d)
        rw [hd_eq]; rfl
    have hLW_rank : LW.rank = r + stackedRank (T, S) := by
      rw [← Matrix.rank_submatrix LW eRow eCol, hreidx, rank_fromBlocks_one_zero]
      rfl
    have hTS_gram : Tᵀ * T = Sᵀ * S := by
      have hLWJ : LWᵀ * stdJ p q * LW = stdInertiaMatrix N rPlus rMinus := by
        calc (L * stackedMatrix WG)ᵀ * stdJ p q * (L * stackedMatrix WG)
            = (stackedMatrix WG)ᵀ * (Lᵀ * stdJ p q * L) * stackedMatrix WG := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = stdInertiaMatrix N rPlus rMinus := by
              rw [hL_gram, stackedMatrix_transpose_mul_J_mul, hWG_zero]
      ext a b
      have h0 := congr_fun (congr_fun hLWJ ⟨r + a.1, by omega⟩) ⟨r + b.1, by omega⟩
      have h0_rhs : stdInertiaMatrix N rPlus rMinus ⟨r + a.1, by omega⟩ ⟨r + b.1, by omega⟩ = 0 := by
        simp only [stdInertiaMatrix, Matrix.diagonal_apply]
        split_ifs with heq h1 h2
        · omega
        · omega
        · rfl
        · rfl
      rw [h0_rhs] at h0
      have hsum_eq : (LWᵀ * stdJ p q * LW) ⟨r + a.1, by omega⟩ ⟨r + b.1, by omega⟩ =
          (Tᵀ * T) a b - (Sᵀ * S) a b := by
        have htop_a := hcolR ⟨r + a.1, by omega⟩ (by simp [r])
        have htop_b := hcolR ⟨r + b.1, by omega⟩ (by simp [r])
        simp only [Matrix.mul_apply, Matrix.transpose_apply, stdJ, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg, sub_eq_add_neg]
        congr 1
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            (fun i : Fin p' => (⟨rPlus + i.1, by omega⟩ : Fin p))))]
          · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
                have hv : rPlus + x.1 = rPlus + y.1 := congr_arg Fin.val h; omega))]
            refine Finset.sum_congr rfl fun i _ => by simp [T]
          · intro i _ hnot
            have hi : (i : ℕ) < rPlus := by
              by_contra hge
              apply hnot
              exact Finset.mem_image.mpr ⟨⟨i.1 - rPlus, by omega⟩, Finset.mem_univ _,
                Fin.ext (by show rPlus + (i.1 - rPlus) = i.1; omega)⟩
            simp [htop_a.1 i hi]
        · rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            (fun j : Fin q' => (⟨rMinus + j.1, by omega⟩ : Fin q))))]
          · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
                have hv : rMinus + x.1 = rMinus + y.1 := congr_arg Fin.val h; omega))]
            refine Finset.sum_congr rfl fun j _ => by simp [S]
          · intro j _ hnot
            have hj : (j : ℕ) < rMinus := by
              by_contra hge
              apply hnot
              exact Finset.mem_image.mpr ⟨⟨j.1 - rMinus, by omega⟩, Finset.mem_univ _,
                Fin.ext (by show rMinus + (j.1 - rMinus) = j.1; omega)⟩
            simp [htop_a.2 j hj]
      rw [hsum_eq] at h0
      linarith
    obtain ⟨hTS_stack, hTS_eq⟩ := stackedRank_eq_of_gram_eq T S hTS_gram
    have hle_p' : T.rank ≤ p' := T.rank_le_height
    have hle_q' : T.rank ≤ q' := hTS_eq ▸ S.rank_le_height
    have hle_N' : T.rank ≤ N' := T.rank_le_width
    rw [hrank_eq, hLW_rank, hTS_stack]
    omega
  · -- Part 2: every `s ≤ min (min p' q') N'` is realized by an explicit zero of rank `r + s`
    intro s hs
    have hsp' : s ≤ p' := le_trans hs ((min_le_left _ _).trans (min_le_left _ _))
    have hsq' : s ≤ q' := le_trans hs ((min_le_left _ _).trans (min_le_right _ _))
    have hsN' : s ≤ N' := le_trans hs (min_le_right _ _)
    let U₀ : Matrix (Fin p) (Fin N) ℝ := Matrix.of fun i j =>
      if (i : ℕ) < rPlus ∧ (j : ℕ) = i.1 then 1
      else if rPlus ≤ (i : ℕ) ∧ (i : ℕ) < rPlus + s ∧ (j : ℕ) = r + (i.1 - rPlus) then 1
      else 0
    let V₀ : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun i j =>
      if (i : ℕ) < rMinus ∧ (j : ℕ) = rPlus + i.1 then 1
      else if rMinus ≤ (i : ℕ) ∧ (i : ℕ) < rMinus + s ∧ (j : ℕ) = r + (i.1 - rMinus) then 1
      else 0
    have hU_prod : ∀ j₁ j₂ : Fin N, ∑ i : Fin p, U₀ i j₁ * U₀ i j₂ =
        if j₁ = j₂ ∧ ((j₁ : ℕ) < rPlus ∨ (r ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) < r + s)) then 1 else 0 := by
      intro j₁ j₂
      by_cases h1 : (j₁ : ℕ) < rPlus
      · rw [Finset.sum_eq_single (⟨j₁.1, by omega⟩ : Fin p)]
        · by_cases hjeq : j₁ = j₂
          · subst hjeq; simp [U₀, h1]
          · have hne : j₂.1 ≠ j₁.1 := fun h => hjeq (Fin.ext h.symm)
            simp [U₀, h1, hjeq, hne]
        · intro i _ hi
          have hne : j₁.1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
          have hnot2 : ¬ (rPlus ≤ (i : ℕ) ∧ (i : ℕ) < rPlus + s ∧ (j₁ : ℕ) = r + (i.1 - rPlus)) := by
            omega
          simp [U₀, hne, hnot2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h2 : r ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) < r + s
        · rw [Finset.sum_eq_single (⟨rPlus + (j₁.1 - r), by omega⟩ : Fin p)]
          · have hnot1 : ¬ rPlus + (j₁.1 - r) < rPlus := by omega
            have hcond : rPlus ≤ rPlus + (j₁.1 - r) ∧ rPlus + (j₁.1 - r) < rPlus + s := by omega
            by_cases hjeq : j₁ = j₂
            · subst hjeq; simp [U₀, hnot1, hcond, h2]
            · have hne : j₂.1 ≠ r + (j₁.1 - r) := fun h => hjeq (Fin.ext (by omega))
              simp [U₀, hnot1, hcond, hjeq, hne]
          · intro i _ hi
            have hnot1 : ¬ ((i : ℕ) < rPlus ∧ (j₁ : ℕ) = i.1) := by omega
            have hnot2 : ¬ (rPlus ≤ (i : ℕ) ∧ (i : ℕ) < rPlus + s ∧ (j₁ : ℕ) = r + (i.1 - rPlus)) := by
              intro ⟨ha, hb, hc⟩
              apply hi; apply Fin.ext; show i.1 = rPlus + (j₁.1 - r); omega
            simp [U₀, hnot1, hnot2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hzero : ∀ i : Fin p, U₀ i j₁ = 0 := fun i => by
            have hnot1 : ¬ ((i : ℕ) < rPlus ∧ (j₁ : ℕ) = i.1) := by omega
            have hnot2 : ¬ (rPlus ≤ (i : ℕ) ∧ (i : ℕ) < rPlus + s ∧ (j₁ : ℕ) = r + (i.1 - rPlus)) := by
              omega
            simp [U₀, hnot1, hnot2]
          simp [hzero, h1, h2]
    have hV_prod : ∀ j₁ j₂ : Fin N, ∑ i : Fin q, V₀ i j₁ * V₀ i j₂ =
        if j₁ = j₂ ∧ ((rPlus ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) < r) ∨ (r ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) < r + s))
        then 1 else 0 := by
      intro j₁ j₂
      by_cases h1 : rPlus ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) < r
      · rw [Finset.sum_eq_single (⟨j₁.1 - rPlus, by omega⟩ : Fin q)]
        · have hlt : j₁.1 - rPlus < rMinus := by omega
          have hj1eq : rPlus + (j₁.1 - rPlus) = j₁.1 := by omega
          by_cases hjeq : j₁ = j₂
          · subst hjeq; simp [V₀, hlt, hj1eq, h1]
          · have hne : j₂.1 ≠ j₁.1 := fun h => hjeq (Fin.ext h.symm)
            have hnot2 : ¬ rMinus ≤ j₁.1 - rPlus := by omega
            simp [V₀, hlt, hj1eq, hjeq, hne, hnot2]
        · intro i _ hi
          have hnot1 : ¬ ((i : ℕ) < rMinus ∧ (j₁ : ℕ) = rPlus + i.1) := by
            intro ⟨_, hc⟩; apply hi; apply Fin.ext; show i.1 = j₁.1 - rPlus; omega
          have hnot2 : ¬ (rMinus ≤ (i : ℕ) ∧ (i : ℕ) < rMinus + s ∧ (j₁ : ℕ) = r + (i.1 - rMinus)) := by
            omega
          simp [V₀, hnot1, hnot2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h2 : r ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) < r + s
        · rw [Finset.sum_eq_single (⟨rMinus + (j₁.1 - r), by omega⟩ : Fin q)]
          · have hnot1 : ¬ rMinus + (j₁.1 - r) < rMinus := by omega
            have hcond : rMinus ≤ rMinus + (j₁.1 - r) ∧ rMinus + (j₁.1 - r) < rMinus + s := by omega
            by_cases hjeq : j₁ = j₂
            · subst hjeq; simp [V₀, hnot1, hcond, h2]
            · have hne : j₂.1 ≠ r + (j₁.1 - r) := fun h => hjeq (Fin.ext (by omega))
              simp [V₀, hnot1, hcond, hjeq, hne]
          · intro i _ hi
            have hnot1 : ¬ ((i : ℕ) < rMinus ∧ (j₁ : ℕ) = rPlus + i.1) := by omega
            have hnot2 : ¬ (rMinus ≤ (i : ℕ) ∧ (i : ℕ) < rMinus + s ∧ (j₁ : ℕ) = r + (i.1 - rMinus)) := by
              intro ⟨ha, hb, hc⟩; apply hi; apply Fin.ext; show i.1 = rMinus + (j₁.1 - r); omega
            simp [V₀, hnot1, hnot2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hzero : ∀ i : Fin q, V₀ i j₁ = 0 := fun i => by
            have hnot1 : ¬ ((i : ℕ) < rMinus ∧ (j₁ : ℕ) = rPlus + i.1) := by omega
            have hnot2 : ¬ (rMinus ≤ (i : ℕ) ∧ (i : ℕ) < rMinus + s ∧ (j₁ : ℕ) = r + (i.1 - rMinus)) := by
              omega
            simp [V₀, hnot1, hnot2]
          simp [hzero, h1, h2]
    have hUV_zero : indefSymMap U₀ V₀ = stdInertiaMatrix N rPlus rMinus := by
      ext j₁ j₂
      simp only [indefSymMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        stdInertiaMatrix, Matrix.diagonal_apply]
      rw [hU_prod j₁ j₂, hV_prod j₁ j₂]
      by_cases hjeq : j₁ = j₂
      · subst hjeq
        by_cases h1 : (j₁ : ℕ) < rPlus
        · have hnot : ¬ r ≤ (j₁ : ℕ) := by omega
          have hnot2 : ¬ rPlus ≤ (j₁ : ℕ) := by omega
          simp [h1, hnot, hnot2]
        · by_cases h2 : (j₁ : ℕ) < r
          · have hnot : ¬ r ≤ (j₁ : ℕ) := by omega
            have hge : rPlus ≤ (j₁ : ℕ) := by omega
            simp [h1, h2, hnot, hge, r]
          · by_cases h3 : (j₁ : ℕ) < r + s
            · have hge : r ≤ (j₁ : ℕ) := by omega
              simp [h1, h2, h3, hge, r]
            · simp [h1, h2, h3, r]
      · simp [hjeq]
    have hUV_rank : stackedRank (U₀, V₀) = r + s := by
      have hgram : (stackedMatrix (U₀, V₀))ᵀ * stackedMatrix (U₀, V₀) =
          Matrix.diagonal fun j : Fin N =>
            if (j : ℕ) < r then (1 : ℝ)
            else if (j : ℕ) < r + s then 2
            else 0 := by
        ext j₁ j₂
        have hlhs : ((stackedMatrix (U₀, V₀))ᵀ * stackedMatrix (U₀, V₀)) j₁ j₂ =
            (∑ i : Fin p, U₀ i j₁ * U₀ i j₂) + (∑ i : Fin q, V₀ i j₁ * V₀ i j₂) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]
          rfl
        rw [hlhs, hU_prod j₁ j₂, hV_prod j₁ j₂, Matrix.diagonal_apply]
        by_cases hjeq : j₁ = j₂
        · subst hjeq
          by_cases h1 : (j₁ : ℕ) < rPlus
          · have hnot : ¬ r ≤ (j₁ : ℕ) := by omega
            have hnot2 : ¬ rPlus ≤ (j₁ : ℕ) := by omega
            have hltr : (j₁ : ℕ) < r := by omega
            simp [h1, hnot, hnot2, hltr]
          · by_cases h2 : (j₁ : ℕ) < r
            · have hnot : ¬ r ≤ (j₁ : ℕ) := by omega
              have hge : rPlus ≤ (j₁ : ℕ) := by omega
              simp [h1, h2, hnot, hge]
            · by_cases h3 : (j₁ : ℕ) < r + s
              · have hge : r ≤ (j₁ : ℕ) := by omega
                simp [h1, h2, h3, hge]; norm_num
              · simp [h1, h2, h3]
        · simp [hjeq]
      unfold stackedRank
      rw [← Matrix.rank_transpose_mul_self, hgram, Matrix.rank_diagonal, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun j : Fin N =>
          (if (j : ℕ) < r then (1 : ℝ) else if (j : ℕ) < r + s then 2 else 0) ≠ 0) =
          Finset.univ.filter fun j : Fin N => (j : ℕ) < r + s := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · constructor
          · intro _; omega
          · intro _; norm_num
        · constructor
          · intro _; exact h2
          · intro _; norm_num
        · simp only [ne_eq, not_true_eq_false, false_iff, not_lt]; omega
      rw [hfilt]
      let f : Fin (r + s) → Fin N := fun k => ⟨k.1, by omega⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congr_arg Fin.val h)
      have himg : Finset.univ.image f = Finset.univ.filter fun j : Fin N => (j : ℕ) < r + s := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        exact ⟨fun ⟨k, hk⟩ => hk ▸ k.2, fun hj => ⟨⟨j.1, hj⟩, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
    -- Transport back to `M₀` by `W = (U₀ * G⁻¹, V₀ * G⁻¹)`
    refine ⟨(U₀ * G⁻¹, V₀ * G⁻¹), ?_, ?_⟩
    · have hGinv_t : (G⁻¹)ᵀ * Gᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv G hG, Matrix.transpose_one]
      have hGinv_r : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
      have h1 : indefSymMap (U₀ * G⁻¹) (V₀ * G⁻¹) = (G⁻¹)ᵀ * indefSymMap U₀ V₀ * G⁻¹ := by
        simp [indefSymMap, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [h1, hUV_zero, ← hGeq]
      calc (G⁻¹)ᵀ * (Gᵀ * M₀ * G) * G⁻¹
          = ((G⁻¹)ᵀ * Gᵀ) * M₀ * (G * G⁻¹) := by simp [Matrix.mul_assoc]
        _ = M₀ := by rw [hGinv_t, hGinv_r]; simp
    · have hGinv_unit : IsUnit (G⁻¹).det := Matrix.isUnit_nonsing_inv_det G hG
      have hmul : stackedMatrix (U₀ * G⁻¹, V₀ * G⁻¹) = stackedMatrix (U₀, V₀) * G⁻¹ := by
        ext x j; cases x <;> rfl
      unfold stackedRank
      rw [hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hGinv_unit]
      exact hUV_rank

end IndefiniteSymmetricRlct
