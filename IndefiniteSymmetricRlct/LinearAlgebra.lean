/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.MatrixMeasure

/-!
# Householder Rotations, Division-Free Schur Square Root, and Block Loss Identities

Provides:
- Explicit orthogonal Householder alignment matrices `householderMat u` sending `u ↦ ‖u‖ e₀`
  with exact pure-algebra near-identity bound `‖(Q_u - I) z‖ ≤ 2 ‖u - e₀‖ ‖z‖` on `{u₀ ≥ 0}`.
- Rank-1 determinant identity `det(I + c v vᵀ) = 1 + c ‖v‖²`.
- Schur square root `B = I - (a²(1+γ))⁻¹ v vᵀ`, smooth on the positive-denominator pivot domain
  (`a > 0`, `γ > 0`, `a²(1 - γ²) = ‖v‖²`) and avoiding division by `‖v‖²` so it remains valid
  uniformly at `v = 0` and `q = 0`, satisfying `Bᵀ = B`, `B² = I - a⁻² v vᵀ`, `det B = γ`,
  explicit inverse `B⁻¹`, and operator/Frobenius distortion bounds.
- Exact block-matrix loss identities for both isotropic zero-target alignment and positive-pivot
  Schur elimination.
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open scoped Matrix

/-! ### 1. First basis vector and orthogonal preservation -/

/-- Standard first coordinate basis vector `e₀ ∈ ℝ^{p + 1}`. -/
def e0 (p : ℕ) : Fin (p + 1) → ℝ :=
  Pi.single 0 1

lemma e0_apply {p : ℕ} (i : Fin (p + 1)) : e0 p i = if i = 0 then 1 else 0 := by
  simp [e0, Pi.single_apply]

lemma vecNormSq_e0 (p : ℕ) : vecNormSq (e0 p) = 1 := by
  simp [vecNormSq, e0, Pi.single_apply]

lemma dotProduct_e0_left {p : ℕ} (v : Fin (p + 1) → ℝ) : dotProduct (e0 p) v = v 0 := by
  simp [dotProduct, e0, Pi.single_apply]

lemma dotProduct_e0_right {p : ℕ} (v : Fin (p + 1) → ℝ) : dotProduct v (e0 p) = v 0 := by
  simp [dotProduct, e0, Pi.single_apply]

lemma vecNormSq_orth_mulVec {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Qᵀ * Q = 1)
    (v : Fin m → ℝ) : vecNormSq (Q.mulVec v) = vecNormSq v := by
  rw [vecNormSq_eq_dotProduct, vecNormSq_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

lemma frobeniusSq_orth_mul {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin m) (Fin n) ℝ) : frobeniusSq (Q * M) = frobeniusSq M := by
  rw [frobeniusSq_eq_sum_cols, frobeniusSq_eq_sum_cols]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : (fun i => (Q * M) i j) = Q.mulVec (fun i => M i j) := by
    funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, vecNormSq_orth_mulVec Q hQ]

lemma frobeniusSq_mul_orth {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    frobeniusSq (M * Q) = frobeniusSq M := by
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQ' : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa using hQt
  rw [← frobeniusSq_transpose (M * Q), Matrix.transpose_mul, frobeniusSq_orth_mul Qᵀ hQ',
    frobeniusSq_transpose]

/-! ### 2. Explicit Householder rotation `householderMat` -/

/-- Sign-flip diagonal matrix `diag(-1, 1, ..., 1)` in dimension `p + 1`. -/
def flipFirstDiag (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (p + 1) => if i = 0 then (-1 : ℝ) else 1

lemma flipFirstDiag_transpose (p : ℕ) : (flipFirstDiag p)ᵀ = flipFirstDiag p := by
  simp [flipFirstDiag]

lemma flipFirstDiag_mul_self (p : ℕ) : flipFirstDiag p * flipFirstDiag p = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases h0 : i = 0 <;> simp [flipFirstDiag, h0]
  · simp [flipFirstDiag, hij]

lemma flipFirstDiag_mulVec_apply {p : ℕ} (v : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    (flipFirstDiag p).mulVec v i = if i = 0 then -(v 0) else v i := by
  simp only [flipFirstDiag, Matrix.mulVec_diagonal]
  split_ifs with h
  · subst h; ring
  · ring

lemma flipFirstDiag_mulVec_sub {p : ℕ} (v : Fin (p + 1) → ℝ) :
    (flipFirstDiag p).mulVec v = v - (2 * v 0) • e0 p := by
  funext i
  rw [flipFirstDiag_mulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Near-identity Householder rotation on the hemisphere `u 0 ≥ 0`, `u ≠ 0`:
`Q = D₀ (I - (2 / ‖h‖²) h hᵀ)` where `h = u + ‖u‖ e₀`. -/
noncomputable def householderPos {p : ℕ} (u : Fin (p + 1) → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  let a := Real.sqrt (vecNormSq u)
  let h := u + a • e0 p
  flipFirstDiag p * (1 - (2 / vecNormSq h) • Matrix.vecMulVec h h)

/-- Full orthogonal alignment matrix `householderMat u ∈ O(p + 1)` defined for every
`u : Fin (p + 1) → ℝ`, mapping `u ↦ ‖u‖ e₀` and agreeing with `householderPos u` on
`{u ≠ 0, 0 ≤ u 0}`. -/
noncomputable def householderMat {p : ℕ} (u : Fin (p + 1) → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  if u = 0 then 1
  else if 0 ≤ u 0 then householderPos u
  else -householderPos (-u)

lemma vecNormSq_vecMulVec_mulVec {m : ℕ} (h z : Fin m → ℝ) :
    (Matrix.vecMulVec h h).mulVec z = (dotProduct h z) • h := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma vecMulVec_mul_vecMulVec {m : ℕ} (h : Fin m → ℝ) :
    Matrix.vecMulVec h h * Matrix.vecMulVec h h = vecNormSq h • Matrix.vecMulVec h h := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, vecNormSq]
  calc ∑ k : Fin m, h i * h k * (h k * h j)
      = ∑ k : Fin m, (h k) ^ 2 * (h i * h j) := by
        refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = (∑ k : Fin m, (h k) ^ 2) * (h i * h j) := (Finset.sum_mul _ _ _).symm

lemma vecNormSq_householder_h {p : ℕ} {u : Fin (p + 1) → ℝ} :
    vecNormSq (u + Real.sqrt (vecNormSq u) • e0 p) =
      2 * Real.sqrt (vecNormSq u) * (Real.sqrt (vecNormSq u) + u 0) := by
  let a := Real.sqrt (vecNormSq u)
  have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
  calc vecNormSq (u + a • e0 p)
      = dotProduct (u + a • e0 p) (u + a • e0 p) := vecNormSq_eq_dotProduct _
    _ = dotProduct u u + 2 * a * dotProduct u (e0 p) + a ^ 2 * dotProduct (e0 p) (e0 p) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm (e0 p) u]
        ring
    _ = vecNormSq u + 2 * a * u 0 + a ^ 2 * 1 := by
        rw [← vecNormSq_eq_dotProduct, dotProduct_e0_right, ← vecNormSq_eq_dotProduct, vecNormSq_e0]
    _ = 2 * a * (a + u 0) := by nlinarith

lemma vecNormSq_householder_h_pos {p : ℕ} {u : Fin (p + 1) → ℝ} (hu : u ≠ 0) (hu0 : 0 ≤ u 0) :
    0 < vecNormSq (u + Real.sqrt (vecNormSq u) • e0 p) := by
  rw [vecNormSq_householder_h]
  have hns : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (mt vecNormSq_eq_zero.mp hu))
  have ha : 0 < Real.sqrt (vecNormSq u) := Real.sqrt_pos.mpr hns
  nlinarith

lemma householderPos_transpose_mul_self {p : ℕ} {u : Fin (p + 1) → ℝ} (hu : u ≠ 0) (hu0 : 0 ≤ u 0) :
    (householderPos u)ᵀ * householderPos u = 1 := by
  set a := Real.sqrt (vecNormSq u)
  set h := u + a • e0 p
  have hh : vecNormSq h ≠ 0 := (vecNormSq_householder_h_pos hu hu0).ne'
  set H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1 - (2 / vecNormSq h) • Matrix.vecMulVec h h
  have hHt : Hᵀ = H := by
    simp only [H, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec]
  have hH2 : H * H = 1 := by
    simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec]
    have hcoeff : (2 / vecNormSq h) * (2 / vecNormSq h) * vecNormSq h =
        2 / vecNormSq h + 2 / vecNormSq h := by
      field_simp [hh]; ring
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have hc : (2 / vecNormSq h) * (2 / vecNormSq h) * vecNormSq h * Matrix.vecMulVec h h i j =
        (2 / vecNormSq h + 2 / vecNormSq h) * Matrix.vecMulVec h h i j := by rw [hcoeff]
    linarith
  change (flipFirstDiag p * H)ᵀ * (flipFirstDiag p * H) = 1
  rw [Matrix.transpose_mul, flipFirstDiag_transpose, hHt, Matrix.mul_assoc,
    ← Matrix.mul_assoc (flipFirstDiag p), flipFirstDiag_mul_self, Matrix.one_mul, hH2]

lemma householderPos_mulVec_self {p : ℕ} {u : Fin (p + 1) → ℝ} (hu : u ≠ 0) (hu0 : 0 ≤ u 0) :
    (householderPos u).mulVec u = Real.sqrt (vecNormSq u) • e0 p := by
  set a := Real.sqrt (vecNormSq u)
  set h := u + a • e0 p
  have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
  have hh_pos : 0 < vecNormSq h := vecNormSq_householder_h_pos hu hu0
  have hh_eq : vecNormSq h = 2 * a * (a + u 0) := vecNormSq_householder_h
  have hdot : dotProduct h u = a * (a + u 0) := by
    simp only [h, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_e0_left,
      ← vecNormSq_eq_dotProduct]
    linarith [ha2]
  have hfrac : (2 / vecNormSq h) * dotProduct h u = 1 := by
    rw [hdot, hh_eq]
    have hden : 2 * a * (a + u 0) ≠ 0 := by rw [← hh_eq]; exact hh_pos.ne'
    calc 2 / (2 * a * (a + u 0)) * (a * (a + u 0))
        = (2 * a * (a + u 0)) / (2 * a * (a + u 0)) := by ring
      _ = 1 := div_self hden
  have hHu : (1 - (2 / vecNormSq h) • Matrix.vecMulVec h h).mulVec u = -(a • e0 p) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecNormSq_vecMulVec_mulVec,
      smul_smul, hfrac, one_smul]
    ext i
    simp only [h, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (flipFirstDiag p * (1 - (2 / vecNormSq h) • Matrix.vecMulVec h h)).mulVec u = a • e0 p
  rw [← Matrix.mulVec_mulVec, hHu]
  funext i
  rw [flipFirstDiag_mulVec_apply]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, e0_apply]
  split_ifs <;> simp

lemma householderMat_transpose_mul_self {p : ℕ} (u : Fin (p + 1) → ℝ) :
    (householderMat u)ᵀ * householderMat u = 1 := by
  unfold householderMat
  split_ifs with hu hu0
  · simp
  · exact householderPos_transpose_mul_self hu hu0
  · have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
    have hneg0 : 0 ≤ (-u) 0 := by simp; linarith
    simpa [Matrix.transpose_neg] using householderPos_transpose_mul_self hneg hneg0

lemma householderMat_mul_transpose_self {p : ℕ} (u : Fin (p + 1) → ℝ) :
    householderMat u * (householderMat u)ᵀ = 1 :=
  mul_eq_one_comm.mp (householderMat_transpose_mul_self u)

lemma householderMat_mulVec_self {p : ℕ} (u : Fin (p + 1) → ℝ) :
    (householderMat u).mulVec u = Real.sqrt (vecNormSq u) • e0 p := by
  unfold householderMat
  split_ifs with hu hu0
  · subst hu; simp
  · exact householderPos_mulVec_self hu hu0
  · have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
    have hneg0 : 0 ≤ (-u) 0 := by simp; linarith
    have h := householderPos_mulVec_self hneg hneg0
    rw [vecNormSq_neg] at h
    calc (-householderPos (-u)).mulVec u
        = (householderPos (-u)).mulVec (-u) := by simp [Matrix.neg_mulVec, Matrix.mulVec_neg]
      _ = Real.sqrt (vecNormSq u) • e0 p := h

lemma householderMat_eq_pos {p : ℕ} {u : Fin (p + 1) → ℝ} (hu : u ≠ 0) (hu0 : 0 ≤ u 0) :
    householderMat u = householderPos u := by
  simp [householderMat, hu, hu0]

/-- Pure-algebraic near-identity estimate: on `{u ≠ 0, 0 ≤ u 0}`,
`‖(Q_u - I) z‖² ≤ ‖u/‖u‖ - e₀‖² ‖z‖² ≤ (2 ‖u - e₀‖)² ‖z‖²`. -/
lemma householderPos_sub_one_mulVec_sq {p : ℕ} {u : Fin (p + 1) → ℝ}
    (hu : u ≠ 0) (hu0 : 0 ≤ u 0) (z : Fin (p + 1) → ℝ) :
    vecNormSq ((householderPos u - 1).mulVec z) ≤
      (2 * Real.sqrt (vecNormSq (u - e0 p))) ^ 2 * vecNormSq z := by
  set a := Real.sqrt (vecNormSq u)
  have hns : 0 < vecNormSq u :=
    lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (mt vecNormSq_eq_zero.mp hu))
  have ha : 0 < a := Real.sqrt_pos.mpr hns
  have ha2 : a ^ 2 = vecNormSq u := Real.sq_sqrt (vecNormSq_nonneg u)
  set w : Fin (p + 1) → ℝ := a⁻¹ • u
  have hw_norm : vecNormSq w = 1 := by
    rw [vecNormSq_smul, ← ha2]; field_simp [ha.ne']
  have hw0 : 0 ≤ w 0 := mul_nonneg (inv_nonneg.mpr ha.le) hu0
  have h1w0 : 0 < 1 + w 0 := by linarith
  set h := u + a • e0 p
  have hh_eq : h = a • (w + e0 p) := by
    ext i; simp only [h, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
  have hh_norm : vecNormSq h = 2 * a ^ 2 * (1 + w 0) := by
    rw [vecNormSq_householder_h]
    have : u 0 = a * w 0 := by simp [w]; field_simp [ha.ne']
    rw [this]; ring
  set α := dotProduct w z
  set β := z 0
  have hdot_hz : dotProduct h z = a * (α + β) := by
    rw [hh_eq, smul_dotProduct, add_dotProduct, dotProduct_e0_left, smul_eq_mul]
  have hQ_orth := householderPos_transpose_mul_self hu hu0
  have hQz_norm : vecNormSq ((householderPos u).mulVec z) = vecNormSq z :=
    vecNormSq_orth_mulVec (householderPos u) hQ_orth z
  have hH_apply : (1 - (2 / vecNormSq h) • Matrix.vecMulVec h h).mulVec z =
      z - ((α + β) / (1 + w 0)) • (w + e0 p) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecNormSq_vecMulVec_mulVec,
      hdot_hz, hh_norm, hh_eq, smul_smul, smul_smul]
    congr 1
    have hcoeff : 2 / (2 * a ^ 2 * (1 + w 0)) * (a * (α + β)) * a = (α + β) / (1 + w 0) := by
      field_simp [ha.ne', h1w0.ne']
    rw [hcoeff]
  have hQz_eq : (householderPos u).mulVec z =
      z - ((α + β) / (1 + w 0)) • (w + e0 p) + (2 * α) • e0 p := by
    change (flipFirstDiag p * (1 - (2 / vecNormSq h) • Matrix.vecMulVec h h)).mulVec z = _
    rw [← Matrix.mulVec_mulVec, hH_apply, flipFirstDiag_mulVec_sub]
    have h0 : (z - ((α + β) / (1 + w 0)) • (w + e0 p)) 0 = -α := by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0_apply, ↓reduceIte]
      change β - (α + β) / (1 + w 0) * (w 0 + 1) = -α
      field_simp [h1w0.ne']
      ring
    rw [h0]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdot_Qz_z : dotProduct ((householderPos u).mulVec z) z =
      vecNormSq z - (α + β) ^ 2 / (1 + w 0) + 2 * α * β := by
    rw [hQz_eq, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      add_dotProduct, dotProduct_e0_left, ← vecNormSq_eq_dotProduct, smul_eq_mul, smul_eq_mul]
    change vecNormSq z - (α + β) / (1 + w 0) * (α + β) + 2 * α * β = _
    ring
  have hdiff_sq : vecNormSq ((householderPos u - 1).mulVec z) =
      2 * (α ^ 2 - 2 * w 0 * α * β + β ^ 2) / (1 + w 0) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecNormSq_eq_dotProduct, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, ← vecNormSq_eq_dotProduct, ← vecNormSq_eq_dotProduct,
      hQz_norm, dotProduct_comm z ((householderPos u).mulVec z), hdot_Qz_z]
    field_simp [h1w0.ne']
    ring
  -- Cauchy-Schwarz on the orthogonal complement of `e₀`
  set wPerp : Fin (p + 1) → ℝ := w - w 0 • e0 p
  set zPerp : Fin (p + 1) → ℝ := z - β • e0 p
  have hwPerp_sq : vecNormSq wPerp = 1 - (w 0) ^ 2 := by
    rw [vecNormSq_eq_dotProduct]
    simp only [wPerp, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_e0_left, dotProduct_e0_right, ← vecNormSq_eq_dotProduct,
      hw_norm, vecNormSq_e0]
    ring
  have hzPerp_sq : vecNormSq zPerp = vecNormSq z - β ^ 2 := by
    rw [vecNormSq_eq_dotProduct]
    simp only [zPerp, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_e0_left, dotProduct_e0_right, ← vecNormSq_eq_dotProduct, vecNormSq_e0, β]
    ring
  have hdot_perp : dotProduct wPerp zPerp = α - w 0 * β := by
    simp only [wPerp, zPerp, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_e0_left, dotProduct_e0_right, ← vecNormSq_eq_dotProduct, vecNormSq_e0,
      α, β]
    ring
  have hcs : (α - w 0 * β) ^ 2 ≤ (1 - (w 0) ^ 2) * (vecNormSq z - β ^ 2) := by
    rw [← hdot_perp, ← hwPerp_sq, ← hzPerp_sq]
    exact dotProduct_sq_le_vecNormSq_mul wPerp zPerp
  have hquad : α ^ 2 - 2 * w 0 * α * β + β ^ 2 ≤ (1 - (w 0) ^ 2) * vecNormSq z := by
    nlinarith
  have hwe_sq : vecNormSq (w - e0 p) = 2 * (1 - w 0) := by
    rw [vecNormSq_eq_dotProduct]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_e0_left, dotProduct_e0_right,
      ← vecNormSq_eq_dotProduct, hw_norm, vecNormSq_e0]
    ring
  have hstep1 : vecNormSq ((householderPos u - 1).mulVec z) ≤ vecNormSq (w - e0 p) * vecNormSq z := by
    rw [hdiff_sq, hwe_sq, div_le_iff₀ h1w0]
    nlinarith
  have hstep2 : Real.sqrt (vecNormSq (w - e0 p)) ≤ 2 * Real.sqrt (vecNormSq (u - e0 p)) := by
    have hwu : w - u = (a⁻¹ - 1) • u := by
      ext i; simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hwu_norm : Real.sqrt (vecNormSq (w - u)) = |1 - a| := by
      rw [hwu, vecNormSq_smul, ← ha2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        Real.sqrt_sq ha.le]
      calc |a⁻¹ - 1| * a = |a⁻¹ - 1| * |a| := by rw [abs_of_pos ha]
        _ = |(a⁻¹ - 1) * a| := (abs_mul _ _).symm
        _ = |1 - a| := by congr 1; field_simp [ha.ne']
    have ha_diff : |1 - a| ≤ Real.sqrt (vecNormSq (u - e0 p)) := by
      have h1 : |a - 1| ≤ Real.sqrt (vecNormSq (u - e0 p)) := by
        simpa [a, vecNormSq_e0] using abs_sqrt_vecNormSq_sub_le u (e0 p)
      rwa [abs_sub_comm] at h1
    have htri : Real.sqrt (vecNormSq (w - e0 p)) ≤
        Real.sqrt (vecNormSq (w - u)) + Real.sqrt (vecNormSq (u - e0 p)) := by
      have heq : w - e0 p = (w - u) + (u - e0 p) := by abel
      rw [heq]; exact sqrt_vecNormSq_add_le _ _
    linarith
  have hsq2 : vecNormSq (w - e0 p) ≤ (2 * Real.sqrt (vecNormSq (u - e0 p))) ^ 2 := by
    calc vecNormSq (w - e0 p) = (Real.sqrt (vecNormSq (w - e0 p))) ^ 2 :=
          (Real.sq_sqrt (vecNormSq_nonneg _)).symm
      _ ≤ (2 * Real.sqrt (vecNormSq (u - e0 p))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep2 2
  exact hstep1.trans (mul_le_mul_of_nonneg_right hsq2 (vecNormSq_nonneg z))

lemma frobeniusSq_householderMat_mul_sub_le {p n : ℕ} {u : Fin (p + 1) → ℝ}
    (hu : u ≠ 0) (hu0 : 0 ≤ u 0) (M : Matrix (Fin (p + 1)) (Fin n) ℝ) :
    Real.sqrt (frobeniusSq (householderMat u * M - M)) ≤
      2 * Real.sqrt (vecNormSq (u - e0 p)) * Real.sqrt (frobeniusSq M) := by
  rw [householderMat_eq_pos hu hu0]
  have hsq : frobeniusSq (householderPos u * M - M) ≤
      (2 * Real.sqrt (vecNormSq (u - e0 p))) ^ 2 * frobeniusSq M := by
    rw [frobeniusSq_eq_sum_cols, frobeniusSq_eq_sum_cols, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcol : (fun i => (householderPos u * M - M) i j) =
        (householderPos u - 1).mulVec (fun i => M i j) := by
      funext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]
    exact householderPos_sub_one_mulVec_sq hu hu0 _
  calc Real.sqrt (frobeniusSq (householderPos u * M - M))
      ≤ Real.sqrt ((2 * Real.sqrt (vecNormSq (u - e0 p))) ^ 2 * frobeniusSq M) :=
        Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (vecNormSq (u - e0 p)) * Real.sqrt (frobeniusSq M) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-! ### 3. Rank-1 determinant and division-free Schur square root -/

/-- Exact rank-1 perturbation determinant: `det(I + c v vᵀ) = 1 + c ‖v‖²`. -/
lemma det_one_add_smul_vecMulVec {q : ℕ} (c : ℝ) (v : Fin q → ℝ) :
    (1 + c • Matrix.vecMulVec v v).det = 1 + c * vecNormSq v := by
  cases q with
  | zero =>
    simp [vecNormSq]
  | succ k =>
    set Q := householderMat v
    have hQtQ : Qᵀ * Q = 1 := householderMat_transpose_mul_self v
    have hQQt : Q * Qᵀ = 1 := householderMat_mul_transpose_self v
    have hQv : Q.mulVec v = Real.sqrt (vecNormSq v) • e0 k := householderMat_mulVec_self v
    have hconj : Q * (1 + c • Matrix.vecMulVec v v) * Qᵀ =
        Matrix.diagonal fun i : Fin (k + 1) => if i = 0 then 1 + c * vecNormSq v else 1 := by
      have hvv : Q * Matrix.vecMulVec v v * Qᵀ =
          Matrix.vecMulVec (Q.mulVec v) (Q.mulVec v) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct]
        calc ∑ r : Fin (k + 1), (∑ s : Fin (k + 1), Q i s * (v s * v r)) * Q j r
            = ∑ r : Fin (k + 1), (∑ s : Fin (k + 1), Q i s * v s) * (Q j r * v r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by ring
          _ = (∑ s : Fin (k + 1), Q i s * v s) * (∑ r : Fin (k + 1), Q j r * v r) :=
              (Finset.mul_sum _ _ _).symm
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQQt, Matrix.mul_smul, Matrix.smul_mul,
        hvv, hQv]
      ext i j
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, e0_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, mul_one]
          have hsq : Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v) = vecNormSq v :=
            Real.mul_self_sqrt (vecNormSq_nonneg v)
          rw [hsq]
        · simp [hi]
      · by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := Ne.symm hij
          simp [hij, hj]
        · simp [hij, hi]
    have hdetQ : Q.det * Qᵀ.det = 1 := by
      rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    have h1 := congr_arg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have hprod : (∏ i : Fin (k + 1), if i = 0 then 1 + c * vecNormSq v else 1) =
        1 + c * vecNormSq v := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hprod] at h1
    calc (1 + c • Matrix.vecMulVec v v).det
        = (Q.det * Qᵀ.det) * (1 + c • Matrix.vecMulVec v v).det := by rw [hdetQ, one_mul]
      _ = Q.det * (1 + c • Matrix.vecMulVec v v).det * Qᵀ.det := by ring
      _ = 1 + c * vecNormSq v := h1

/-- Positive-definite Schur complement `A = I_q - a⁻² v vᵀ`. -/
noncomputable def schurAMat {q : ℕ} (a : ℝ) (v : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  1 - (a ^ 2)⁻¹ • Matrix.vecMulVec v v

/-- Schur square root `B = I_q - (a²(1+γ))⁻¹ v vᵀ`, smooth on the positive-denominator pivot domain
(`a > 0`, `γ > 0`, `a²(1 - γ²) = ‖v‖²`) and avoiding division by `‖v‖²` (hence valid at `v = 0`). -/
noncomputable def schurBMat {q : ℕ} (a γ : ℝ) (v : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  1 - (a ^ 2 * (1 + γ))⁻¹ • Matrix.vecMulVec v v

/-- Explicit inverse of `schurBMat`: `B⁻¹ = I_q + (a² γ (1+γ))⁻¹ v vᵀ`. -/
noncomputable def schurBInvMat {q : ℕ} (a γ : ℝ) (v : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  1 + (a ^ 2 * γ * (1 + γ))⁻¹ • Matrix.vecMulVec v v

lemma schurBMat_transpose {q : ℕ} (a γ : ℝ) (v : Fin q → ℝ) :
    (schurBMat a γ v)ᵀ = schurBMat a γ v := by
  simp [schurBMat, Matrix.transpose_vecMulVec]

lemma schurBMat_sq {q : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    {v : Fin q → ℝ} (hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v) :
    schurBMat a γ v * schurBMat a γ v = schurAMat a v := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  simp only [schurBMat, schurAMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hcoeff :
      -((a ^ 2 * (1 + γ))⁻¹ + (a ^ 2 * (1 + γ))⁻¹ -
        (a ^ 2 * (1 + γ))⁻¹ * (a ^ 2 * (1 + γ))⁻¹ * vecNormSq v) =
      -(a ^ 2)⁻¹ := by
    rw [← hrel]
    field_simp [ha2, h1γ]
    ring
  have hc := congr_arg (· * Matrix.vecMulVec v v i j) hcoeff
  linarith

lemma schurBMat_mul_inv {q : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    {v : Fin q → ℝ} (hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v) :
    schurBMat a γ v * schurBInvMat a γ v = 1 := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  simp only [schurBMat, schurBInvMat, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hcoeff :
      (a ^ 2 * γ * (1 + γ))⁻¹ - (a ^ 2 * (1 + γ))⁻¹ -
        (a ^ 2 * (1 + γ))⁻¹ * (a ^ 2 * γ * (1 + γ))⁻¹ * vecNormSq v = 0 := by
    rw [← hrel]
    field_simp [ha2, hγ.ne', h1γ]
    ring
  have hc := congr_arg (· * Matrix.vecMulVec v v i j) hcoeff
  linarith

lemma schurBInvMat_mul {q : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    {v : Fin q → ℝ} (hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v) :
    schurBInvMat a γ v * schurBMat a γ v = 1 :=
  mul_eq_one_comm.mp (schurBMat_mul_inv ha hγ hrel)

lemma det_schurBMat {q : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    {v : Fin q → ℝ} (hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v) :
    (schurBMat a γ v).det = γ := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hrew : schurBMat a γ v = 1 + (-(a ^ 2 * (1 + γ))⁻¹) • Matrix.vecMulVec v v := by
    simp [schurBMat, sub_eq_add_neg, neg_smul]
  rw [hrew, det_one_add_smul_vecMulVec, ← hrel]
  field_simp [ha2, h1γ]
  ring

lemma frobeniusSq_schurBMat_mul_le {q n : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    {v : Fin q → ℝ} (hrel : a ^ 2 * (1 - γ ^ 2) = vecNormSq v)
    (M : Matrix (Fin q) (Fin n) ℝ) :
    frobeniusSq (schurBMat a γ v * M) ≤ frobeniusSq M := by
  rw [frobeniusSq_eq_sum_cols, frobeniusSq_eq_sum_cols]
  refine Finset.sum_le_sum fun j _ => ?_
  set z : Fin q → ℝ := fun i => M i j
  have hcol : (fun i => (schurBMat a γ v * M) i j) = (schurBMat a γ v).mulVec z := by
    funext i; simp [z, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, vecNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, schurBMat_transpose, schurBMat_sq ha hγ hrel]
  simp only [schurAMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecNormSq_vecMulVec_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    ← vecNormSq_eq_dotProduct]
  have hnn : 0 ≤ (a ^ 2)⁻¹ * (dotProduct v z * dotProduct v z) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg a)) (mul_self_nonneg _)
  linarith

lemma frobeniusSq_schurBMat_sub_one_mul_le {q n : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (v : Fin q → ℝ) (M : Matrix (Fin q) (Fin n) ℝ) :
    Real.sqrt (frobeniusSq (schurBMat a γ v * M - M)) ≤
      (vecNormSq v / (a ^ 2 * (1 + γ))) * Real.sqrt (frobeniusSq M) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hdiff : schurBMat a γ v * M - M =
      (-(a ^ 2 * (1 + γ))⁻¹) • (Matrix.vecMulVec v v * M) := by
    rw [schurBMat, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_sub_cancel_left, neg_smul]
  have hsq : frobeniusSq (schurBMat a γ v * M - M) ≤
      (vecNormSq v / (a ^ 2 * (1 + γ))) ^ 2 * frobeniusSq M := by
    rw [hdiff, frobeniusSq_smul]
    calc (-(a ^ 2 * (1 + γ))⁻¹) ^ 2 * frobeniusSq (Matrix.vecMulVec v v * M)
        ≤ (-(a ^ 2 * (1 + γ))⁻¹) ^ 2 * (frobeniusSq (Matrix.vecMulVec v v) * frobeniusSq M) :=
          mul_le_mul_of_nonneg_left (frobeniusSq_mul_le _ _) (sq_nonneg _)
      _ = (vecNormSq v / (a ^ 2 * (1 + γ))) ^ 2 * frobeniusSq M := by
          rw [frobeniusSq_vecMulVec]; ring
  calc Real.sqrt (frobeniusSq (schurBMat a γ v * M - M))
      ≤ Real.sqrt ((vecNormSq v / (a ^ 2 * (1 + γ))) ^ 2 * frobeniusSq M) :=
        Real.sqrt_le_sqrt hsq
    _ = (vecNormSq v / (a ^ 2 * (1 + γ))) * Real.sqrt (frobeniusSq M) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (vecNormSq_nonneg v) (by positivity))]

lemma frobeniusSq_schurBInvMat_sub_one_mul_le {q n : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (v : Fin q → ℝ) (M : Matrix (Fin q) (Fin n) ℝ) :
    Real.sqrt (frobeniusSq (schurBInvMat a γ v * M - M)) ≤
      (vecNormSq v / (a ^ 2 * γ * (1 + γ))) * Real.sqrt (frobeniusSq M) := by
  have hdiff : schurBInvMat a γ v * M - M =
      (a ^ 2 * γ * (1 + γ))⁻¹ • (Matrix.vecMulVec v v * M) := by
    simp [schurBInvMat, Matrix.add_mul, Matrix.smul_mul]
  have hsq : frobeniusSq (schurBInvMat a γ v * M - M) ≤
      (vecNormSq v / (a ^ 2 * γ * (1 + γ))) ^ 2 * frobeniusSq M := by
    rw [hdiff, frobeniusSq_smul]
    calc (a ^ 2 * γ * (1 + γ))⁻¹ ^ 2 * frobeniusSq (Matrix.vecMulVec v v * M)
        ≤ (a ^ 2 * γ * (1 + γ))⁻¹ ^ 2 * (frobeniusSq (Matrix.vecMulVec v v) * frobeniusSq M) :=
          mul_le_mul_of_nonneg_left (frobeniusSq_mul_le _ _) (sq_nonneg _)
      _ = (vecNormSq v / (a ^ 2 * γ * (1 + γ))) ^ 2 * frobeniusSq M := by
          rw [frobeniusSq_vecMulVec]; ring
  calc Real.sqrt (frobeniusSq (schurBInvMat a γ v * M - M))
      ≤ Real.sqrt ((vecNormSq v / (a ^ 2 * γ * (1 + γ))) ^ 2 * frobeniusSq M) :=
        Real.sqrt_le_sqrt hsq
    _ = (vecNormSq v / (a ^ 2 * γ * (1 + γ))) * Real.sqrt (frobeniusSq M) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (vecNormSq_nonneg v) (by positivity))]

/-! ### 4. Block-matrix loss decompositions -/

lemma frobeniusSq_sym_colSplit {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : Aᵀ = A) :
    frobeniusSq A =
      (A 0 0) ^ 2 +
      2 * vecNormSq (fun j : Fin n => A 0 j.succ) +
      frobeniusSq (Matrix.of fun i j : Fin n => A i.succ j.succ) := by
  simp only [frobeniusSq, vecNormSq, Fin.sum_univ_succ]
  have hsym : ∀ j : Fin n, A j.succ 0 = A 0 j.succ := fun j => by
    have := congr_fun (congr_fun hA 0) j.succ
    simpa [Matrix.transpose_apply] using this
  simp_rw [hsym]
  simp only [Finset.sum_add_distrib, Matrix.of_apply]
  ring

lemma indefSymMap_sym {p q N : ℕ} (U : Matrix (Fin p) (Fin N) ℝ) (V : Matrix (Fin q) (Fin N) ℝ) :
    (indefSymMap U V)ᵀ = indefSymMap U V := by
  simp [indefSymMap, Matrix.transpose_sub, Matrix.transpose_mul]

/-- Exact block loss identity after aligning the first columns `(u, v)` by orthogonal matrices
`Q_u, Q_v` (for `p + 1, q + 1, n + 1` at `M₀ = 0`). -/
lemma indefSymLoss_zero_aligned {p q n : ℕ}
    (u : Fin (p + 1) → ℝ) (U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ)
    (v : Fin (q + 1) → ℝ) (V₂ : Matrix (Fin (q + 1)) (Fin n) ℝ) :
    let U := (splitFirstColEquiv (p + 1) n).symm (u, U₂)
    let V := (splitFirstColEquiv (q + 1) n).symm (v, V₂)
    let a := Real.sqrt (vecNormSq u)
    let b := Real.sqrt (vecNormSq v)
    let x := (splitFirstRowEquiv p n (householderMat u * U₂)).1
    let T := (splitFirstRowEquiv p n (householderMat u * U₂)).2
    let y := (splitFirstRowEquiv q n (householderMat v * V₂)).1
    let S := (splitFirstRowEquiv q n (householderMat v * V₂)).2
    indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (U, V) =
      (a ^ 2 - b ^ 2) ^ 2 +
      2 * vecNormSq (a • x - b • y) +
      frobeniusSq (Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y) := by
  intro U V a b x T y S
  set Qu := householderMat u
  set Qv := householderMat v
  have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
  have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v
  have hQuU : (Qu * U)ᵀ * (Qu * U) = Uᵀ * U := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Quᵀ, hQu, Matrix.one_mul]
  have hQvV : (Qv * V)ᵀ * (Qv * V) = Vᵀ * V := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qvᵀ, hQv, Matrix.one_mul]
  have hmap : indefSymMap U V = indefSymMap (Qu * U) (Qv * V) := by
    unfold indefSymMap
    rw [hQuU, hQvV]
  unfold indefSymLoss
  rw [sub_zero, hmap, frobeniusSq_sym_colSplit _ (indefSymMap_sym _ _)]
  have hQu_col0 : ∀ i : Fin (p + 1), (Qu * U) i 0 = a * e0 p i := by
    intro i
    have h1 : (Qu * U) i 0 = (Qu.mulVec u) i := by
      simp [U, splitFirstColEquiv_symm_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, householderMat_mulVec_self u]
    rfl
  have hQv_col0 : ∀ i : Fin (q + 1), (Qv * V) i 0 = b * e0 q i := by
    intro i
    have h1 : (Qv * V) i 0 = (Qv.mulVec v) i := by
      simp [V, splitFirstColEquiv_symm_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, householderMat_mulVec_self v]
    rfl
  have hQu_cols : ∀ i (j : Fin n), (Qu * U) i j.succ = (Qu * U₂) i j := by
    intro i j
    simp [U, splitFirstColEquiv_symm_apply, Matrix.mul_apply]
  have hQv_cols : ∀ i (j : Fin n), (Qv * V) i j.succ = (Qv * V₂) i j := by
    intro i j
    simp [V, splitFirstColEquiv_symm_apply, Matrix.mul_apply]
  have h00 : indefSymMap (Qu * U) (Qv * V) 0 0 = a ^ 2 - b ^ 2 := by
    simp only [indefSymMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hQu_col0, hQv_col0]
    simp only [e0_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sq]
  have h0j : ∀ j : Fin n, indefSymMap (Qu * U) (Qv * V) 0 j.succ = (a • x - b • y) j := by
    intro j
    simp only [indefSymMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hQu_col0, hQv_col0, hQu_cols, hQv_cols, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [e0_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, x, y, splitFirstRowEquiv_apply]
    rfl
  have hij : (Matrix.of fun i j : Fin n => indefSymMap (Qu * U) (Qv * V) i.succ j.succ) =
      Tᵀ * T - Sᵀ * S + Matrix.vecMulVec x x - Matrix.vecMulVec y y := by
    ext i j
    simp only [Matrix.of_apply, indefSymMap, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, hQu_cols, hQv_cols,
      Fin.sum_univ_succ, x, y, T, S, splitFirstRowEquiv_apply]
    ring
  have h0j_eq : (fun j : Fin n => indefSymMap (Qu * U) (Qv * V) 0 j.succ) = a • x - b • y :=
    funext h0j
  rw [h00, h0j_eq, hij]

/-- Exact positive-pivot block loss identity for `M = diag(1, M₂)` using the division-free
Schur square root `B = schurBMat a γ v`. Works uniformly for all `p, q, n : ℕ`, including
`v = 0` and `q = 0`. -/
lemma indefSymLoss_positive_pivot {p q n : ℕ} (M₂ : Matrix (Fin n) (Fin n) ℝ) (hM₂ : M₂ᵀ = M₂)
    (u : Fin (p + 1) → ℝ) (U₂ : Matrix (Fin (p + 1)) (Fin n) ℝ)
    (v : Fin q → ℝ) (V₂ : Matrix (Fin q) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (ha : 0 < Real.sqrt (vecNormSq u))
    (hrel : (Real.sqrt (vecNormSq u)) ^ 2 * (1 - γ ^ 2) = vecNormSq v) :
    let U := (splitFirstColEquiv (p + 1) n).symm (u, U₂)
    let V := (splitFirstColEquiv q n).symm (v, V₂)
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : ℝ) (fun j' => M₂ i' j') j) i
    let a := Real.sqrt (vecNormSq u)
    let x := (splitFirstRowEquiv p n (householderMat u * U₂)).1
    let T := (splitFirstRowEquiv p n (householderMat u * U₂)).2
    let B := schurBMat a γ v
    let S := B * V₂
    let wv := V₂ᵀ.mulVec v
    let z := a • x - wv
    let D := Tᵀ * T - Sᵀ * S - M₂
    let E := (a ^ 2)⁻¹ • (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv + Matrix.vecMulVec z z)
    indefSymLoss M (U, V) = (a ^ 2 - vecNormSq v - 1) ^ 2 + 2 * vecNormSq z + frobeniusSq (D + E) := by
  intro U V M a x T B S wv z D E
  set Qu := householderMat u
  have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u
  have hQuU : (Qu * U)ᵀ * (Qu * U) = Uᵀ * U := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Quᵀ, hQu, Matrix.one_mul]
  have hmap : indefSymMap U V = indefSymMap (Qu * U) V := by
    unfold indefSymMap
    rw [hQuU]
  have hMsym : Mᵀ = M := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [M]
    · simp [M]
    · simp [M]
    · have := congr_fun (congr_fun hM₂ i') j'
      simpa [M, Matrix.transpose_apply] using this
  have hsym : (indefSymMap (Qu * U) V - M)ᵀ = indefSymMap (Qu * U) V - M := by
    rw [Matrix.transpose_sub, indefSymMap_sym, hMsym]
  unfold indefSymLoss
  rw [hmap, frobeniusSq_sym_colSplit _ hsym]
  have hQu_col0 : ∀ i : Fin (p + 1), (Qu * U) i 0 = a * e0 p i := by
    intro i
    have h1 : (Qu * U) i 0 = (Qu.mulVec u) i := by
      simp [U, splitFirstColEquiv_symm_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, householderMat_mulVec_self u]
    rfl
  have hQu_cols : ∀ i (j : Fin n), (Qu * U) i j.succ = (Qu * U₂) i j := by
    intro i j
    simp [U, splitFirstColEquiv_symm_apply, Matrix.mul_apply]
  have hV_col0 : ∀ i : Fin q, V i 0 = v i := fun i => by
    simp [V, splitFirstColEquiv_symm_apply]
  have hV_cols : ∀ i (j : Fin n), V i j.succ = V₂ i j := fun i j => by
    simp [V, splitFirstColEquiv_symm_apply]
  have h00 : (indefSymMap (Qu * U) V - M) 0 0 = a ^ 2 - vecNormSq v - 1 := by
    simp only [Matrix.sub_apply, indefSymMap, Matrix.mul_apply, Matrix.transpose_apply,
      hQu_col0, hV_col0, M, Matrix.of_apply, Fin.cases_zero, vecNormSq,
      e0_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
  have h0j : ∀ j : Fin n, (indefSymMap (Qu * U) V - M) 0 j.succ = z j := by
    intro j
    simp only [Matrix.sub_apply, indefSymMap, Matrix.mul_apply, Matrix.transpose_apply,
      hQu_col0, hQu_cols, hV_col0, hV_cols, M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      sub_zero, e0_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, z, wv, x, splitFirstRowEquiv_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hSTS : Sᵀ * S = V₂ᵀ * V₂ - (a ^ 2)⁻¹ • Matrix.vecMulVec wv wv := by
    have hBt : Bᵀ = B := schurBMat_transpose a γ v
    have hB2 : B * B = schurAMat a v := schurBMat_sq ha hγ hrel
    have h1 : Sᵀ * S = V₂ᵀ * schurAMat a v * V₂ := by
      simp only [S, Matrix.transpose_mul, hBt]
      rw [Matrix.mul_assoc V₂ᵀ, ← Matrix.mul_assoc B B, hB2, ← Matrix.mul_assoc]
    rw [h1]
    simp only [schurAMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      wv, Matrix.mulVec, dotProduct]
    calc ∑ r : Fin q, (∑ s : Fin q, V₂ s i * (v s * v r)) * V₂ r j
        = ∑ r : Fin q, (∑ s : Fin q, V₂ s i * v s) * (V₂ r j * v r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin q, V₂ s i * v s) * (∑ r : Fin q, V₂ r j * v r) :=
          (Finset.mul_sum _ _ _).symm
  have hxx : Matrix.vecMulVec x x - (a ^ 2)⁻¹ • Matrix.vecMulVec wv wv = E := by
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, E]
    have hxi : a * x i = wv i + z i := by
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hxj : a * x j = wv j + z j := by
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hprod : a ^ 2 * (x i * x j) = (wv i + z i) * (wv j + z j) := by
      calc a ^ 2 * (x i * x j) = (a * x i) * (a * x j) := by ring
        _ = (wv i + z i) * (wv j + z j) := by rw [hxi, hxj]
    apply mul_left_cancel₀ ha2
    have hinv : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ha2
    calc a ^ 2 * (x i * x j - (a ^ 2)⁻¹ * (wv i * wv j))
        = a ^ 2 * (x i * x j) - (a ^ 2 * (a ^ 2)⁻¹) * (wv i * wv j) := by ring
      _ = (wv i + z i) * (wv j + z j) - 1 * (wv i * wv j) := by rw [hprod, hinv]
      _ = 1 * (wv i * z j + z i * wv j + z i * z j) := by ring
      _ = (a ^ 2 * (a ^ 2)⁻¹) * (wv i * z j + z i * wv j + z i * z j) := by rw [hinv]
      _ = a ^ 2 * ((a ^ 2)⁻¹ * (wv i * z j + z i * wv j + z i * z j)) := by ring
  have hij : (Matrix.of fun i j : Fin n => (indefSymMap (Qu * U) V - M) i.succ j.succ) = D + E := by
    have hUTU : (Matrix.of fun i j : Fin n => ((Qu * U)ᵀ * (Qu * U)) i.succ j.succ) =
        Tᵀ * T + Matrix.vecMulVec x x := by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, hQu_cols, Fin.sum_univ_succ, x, T, splitFirstRowEquiv_apply]
      ring
    have hVTV : (Matrix.of fun i j : Fin n => (Vᵀ * V) i.succ j.succ) = V₂ᵀ * V₂ := by
      ext i j
      simp [Matrix.mul_apply, hV_cols]
    have hMsub : (Matrix.of fun i j : Fin n => M i.succ j.succ) = M₂ := by
      ext i j; simp [M]
    ext i j
    have h1 := congr_fun (congr_fun hUTU i) j
    have h2 := congr_fun (congr_fun hVTV i) j
    have h3 := congr_fun (congr_fun hMsub i) j
    have h4 := congr_fun (congr_fun hSTS i) j
    have h5 := congr_fun (congr_fun hxx i) j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, indefSymMap, D] at h1 h2 h3 h4 h5 ⊢
    linarith
  have h0j_eq : (fun j : Fin n => (indefSymMap (Qu * U) V - M) 0 j.succ) = z := funext h0j
  rw [h00, h0j_eq, hij]

lemma sqrt_frobeniusSq_schurE_le {q n : ℕ} {a : ℝ} (_ha : 0 < a)
    (v : Fin q → ℝ) (V₂ : Matrix (Fin q) (Fin n) ℝ) (z : Fin n → ℝ) :
    let wv := V₂ᵀ.mulVec v
    let E := (a ^ 2)⁻¹ • (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv + Matrix.vecMulVec z z)
    Real.sqrt (frobeniusSq E) ≤
      (a ^ 2)⁻¹ * (2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq z) +
        vecNormSq z) := by
  intro wv E
  have hwv_le : Real.sqrt (vecNormSq wv) ≤ Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) := by
    calc Real.sqrt (vecNormSq wv)
        ≤ Real.sqrt (frobeniusSq V₂ᵀ * vecNormSq v) :=
          Real.sqrt_le_sqrt (vecNormSq_mulVec_le V₂ᵀ v)
      _ = Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) := by
          rw [frobeniusSq_transpose, Real.sqrt_mul (frobeniusSq_nonneg V₂)]
  have hE : Real.sqrt (frobeniusSq E) =
      (a ^ 2)⁻¹ * Real.sqrt (frobeniusSq
        (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv + Matrix.vecMulVec z z)) := by
    rw [frobeniusSq_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg a))]
  rw [hE]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg a))
  calc Real.sqrt (frobeniusSq (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv + Matrix.vecMulVec z z))
      ≤ Real.sqrt (frobeniusSq (Matrix.vecMulVec wv z + Matrix.vecMulVec z wv)) +
        Real.sqrt (frobeniusSq (Matrix.vecMulVec z z)) := sqrt_frobeniusSq_add_le _ _
    _ ≤ (Real.sqrt (frobeniusSq (Matrix.vecMulVec wv z)) +
          Real.sqrt (frobeniusSq (Matrix.vecMulVec z wv))) +
        Real.sqrt (frobeniusSq (Matrix.vecMulVec z z)) := by
          linarith [sqrt_frobeniusSq_add_le (Matrix.vecMulVec wv z) (Matrix.vecMulVec z wv)]
    _ = 2 * Real.sqrt (vecNormSq wv) * Real.sqrt (vecNormSq z) + vecNormSq z := by
          rw [frobeniusSq_vecMulVec, frobeniusSq_vecMulVec, frobeniusSq_vecMulVec,
            Real.sqrt_mul (vecNormSq_nonneg wv), Real.sqrt_mul (vecNormSq_nonneg z),
            Real.sqrt_mul_self (vecNormSq_nonneg z)]
          ring
    _ ≤ 2 * Real.sqrt (frobeniusSq V₂) * Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq z) +
          vecNormSq z := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwv_le (show (0 : ℝ) ≤ 2 by norm_num))
            (Real.sqrt_nonneg (vecNormSq z))
          linarith

end IndefiniteSymmetricRlct
