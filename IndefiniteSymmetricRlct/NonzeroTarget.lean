/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IndefiniteSymmetricRlct.WittInertia
public import IndefiniteSymmetricRlct.LocalPivots

/-!
# Nonzero-Target Local and Global RLCT Theorems (`IndefiniteSymmetricRlct.NonzeroTarget`)

Proves:
- Bi-Lipschitz / linear-isomorphism small-ball scaling transport for column congruence (`* G`)
  and indefinite orthogonal row actions (`L *`).
- Isotropic zero canonicalization and strong induction on rank (`zeroTarget_local_small_ball_rlct`).
- Nonzero-target Witt canonicalization and recursive positive/negative pivot peeling
  (`nonzeroTarget_small_ball_rlct`).
- Finite open-ball compact upper-bound gluing (`compact_upper_of_local`).
- Compared Theorems 4 through 7:
  - `nonzeroTarget_local_rlct_stratum`
  - `nonzeroTarget_global_compact_rlct`
  - `nonzeroTarget_cube_rlct`
  - `nonzeroTarget_maximalRank_compact_rlct`
-/

@[expose] public section

namespace IndefiniteSymmetricRlct

open MeasureTheory Set
open scoped Matrix ENNReal

/-! ### 1. Basic properties of `paramDist`, `paramFrobBall`, and linear transport -/

lemma paramDist_nonneg {p q N : ℕ}
    (w₁ w₂ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    0 ≤ paramDist w₁ w₂ :=
  Real.sqrt_nonneg _

lemma paramDist_self {p q N : ℕ}
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    paramDist w w = 0 := by
  simp [paramDist, frobeniusSq_zero]

lemma paramDist_comm {p q N : ℕ}
    (w₁ w₂ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    paramDist w₁ w₂ = paramDist w₂ w₁ := by
  unfold paramDist
  have h1 : frobeniusSq (w₁.1 - w₂.1) = frobeniusSq (w₂.1 - w₁.1) := by
    rw [← frobeniusSq_neg, neg_sub]
  have h2 : frobeniusSq (w₁.2 - w₂.2) = frobeniusSq (w₂.2 - w₁.2) := by
    rw [← frobeniusSq_neg, neg_sub]
  rw [h1, h2]

lemma paramDist_eq_frobeniusSq_stacked {p q N : ℕ}
    (w₁ w₂ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    paramDist w₁ w₂ =
      Real.sqrt (∑ x : Fin p ⊕ Fin q, ∑ j : Fin N,
        (stackedMatrix w₁ x j - stackedMatrix w₂ x j) ^ 2) := by
  unfold paramDist frobeniusSq
  congr 1
  rw [Fintype.sum_sum_type]
  rfl

lemma frobeniusSq_stacked_mul_le {p q N : ℕ}
    (L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (M : Matrix (Fin p ⊕ Fin q) (Fin N) ℝ) :
    (∑ x : Fin p ⊕ Fin q, ∑ j : Fin N, ((L * M) x j) ^ 2) ≤
      (∑ x : Fin p ⊕ Fin q, ∑ y : Fin p ⊕ Fin q, (L x y) ^ 2) *
        (∑ y : Fin p ⊕ Fin q, ∑ j : Fin N, (M y j) ^ 2) := by
  have hcs : ∀ x j, ((L * M) x j) ^ 2 ≤
      (∑ y : Fin p ⊕ Fin q, (L x y) ^ 2) * (∑ y : Fin p ⊕ Fin q, (M y j) ^ 2) := by
    intro x j
    simpa [Matrix.mul_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => L x y) (fun y => M y j)
  calc ∑ x, ∑ j, ((L * M) x j) ^ 2
      ≤ ∑ x, ∑ j, (∑ y, (L x y) ^ 2) * (∑ y, (M y j) ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => hcs x j
    _ = (∑ x, ∑ y, (L x y) ^ 2) * (∑ j, ∑ y, (M y j) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ x, ∑ y, (L x y) ^ 2) * (∑ y, ∑ j, (M y j) ^ 2) := by
        congr 1; exact Finset.sum_comm

private lemma splitFirstRow_symm_zero {m n : ℕ} (r : Fin n → ℝ) (T : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : (splitFirstRowEquiv m n).symm (r, T) 0 j = r j := rfl

private lemma splitFirstRow_symm_succ {m n : ℕ} (r : Fin n → ℝ) (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (splitFirstRowEquiv m n).symm (r, T) i.succ j = T i j := rfl

lemma isOpen_paramFrobOpenBall {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) (ρ : ℝ) :
    IsOpen {w | paramDist w W₀ < ρ} :=
  isOpen_lt (continuous_paramDist W₀) continuous_const

lemma mem_interior_paramFrobBall {p q N : ℕ}
    (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) {w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    {ρ : ℝ} (hw : paramDist w W₀ < ρ) :
    w ∈ interior (paramFrobBall W₀ ρ) := by
  refine mem_interior.mpr ⟨{x | paramDist x W₀ < ρ}, ?_, isOpen_paramFrobOpenBall W₀ ρ, hw⟩
  intro x hx
  exact le_of_lt (show paramDist x W₀ < ρ from hx)

/-- Every open neighborhood of `W₀` contains a closed Frobenius ball `paramFrobBall W₀ ρ` with
`ρ > 0`. -/
lemma exists_paramFrobBall_subset_of_mem_interior {p q N : ℕ}
    {W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    {S : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)}
    (hInt : W₀ ∈ interior S) :
    ∃ ρ : ℝ, 0 < ρ ∧ paramFrobBall W₀ ρ ⊆ S := by
  have hnhds : S ∈ nhds W₀ := mem_interior_iff_mem_nhds.mp hInt
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨s₁, hs₁, s₂, hs₂, hsub⟩
  have h1 : ∃ δ₁ > 0, {U : Matrix (Fin p) (Fin N) ℝ | ∀ i j, |U i j - W₀.1 i j| ≤ δ₁} ⊆ s₁ := by
    have hopen := mem_nhds_iff.mp hs₁
    rcases hopen with ⟨t, ht_sub, ht_open, ht_mem⟩
    let t' : Set (Fin p → Fin N → ℝ) := t
    have ht_open' : IsOpen t' := ht_open
    rw [isOpen_pi_iff] at ht_open'
    obtain ⟨I₁, u₁, hu₁_open, hu₁_sub⟩ := ht_open' W₀.1 ht_mem
    have hrow : ∀ i : Fin p, ∃ δ : ℝ, 0 < δ ∧
        {r : Fin N → ℝ | ∀ j : Fin N, |r j - W₀.1 i j| ≤ δ} ⊆ (if i ∈ I₁ then u₁ i else Set.univ) := by
      intro i
      by_cases hi : i ∈ I₁
      · simp only [hi, ↓reduceIte]
        have hi_open := (hu₁_open i hi).1
        have hi_mem := (hu₁_open i hi).2
        rw [isOpen_pi_iff] at hi_open
        obtain ⟨J, v, hv_open, hv_sub⟩ := hi_open (W₀.1 i) hi_mem
        have hentry : ∀ j : Fin N, ∃ δ : ℝ, 0 < δ ∧
            Metric.closedBall (W₀.1 i j) δ ⊆ (if j ∈ J then v j else Set.univ) := by
          intro j
          by_cases hj : j ∈ J
          · simp only [hj, ↓reduceIte]
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hv_open j hj).1 (W₀.1 i j) (hv_open j hj).2
            refine ⟨ε / 2, half_pos hε, fun x hx => hball ?_⟩
            rw [Metric.mem_closedBall] at hx
            rw [Metric.mem_ball]
            linarith
          · simp only [hj, ↓reduceIte]
            exact ⟨1, zero_lt_one, fun _ _ => trivial⟩
        choose δ_j hδ_pos hδ_sub using hentry
        let δ := if hne : (Finset.univ : Finset (Fin N)).Nonempty then
            (Finset.univ : Finset (Fin N)).inf' hne δ_j
          else 1
        have hδ_p : 0 < δ := by
          by_cases hne : (Finset.univ : Finset (Fin N)).Nonempty
          · simp only [δ, hne, ↓reduceDIte, Finset.lt_inf'_iff]
            intro j _; exact hδ_pos j
          · simp [δ, hne]
        refine ⟨δ, hδ_p, fun r hr => hv_sub ?_⟩
        intro j hj
        rw [Finset.mem_coe] at hj
        have hle : δ ≤ δ_j j := by
          have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j, Finset.mem_univ j⟩
          simp only [δ, hne, ↓reduceDIte]
          exact Finset.inf'_le δ_j (Finset.mem_univ j)
        have hmem : r j ∈ Metric.closedBall (W₀.1 i j) (δ_j j) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          exact (hr j).trans hle
        have hres := hδ_sub j hmem
        simp only [hj, ↓reduceIte] at hres
        exact hres
      · simp only [hi, ↓reduceIte]
        exact ⟨1, zero_lt_one, fun _ _ => trivial⟩
    choose δ_i hδi_pos hδi_sub using hrow
    let δ₁ := if hne : (Finset.univ : Finset (Fin p)).Nonempty then
        (Finset.univ : Finset (Fin p)).inf' hne δ_i
      else 1
    have hδ₁_pos : 0 < δ₁ := by
      by_cases hne : (Finset.univ : Finset (Fin p)).Nonempty
      · simp only [δ₁, hne, ↓reduceDIte, Finset.lt_inf'_iff]
        intro i _; exact hδi_pos i
      · simp [δ₁, hne]
    refine ⟨δ₁, hδ₁_pos, fun U hU => ht_sub (hu₁_sub ?_)⟩
    intro i hi
    rw [Finset.mem_coe] at hi
    have hle : δ₁ ≤ δ_i i := by
      have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₁, hne, ↓reduceDIte]
      exact Finset.inf'_le δ_i (Finset.mem_univ i)
    have hmem : (fun j => U i j) ∈ {r : Fin N → ℝ | ∀ j : Fin N, |r j - W₀.1 i j| ≤ δ_i i} :=
      fun j => (hU i j).trans hle
    have hres := hδi_sub i hmem
    simp only [hi, ↓reduceIte] at hres
    exact hres
  have h2 : ∃ δ₂ > 0, {V : Matrix (Fin q) (Fin N) ℝ | ∀ i j, |V i j - W₀.2 i j| ≤ δ₂} ⊆ s₂ := by
    have hopen := mem_nhds_iff.mp hs₂
    rcases hopen with ⟨t, ht_sub, ht_open, ht_mem⟩
    let t' : Set (Fin q → Fin N → ℝ) := t
    have ht_open' : IsOpen t' := ht_open
    rw [isOpen_pi_iff] at ht_open'
    obtain ⟨I₂, u₂, hu₂_open, hu₂_sub⟩ := ht_open' W₀.2 ht_mem
    have hrow : ∀ i : Fin q, ∃ δ : ℝ, 0 < δ ∧
        {r : Fin N → ℝ | ∀ j : Fin N, |r j - W₀.2 i j| ≤ δ} ⊆ (if i ∈ I₂ then u₂ i else Set.univ) := by
      intro i
      by_cases hi : i ∈ I₂
      · simp only [hi, ↓reduceIte]
        have hi_open := (hu₂_open i hi).1
        have hi_mem := (hu₂_open i hi).2
        rw [isOpen_pi_iff] at hi_open
        obtain ⟨J, v, hv_open, hv_sub⟩ := hi_open (W₀.2 i) hi_mem
        have hentry : ∀ j : Fin N, ∃ δ : ℝ, 0 < δ ∧
            Metric.closedBall (W₀.2 i j) δ ⊆ (if j ∈ J then v j else Set.univ) := by
          intro j
          by_cases hj : j ∈ J
          · simp only [hj, ↓reduceIte]
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hv_open j hj).1 (W₀.2 i j) (hv_open j hj).2
            refine ⟨ε / 2, half_pos hε, fun x hx => hball ?_⟩
            rw [Metric.mem_closedBall] at hx
            rw [Metric.mem_ball]
            linarith
          · simp only [hj, ↓reduceIte]
            exact ⟨1, zero_lt_one, fun _ _ => trivial⟩
        choose δ_j hδ_pos hδ_sub using hentry
        let δ := if hne : (Finset.univ : Finset (Fin N)).Nonempty then
            (Finset.univ : Finset (Fin N)).inf' hne δ_j
          else 1
        have hδ_p : 0 < δ := by
          by_cases hne : (Finset.univ : Finset (Fin N)).Nonempty
          · simp only [δ, hne, ↓reduceDIte, Finset.lt_inf'_iff]
            intro j _; exact hδ_pos j
          · simp [δ, hne]
        refine ⟨δ, hδ_p, fun r hr => hv_sub ?_⟩
        intro j hj
        rw [Finset.mem_coe] at hj
        have hle : δ ≤ δ_j j := by
          have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j, Finset.mem_univ j⟩
          simp only [δ, hne, ↓reduceDIte]
          exact Finset.inf'_le δ_j (Finset.mem_univ j)
        have hmem : r j ∈ Metric.closedBall (W₀.2 i j) (δ_j j) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          exact (hr j).trans hle
        have hres := hδ_sub j hmem
        simp only [hj, ↓reduceIte] at hres
        exact hres
      · simp only [hi, ↓reduceIte]
        exact ⟨1, zero_lt_one, fun _ _ => trivial⟩
    choose δ_i hδi_pos hδi_sub using hrow
    let δ₂ := if hne : (Finset.univ : Finset (Fin q)).Nonempty then
        (Finset.univ : Finset (Fin q)).inf' hne δ_i
      else 1
    have hδ₂_pos : 0 < δ₂ := by
      by_cases hne : (Finset.univ : Finset (Fin q)).Nonempty
      · simp only [δ₂, hne, ↓reduceDIte, Finset.lt_inf'_iff]
        intro i _; exact hδi_pos i
      · simp [δ₂, hne]
    refine ⟨δ₂, hδ₂_pos, fun V hV => ht_sub (hu₂_sub ?_)⟩
    intro i hi
    rw [Finset.mem_coe] at hi
    have hle : δ₂ ≤ δ_i i := by
      have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₂, hne, ↓reduceDIte]
      exact Finset.inf'_le δ_i (Finset.mem_univ i)
    have hmem : (fun j => V i j) ∈ {r : Fin N → ℝ | ∀ j : Fin N, |r j - W₀.2 i j| ≤ δ_i i} :=
      fun j => (hV i j).trans hle
    have hres := hδi_sub i hmem
    simp only [hi, ↓reduceIte] at hres
    exact hres
  rcases h1 with ⟨δ₁, hδ₁, hs₁_sub⟩
  rcases h2 with ⟨δ₂, hδ₂, hs₂_sub⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => hsub ⟨hs₁_sub ?_, hs₂_sub ?_⟩⟩
  · intro i j
    have hsq : frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2) ≤ (min δ₁ δ₂) ^ 2 :=
      (Real.sqrt_le_left (lt_min hδ₁ hδ₂).le).mp hw
    have hij : (w.1 i j - W₀.1 i j) ^ 2 ≤ (min δ₁ δ₂) ^ 2 := by
      have := sq_entry_le_frobeniusSq (w.1 - W₀.1) i j
      simp only [Matrix.sub_apply] at this
      linarith [frobeniusSq_nonneg (w.2 - W₀.2)]
    have habs : |w.1 i j - W₀.1 i j| ≤ min δ₁ δ₂ := by
      nlinarith [sq_abs (w.1 i j - W₀.1 i j), abs_nonneg (w.1 i j - W₀.1 i j), lt_min hδ₁ hδ₂]
    exact habs.trans (min_le_left _ _)
  · intro i j
    have hsq : frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2) ≤ (min δ₁ δ₂) ^ 2 :=
      (Real.sqrt_le_left (lt_min hδ₁ hδ₂).le).mp hw
    have hij : (w.2 i j - W₀.2 i j) ^ 2 ≤ (min δ₁ δ₂) ^ 2 := by
      have := sq_entry_le_frobeniusSq (w.2 - W₀.2) i j
      simp only [Matrix.sub_apply] at this
      linarith [frobeniusSq_nonneg (w.1 - W₀.1)]
    have habs : |w.2 i j - W₀.2 i j| ≤ min δ₁ δ₂ := by
      nlinarith [sq_abs (w.2 i j - W₀.2 i j), abs_nonneg (w.2 i j - W₀.2 i j), lt_min hδ₁ hδ₂]
    exact habs.trans (min_le_right _ _)

/-- Generic small-ball transport across a bi-Lipschitz measure-scaling bijection with
constant-multiple loss equivalence. -/
lemma small_ball_scaling_transport {p q N : ℕ}
    {K₁ K₂ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ → ℝ}
    {W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    {lam : ℝ} {m : ℕ}
    (e : (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ≃
      (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ))
    {s C a b ρ₁ : ℝ} (hs : 0 < s) (hC : 1 ≤ C) (ha : 0 < a) (hb : 0 < b) (hρ₁ : 0 < ρ₁)
    (hmeas : ∀ A, paramVolume p q N (e ⁻¹' A) = ENNReal.ofReal s * paramVolume p q N A)
    (hdist1 : ∀ w, paramDist (e w) (e W₀) ≤ C * paramDist w W₀)
    (hdist2 : ∀ w, paramDist w W₀ ≤ C * paramDist (e w) (e W₀))
    (hloss1 : ∀ w, a * K₁ w ≤ K₂ (e w))
    (hloss2 : ∀ w, K₂ (e w) ≤ b * K₁ w)
    (hTarget : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      HasVolumeScaling (paramVolume p q N) K₂ (paramFrobBall (e W₀) ρ) lam m) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume p q N) K₁ (paramFrobBall W₀ ρ) lam m := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨ρ₁ / C, div_pos hρ₁ hC_pos, fun ρ hρ hlt => ?_⟩
  have hCρ_lt : C * ρ < ρ₁ := by
    have := (lt_div_iff₀' hC_pos).mp hlt
    linarith
  have hρC_lt : ρ / C < ρ₁ := by
    have hle : ρ / C ≤ C * ρ := by
      rw [div_le_iff₀ hC_pos]
      have : (1 : ℝ) ≤ C * C := by nlinarith
      nlinarith
    exact lt_of_le_of_lt hle hCρ_lt
  have hsub_in : e ⁻¹' paramFrobBall (e W₀) (ρ / C) ⊆ paramFrobBall W₀ ρ := by
    intro w hw
    simp only [Set.mem_preimage, paramFrobBall, Set.mem_ofPred_eq] at hw ⊢
    calc paramDist w W₀ ≤ C * paramDist (e w) (e W₀) := hdist2 w
      _ ≤ C * (ρ / C) := mul_le_mul_of_nonneg_left hw hC_pos.le
      _ = ρ := mul_div_cancel₀ ρ hC_pos.ne'
  have hsub_out : paramFrobBall W₀ ρ ⊆ e ⁻¹' paramFrobBall (e W₀) (C * ρ) := by
    intro w hw
    simp only [Set.mem_preimage, paramFrobBall, Set.mem_ofPred_eq] at hw ⊢
    exact (hdist1 w).trans (mul_le_mul_of_nonneg_left hw hC_pos.le)
  have hpull : ∀ r : ℝ, 0 < r → r < ρ₁ →
      HasVolumeScaling (paramVolume p q N) K₁ (e ⁻¹' paramFrobBall (e W₀) r) lam m := by
    intro r hr hr_lt
    have hK2 : HasVolumeScaling (paramVolume p q N) (fun w => K₂ (e w))
        (e ⁻¹' paramFrobBall (e W₀) r) lam m :=
      (hTarget r hr hr_lt).of_measure_equiv e hs hmeas rfl (fun _ => rfl)
    refine hK2.of_loss_equiv (a := b⁻¹) (b := a⁻¹) (inv_pos.mpr hb) (inv_pos.mpr ha) ?_ ?_
    · intro w _
      rw [inv_mul_le_iff₀ hb]
      exact hloss2 w
    · intro w _
      rw [le_inv_mul_iff₀ ha]
      exact hloss1 w
  have hlow := (hasVolumeScaling_iff.mp (hpull (ρ / C) (div_pos hρ hC_pos) hρC_lt)).1.mono_set hsub_in
  have hup := (hasVolumeScaling_iff.mp (hpull (C * ρ) (mul_pos hC_pos hρ) hCρ_lt)).2.mono_set hsub_out
  exact hasVolumeScaling_iff.mpr ⟨hlow, hup⟩

/-- Transport small-ball scaling across column congruence `W ↦ (W.1 * G, W.2 * G)` where
`Gᵀ M₀ G = M₁` and `IsUnit G.det`. -/
lemma small_ball_scaling_of_mul_right {p q N : ℕ}
    {M₀ M₁ : Matrix (Fin N) (Fin N) ℝ} (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsUnit G.det)
    (hCong : Gᵀ * M₀ * G = M₁)
    {W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    {lam : ℝ} {m : ℕ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hTarget : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      HasVolumeScaling (paramVolume p q N) (indefSymLoss M₁)
        (paramFrobBall (W₀.1 * G, W₀.2 * G) ρ) lam m) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall W₀ ρ) lam m := by
  let H := G⁻¹
  have hGH : G * H = 1 := Matrix.mul_nonsing_inv G hG
  have hHG : H * G = 1 := Matrix.nonsing_inv_mul G hG
  have hG_ne : G.det ≠ 0 := isUnit_iff_ne_zero.mp hG
  let e : (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ≃
      (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) := {
    toFun := fun w => (w.1 * G, w.2 * G)
    invFun := fun w => (w.1 * H, w.2 * H)
    left_inv := fun w => by ext i j <;> simp [Matrix.mul_assoc, hGH]
    right_inv := fun w => by ext i j <;> simp [Matrix.mul_assoc, hHG]
  }
  let C : ℝ := max 1 (max (Real.sqrt (frobeniusSq G)) (Real.sqrt (frobeniusSq H)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCG : Real.sqrt (frobeniusSq G) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCH : Real.sqrt (frobeniusSq H) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let MG : ℝ := max 1 (frobeniusSq G)
  let MH : ℝ := max 1 (frobeniusSq H)
  have hMG_pos : 0 < MG := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMH_pos : 0 < MH := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine small_ball_scaling_transport e
    (s := |G.det|⁻¹ ^ (p + q)) (C := C) (a := (MH ^ 2)⁻¹) (b := MG ^ 2)
    (pow_pos (inv_pos.mpr (abs_pos.mpr hG_ne)) (p + q)) hC1
    (inv_pos.mpr (sq_pos_of_pos hMH_pos)) (sq_pos_of_pos hMG_pos) hρ₁
    (fun A => paramVolume_preimage_mul_right G hG_ne A) ?_ ?_ ?_ ?_ hTarget
  · intro w
    unfold paramDist
    have h1 : frobeniusSq (w.1 * G - W₀.1 * G) ≤ frobeniusSq (w.1 - W₀.1) * frobeniusSq G := by
      rw [← Matrix.sub_mul]; exact frobeniusSq_mul_le _ _
    have h2 : frobeniusSq (w.2 * G - W₀.2 * G) ≤ frobeniusSq (w.2 - W₀.2) * frobeniusSq G := by
      rw [← Matrix.sub_mul]; exact frobeniusSq_mul_le _ _
    have hsum : frobeniusSq (w.1 * G - W₀.1 * G) + frobeniusSq (w.2 * G - W₀.2 * G) ≤
        C ^ 2 * (frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2)) := by
      have hG_le : frobeniusSq G ≤ C ^ 2 := by
        calc frobeniusSq G = (Real.sqrt (frobeniusSq G)) ^ 2 := (Real.sq_sqrt (frobeniusSq_nonneg G)).symm
          _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCG 2
      have hnn : 0 ≤ frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2) :=
        add_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _)
      nlinarith
    calc Real.sqrt (frobeniusSq (w.1 * G - W₀.1 * G) + frobeniusSq (w.2 * G - W₀.2 * G))
        ≤ Real.sqrt (C ^ 2 * (frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2))) :=
          Real.sqrt_le_sqrt hsum
      _ = C * Real.sqrt (frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2)) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (by linarith)]
  · intro w
    unfold paramDist
    have h1 : frobeniusSq (w.1 - W₀.1) ≤ frobeniusSq (w.1 * G - W₀.1 * G) * frobeniusSq H := by
      have : w.1 - W₀.1 = (w.1 * G - W₀.1 * G) * H := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hGH, Matrix.mul_one, Matrix.mul_one]
      rw [this]; exact frobeniusSq_mul_le _ _
    have h2 : frobeniusSq (w.2 - W₀.2) ≤ frobeniusSq (w.2 * G - W₀.2 * G) * frobeniusSq H := by
      have : w.2 - W₀.2 = (w.2 * G - W₀.2 * G) * H := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hGH, Matrix.mul_one, Matrix.mul_one]
      rw [this]; exact frobeniusSq_mul_le _ _
    have hsum : frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2) ≤
        C ^ 2 * (frobeniusSq (w.1 * G - W₀.1 * G) + frobeniusSq (w.2 * G - W₀.2 * G)) := by
      have hH_le : frobeniusSq H ≤ C ^ 2 := by
        calc frobeniusSq H = (Real.sqrt (frobeniusSq H)) ^ 2 := (Real.sq_sqrt (frobeniusSq_nonneg H)).symm
          _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCH 2
      have hnn : 0 ≤ frobeniusSq (w.1 * G - W₀.1 * G) + frobeniusSq (w.2 * G - W₀.2 * G) :=
        add_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _)
      nlinarith
    calc Real.sqrt (frobeniusSq (w.1 - W₀.1) + frobeniusSq (w.2 - W₀.2))
        ≤ Real.sqrt (C ^ 2 * (frobeniusSq (w.1 * G - W₀.1 * G) + frobeniusSq (w.2 * G - W₀.2 * G))) :=
          Real.sqrt_le_sqrt hsum
      _ = C * Real.sqrt (frobeniusSq (w.1 * G - W₀.1 * G) + frobeniusSq (w.2 * G - W₀.2 * G)) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (by linarith)]
  · intro w
    have hΔ : indefSymMap (w.1 * G) (w.2 * G) - M₁ = Gᵀ * (indefSymMap w.1 w.2 - M₀) * G := by
      rw [← hCong]; simp [indefSymMap, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hinv : indefSymMap w.1 w.2 - M₀ = Hᵀ * (indefSymMap (w.1 * G) (w.2 * G) - M₁) * H := by
      rw [hΔ]
      have hHtGt : Hᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGH, Matrix.transpose_one]
      calc indefSymMap w.1 w.2 - M₀
          = 1 * (indefSymMap w.1 w.2 - M₀) * 1 := by simp
        _ = (Hᵀ * Gᵀ) * (indefSymMap w.1 w.2 - M₀) * (G * H) := by rw [hHtGt, hGH]
        _ = Hᵀ * (Gᵀ * (indefSymMap w.1 w.2 - M₀) * G) * H := by simp only [Matrix.mul_assoc]
    unfold indefSymLoss
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hMH_pos)]
    calc frobeniusSq (indefSymMap w.1 w.2 - M₀)
        = frobeniusSq (Hᵀ * (indefSymMap (w.1 * G) (w.2 * G) - M₁) * H) := by rw [hinv]
      _ ≤ frobeniusSq (Hᵀ * (indefSymMap (w.1 * G) (w.2 * G) - M₁)) * frobeniusSq H :=
          frobeniusSq_mul_le _ _
      _ ≤ (frobeniusSq Hᵀ * frobeniusSq (indefSymMap (w.1 * G) (w.2 * G) - M₁)) * frobeniusSq H :=
          mul_le_mul_of_nonneg_right (frobeniusSq_mul_le _ _) (frobeniusSq_nonneg _)
      _ = (frobeniusSq H) ^ 2 * frobeniusSq (indefSymMap (w.1 * G) (w.2 * G) - M₁) := by
          rw [frobeniusSq_transpose]; ring
      _ ≤ MH ^ 2 * frobeniusSq (indefSymMap (w.1 * G) (w.2 * G) - M₁) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (frobeniusSq_nonneg H) (le_max_right _ _) 2) (frobeniusSq_nonneg _)
  · intro w
    have hΔ : indefSymMap (w.1 * G) (w.2 * G) - M₁ = Gᵀ * (indefSymMap w.1 w.2 - M₀) * G := by
      rw [← hCong]; simp [indefSymMap, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    unfold indefSymLoss
    calc frobeniusSq (indefSymMap (w.1 * G) (w.2 * G) - M₁)
        = frobeniusSq (Gᵀ * (indefSymMap w.1 w.2 - M₀) * G) := by rw [hΔ]
      _ ≤ frobeniusSq (Gᵀ * (indefSymMap w.1 w.2 - M₀)) * frobeniusSq G := frobeniusSq_mul_le _ _
      _ ≤ (frobeniusSq Gᵀ * frobeniusSq (indefSymMap w.1 w.2 - M₀)) * frobeniusSq G :=
          mul_le_mul_of_nonneg_right (frobeniusSq_mul_le _ _) (frobeniusSq_nonneg _)
      _ = (frobeniusSq G) ^ 2 * frobeniusSq (indefSymMap w.1 w.2 - M₀) := by
          rw [frobeniusSq_transpose]; ring
      _ ≤ MG ^ 2 * frobeniusSq (indefSymMap w.1 w.2 - M₀) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (frobeniusSq_nonneg G) (le_max_right _ _) 2) (frobeniusSq_nonneg _)

/-- Helper applying a `(p + q) × (p + q)` matrix `L` on the left of a stacked parameter pair. -/
def stackMulLeft {p q N : ℕ} (L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ :=
  (stackME p q N).symm (Matrix.of.symm (L * Matrix.of (stackME p q N w)))

lemma stackedMatrix_stackMulLeft {p q N : ℕ} (L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :
    stackedMatrix (stackMulLeft L w) = L * stackedMatrix w := by
  ext x j
  cases x <;> rfl

/-- Transport small-ball scaling across an `O(p, q)` stacked left action `W ↦ L * W`
(`Lᵀ J L = J`). -/
lemma small_ball_scaling_of_O_pq {p q N : ℕ} {M₀ : Matrix (Fin N) (Fin N) ℝ}
    (L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hL : Lᵀ * stdJ p q * L = stdJ p q)
    {W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    {lam : ℝ} {m : ℕ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hTarget : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀)
        (paramFrobBall (stackMulLeft L W₀) ρ) lam m) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall W₀ ρ) lam m := by
  have hdet : |L.det| = 1 := abs_det_eq_one_of_J_orth hL
  have hL_ne : L.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  let Linv := stdJ p q * Lᵀ * stdJ p q
  have hLinvL : Linv * L = 1 := by
    calc Linv * L = stdJ p q * (Lᵀ * stdJ p q * L) := by simp only [Linv, Matrix.mul_assoc]
      _ = stdJ p q * stdJ p q := by rw [hL]
      _ = 1 := stdJ_mul_self p q
  have hLLinv : L * Linv = 1 := mul_eq_one_comm.mp hLinvL
  let e : (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) ≃
      (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) := {
    toFun := stackMulLeft L
    invFun := stackMulLeft Linv
    left_inv := fun w => by
      have hst : stackedMatrix (stackMulLeft Linv (stackMulLeft L w)) = stackedMatrix w := by
        rw [stackedMatrix_stackMulLeft, stackedMatrix_stackMulLeft, ← Matrix.mul_assoc, hLinvL,
          Matrix.one_mul]
      apply Prod.ext <;> ext i j
      · exact congr_fun (congr_fun hst (Sum.inl i)) j
      · exact congr_fun (congr_fun hst (Sum.inr i)) j
    right_inv := fun w => by
      have hst : stackedMatrix (stackMulLeft L (stackMulLeft Linv w)) = stackedMatrix w := by
        rw [stackedMatrix_stackMulLeft, stackedMatrix_stackMulLeft, ← Matrix.mul_assoc, hLLinv,
          Matrix.one_mul]
      apply Prod.ext <;> ext i j
      · exact congr_fun (congr_fun hst (Sum.inl i)) j
      · exact congr_fun (congr_fun hst (Sum.inr i)) j
  }
  let nL := ∑ x : Fin p ⊕ Fin q, ∑ y : Fin p ⊕ Fin q, (L x y) ^ 2
  let nLinv := ∑ x : Fin p ⊕ Fin q, ∑ y : Fin p ⊕ Fin q, (Linv x y) ^ 2
  have hnL_nn : 0 ≤ nL := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnLinv_nn : 0 ≤ nLinv := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C : ℝ := max 1 (max (Real.sqrt nL) (Real.sqrt nLinv))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCL : Real.sqrt nL ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCLinv : Real.sqrt nLinv ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmeas : ∀ A, paramVolume p q N (e ⁻¹' A) = ENNReal.ofReal 1 * paramVolume p q N A := by
    intro A
    have h := paramVolume_preimage_stack_mul_left L hL_ne A
    change paramVolume p q N (stackMulLeft L ⁻¹' A) = ENNReal.ofReal (|L.det|⁻¹ ^ N) * paramVolume p q N A at h
    simpa [e, hdet] using h
  have hloss : ∀ w, indefSymLoss M₀ (e w) = indefSymLoss M₀ w := by
    intro w
    unfold indefSymLoss
    congr 2
    have h1 := stackedMatrix_transpose_mul_J_mul (e w)
    have h2 := stackedMatrix_transpose_mul_J_mul w
    rw [← h1, ← h2]
    change (stackedMatrix (stackMulLeft L w))ᵀ * stdJ p q * stackedMatrix (stackMulLeft L w) = _
    rw [stackedMatrix_stackMulLeft, Matrix.transpose_mul]
    calc (stackedMatrix w)ᵀ * Lᵀ * stdJ p q * (L * stackedMatrix w)
        = (stackedMatrix w)ᵀ * (Lᵀ * stdJ p q * L) * stackedMatrix w := by simp only [Matrix.mul_assoc]
      _ = (stackedMatrix w)ᵀ * stdJ p q * stackedMatrix w := by rw [hL]
  refine small_ball_scaling_transport e (s := 1) (C := C) (a := 1) (b := 1)
    zero_lt_one hC1 zero_lt_one zero_lt_one hρ₁ hmeas ?_ ?_
    (fun w => by rw [one_mul, hloss w]) (fun w => by rw [one_mul, hloss w]) hTarget
  · intro w
    rw [paramDist_eq_frobeniusSq_stacked, paramDist_eq_frobeniusSq_stacked]
    have hsub : ∀ x j, stackedMatrix (e w) x j - stackedMatrix (e W₀) x j =
        (L * (stackedMatrix w - stackedMatrix W₀)) x j := by
      intro x j
      change (stackedMatrix (stackMulLeft L w) - stackedMatrix (stackMulLeft L W₀)) x j = _
      rw [stackedMatrix_stackMulLeft, stackedMatrix_stackMulLeft, ← Matrix.mul_sub]
    simp_rw [hsub]
    have hbound := frobeniusSq_stacked_mul_le L (stackedMatrix w - stackedMatrix W₀)
    have hnL_le : nL ≤ C ^ 2 := by
      calc nL = (Real.sqrt nL) ^ 2 := (Real.sq_sqrt hnL_nn).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCL 2
    have hnn : 0 ≤ ∑ y : Fin p ⊕ Fin q, ∑ j : Fin N, (stackedMatrix w y j - stackedMatrix W₀ y j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (∑ x, ∑ j, ((L * (stackedMatrix w - stackedMatrix W₀)) x j) ^ 2) ≤
        C ^ 2 * (∑ y, ∑ j, (stackedMatrix w y j - stackedMatrix W₀ y j) ^ 2) :=
      hbound.trans (mul_le_mul_of_nonneg_right hnL_le hnn)
    calc Real.sqrt (∑ x, ∑ j, ((L * (stackedMatrix w - stackedMatrix W₀)) x j) ^ 2)
        ≤ Real.sqrt (C ^ 2 * ∑ y, ∑ j, (stackedMatrix w y j - stackedMatrix W₀ y j) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = C * Real.sqrt (∑ y, ∑ j, (stackedMatrix w y j - stackedMatrix W₀ y j) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (by linarith)]
  · intro w
    rw [paramDist_eq_frobeniusSq_stacked, paramDist_eq_frobeniusSq_stacked]
    have hsub : ∀ x j, stackedMatrix w x j - stackedMatrix W₀ x j =
        (Linv * (stackedMatrix (e w) - stackedMatrix (e W₀))) x j := by
      intro x j
      have h1 : stackedMatrix w - stackedMatrix W₀ =
          Linv * (stackedMatrix (stackMulLeft L w) - stackedMatrix (stackMulLeft L W₀)) := by
        rw [stackedMatrix_stackMulLeft, stackedMatrix_stackMulLeft, ← Matrix.mul_sub,
          ← Matrix.mul_assoc, hLinvL, Matrix.one_mul]
      exact congr_fun (congr_fun h1 x) j
    simp_rw [hsub]
    have hbound := frobeniusSq_stacked_mul_le Linv (stackedMatrix (e w) - stackedMatrix (e W₀))
    have hnLinv_le : nLinv ≤ C ^ 2 := by
      calc nLinv = (Real.sqrt nLinv) ^ 2 := (Real.sq_sqrt hnLinv_nn).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCLinv 2
    have hnn : 0 ≤ ∑ y : Fin p ⊕ Fin q, ∑ j : Fin N, (stackedMatrix (e w) y j - stackedMatrix (e W₀) y j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (∑ x, ∑ j, ((Linv * (stackedMatrix (e w) - stackedMatrix (e W₀))) x j) ^ 2) ≤
        C ^ 2 * (∑ y, ∑ j, (stackedMatrix (e w) y j - stackedMatrix (e W₀) y j) ^ 2) :=
      hbound.trans (mul_le_mul_of_nonneg_right hnLinv_le hnn)
    calc Real.sqrt (∑ x, ∑ j, ((Linv * (stackedMatrix (e w) - stackedMatrix (e W₀))) x j) ^ 2)
        ≤ Real.sqrt (C ^ 2 * ∑ y, ∑ j, (stackedMatrix (e w) y j - stackedMatrix (e W₀) y j) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = C * Real.sqrt (∑ y, ∑ j, (stackedMatrix (e w) y j - stackedMatrix (e W₀) y j) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (by linarith)]

/-! ### 2. Arithmetic step identities and block-rank helpers -/

lemma indefSymMultLoc_zero_eq_box (p q N : ℕ) :
    indefSymMultLoc p q N 0 0 0 = indefSymMultBox p q N 0 0 := by
  unfold indefSymMultLoc indefSymMultBox
  simp only [Nat.sub_zero, add_zero]
  by_cases hq : 1 ≤ q
  · have h0q : 0 < q := by omega
    simp [hq, h0q]
  · simp [hq]

lemma indefSymMultLoc_zero_step (p q n s : ℕ) :
    indefSymMultLoc (p + 1) (q + 1) (n + 1) 0 0 (s + 1) = indefSymMultLoc p q n 0 0 s := by
  unfold indefSymMultLoc
  dsimp only
  simp only [Nat.sub_zero, add_zero, zero_add]
  by_cases h : p = q ∧ 1 ≤ q ∧ q ≤ n ∧ s < q
  · have h' : p + 1 = q + 1 ∧ 1 ≤ q + 1 ∧ q + 1 ≤ n + 1 ∧ s + 1 < q + 1 := by omega
    simp only [h, h']
  · have h' : ¬ (p + 1 = q + 1 ∧ 1 ≤ q + 1 ∧ q + 1 ≤ n + 1 ∧ s + 1 < q + 1) := by omega
    simp only [h, h', ↓reduceIte]

lemma indefSymRlct_pos_step {p q n rPlus rMinus : ℕ}
    (hrp : rPlus ≤ p) (_hrm : rMinus ≤ q) (hrN : rPlus + rMinus ≤ n) :
    indefSymRlct (p + 1) q (n + 1) (rPlus + 1) rMinus =
      (((n + 1 : ℕ) : ℝ) / 2) + indefSymRlct p q n rPlus rMinus := by
  unfold indefSymRlct
  have hsub_p : p + 1 - (rPlus + 1) = p - rPlus := by omega
  have hsub_n : n + 1 - (rPlus + 1 + rMinus) = n - (rPlus + rMinus) := by omega
  simp only [hsub_p, hsub_n]
  push_cast
  ring

lemma indefSymRlct_neg_step {p q n rPlus rMinus : ℕ}
    (_hrp : rPlus ≤ p) (hrm : rMinus ≤ q) (hrN : rPlus + rMinus ≤ n) :
    indefSymRlct p (q + 1) (n + 1) rPlus (rMinus + 1) =
      (((n + 1 : ℕ) : ℝ) / 2) + indefSymRlct p q n rPlus rMinus := by
  unfold indefSymRlct
  have hsub_q : q + 1 - (rMinus + 1) = q - rMinus := by omega
  have hsub_n : n + 1 - (rPlus + (rMinus + 1)) = n - (rPlus + rMinus) := by omega
  simp only [hsub_q, hsub_n]
  push_cast
  ring

lemma indefSymMultLoc_pos_step (p q n rPlus rMinus s : ℕ) :
    indefSymMultLoc (p + 1) q (n + 1) (rPlus + 1) rMinus (s + 1) =
      indefSymMultLoc p q n rPlus rMinus s := by
  unfold indefSymMultLoc
  have h1 : p + 1 - (rPlus + 1) = p - rPlus := by omega
  have h2 : n + 1 - (rPlus + 1 + rMinus) = n - (rPlus + rMinus) := by omega
  have h3 : (s + 1 < rPlus + 1 + rMinus + (q - rMinus)) ↔ (s < rPlus + rMinus + (q - rMinus)) := by
    omega
  simp only [h1, h2, h3]

lemma indefSymMultLoc_neg_step (p q n rPlus rMinus s : ℕ) :
    indefSymMultLoc p (q + 1) (n + 1) rPlus (rMinus + 1) (s + 1) =
      indefSymMultLoc p q n rPlus rMinus s := by
  unfold indefSymMultLoc
  have h1 : q + 1 - (rMinus + 1) = q - rMinus := by omega
  have h2 : n + 1 - (rPlus + (rMinus + 1)) = n - (rPlus + rMinus) := by omega
  have h3 : (s + 1 < rPlus + (rMinus + 1) + (q - rMinus)) ↔ (s < rPlus + rMinus + (q - rMinus)) := by
    omega
  simp only [h1, h2, h3]

lemma indefSymMultLoc_le_box (p q N rPlus rMinus rankW : ℕ) :
    indefSymMultLoc p q N rPlus rMinus rankW ≤ indefSymMultBox p q N rPlus rMinus := by
  unfold indefSymMultLoc indefSymMultBox
  dsimp only
  split_ifs <;> omega

lemma one_le_indefSymMultBox (p q N rPlus rMinus : ℕ) :
    1 ≤ indefSymMultBox p q N rPlus rMinus := by
  unfold indefSymMultBox
  dsimp only
  split_ifs <;> omega

lemma one_le_indefSymMultLoc (p q N rPlus rMinus rankW : ℕ) :
    1 ≤ indefSymMultLoc p q N rPlus rMinus rankW := by
  unfold indefSymMultLoc
  dsimp only
  split_ifs <;> omega

lemma indefSymMultLoc_eq_box_of_lt_or_one {p q N rPlus rMinus rankW : ℕ}
    (h : indefSymMultBox p q N rPlus rMinus = 1 ∨
      rankW < rPlus + rMinus + (q - rMinus)) :
    indefSymMultLoc p q N rPlus rMinus rankW = indefSymMultBox p q N rPlus rMinus := by
  unfold indefSymMultLoc indefSymMultBox
  unfold indefSymMultBox at h
  dsimp only at h ⊢
  rcases h with h1 | h2
  · split_ifs at h1 ⊢ <;> omega
  · split_ifs <;> omega

lemma rank_splitLead_one_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    ((splitFirstColEquiv (m + 1) n).symm (e0 m, (splitFirstRowEquiv m n).symm (0, T))).rank =
      1 + T.rank := by
  let fR : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := {
    toFun := Sum.elim (fun _ => 0) Fin.succ
    invFun := Fin.cases (Sum.inl 0) Sum.inr
    left_inv := fun x => by cases x with | inl i => fin_cases i; rfl | inr i => rfl
    right_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i
  }
  let fC : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := {
    toFun := Sum.elim (fun _ => 0) Fin.succ
    invFun := Fin.cases (Sum.inl 0) Sum.inr
    left_inv := fun x => by cases x with | inl i => fin_cases i; rfl | inr i => rfl
    right_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i
  }
  let M := (splitFirstColEquiv (m + 1) n).symm (e0 m, (splitFirstRowEquiv m n).symm (0, T))
  have hsub : M.submatrix fR fC = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 T := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i; fin_cases j
      simp [M, fR, fC, splitFirstColEquiv_symm_apply, e0_apply]
    · fin_cases i
      simp [M, fR, fC, splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero]
    · fin_cases j
      simp [M, fR, fC, splitFirstColEquiv_symm_apply, e0_apply]
    · simp [M, fR, fC, splitFirstColEquiv_symm_apply, splitFirstRow_symm_succ]
  rw [← Matrix.rank_submatrix M fR fC, hsub]
  exact rank_fromBlocks_one_zero T

lemma stackedRank_pos_pivot_step {p q n : ℕ}
    (T : Matrix (Fin p) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ) :
    stackedRank
      ((splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, T)),
       (splitFirstColEquiv q n).symm (0, S)) = 1 + stackedRank (T, S) := by
  let fR : Fin 1 ⊕ (Fin p ⊕ Fin q) ≃ Fin (p + 1) ⊕ Fin q := {
    toFun := fun x => match x with
      | Sum.inl _ => Sum.inl 0
      | Sum.inr (Sum.inl i) => Sum.inl i.succ
      | Sum.inr (Sum.inr j) => Sum.inr j
    invFun := fun y => match y with
      | Sum.inl i => Fin.cases (Sum.inl 0) (fun i' => Sum.inr (Sum.inl i')) i
      | Sum.inr j => Sum.inr (Sum.inr j)
    left_inv := fun x => by
      rcases x with i | (i | j)
      · fin_cases i; rfl
      · rfl
      · rfl
    right_inv := fun y => by
      rcases y with i | j
      · exact Fin.cases rfl (fun _ => rfl) i
      · rfl
  }
  let fC : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := {
    toFun := Sum.elim (fun _ => 0) Fin.succ
    invFun := Fin.cases (Sum.inl 0) Sum.inr
    left_inv := fun x => by cases x with | inl i => fin_cases i; rfl | inr i => rfl
    right_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i
  }
  let W := ((splitFirstColEquiv (p + 1) n).symm (e0 p, (splitFirstRowEquiv p n).symm (0, T)),
            (splitFirstColEquiv q n).symm (0, S))
  have hsub : (stackedMatrix W).submatrix fR fC =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (stackedMatrix (T, S)) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | j
    · fin_cases i; fin_cases j
      change W.1 0 0 = 1
      simp [W, splitFirstColEquiv_symm_apply, e0_apply]
    · fin_cases i
      change W.1 0 j.succ = 0
      simp [W, splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero]
    · fin_cases j
      change W.1 i.succ 0 = 0
      simp [W, splitFirstColEquiv_symm_apply, e0_apply]
    · change W.1 i.succ j.succ = T i j
      simp [W, splitFirstColEquiv_symm_apply, splitFirstRow_symm_succ]
    · fin_cases j
      change W.2 i 0 = 0
      simp [W, splitFirstColEquiv_symm_apply]
    · change W.2 i j.succ = S i j
      simp [W, splitFirstColEquiv_symm_apply]
  unfold stackedRank
  rw [← Matrix.rank_submatrix (stackedMatrix W) fR fC, hsub]
  exact rank_fromBlocks_one_zero (stackedMatrix (T, S))

lemma stackedRank_neg_pivot_step {p q n : ℕ}
    (T : Matrix (Fin p) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ) :
    stackedRank
      ((splitFirstColEquiv p n).symm (0, T),
       (splitFirstColEquiv (q + 1) n).symm (e0 q, (splitFirstRowEquiv q n).symm (0, S))) =
      1 + stackedRank (T, S) := by
  have hswap : ∀ {a b c : ℕ} (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin b) (Fin c) ℝ),
      stackedRank (A, B) = stackedRank (B, A) := by
    intro a b c A B
    unfold stackedRank
    rw [← Matrix.rank_submatrix (stackedMatrix (A, B)) (Equiv.sumComm (Fin b) (Fin a)) (Equiv.refl _)]
    congr 1
    ext x j
    cases x <;> rfl
  rw [hswap, stackedRank_pos_pivot_step S T, hswap]

/-! ### 3. Isotropic zero canonicalization and strong induction (`M₀ = 0`) -/

/-- Exact small-ball scaling at ANY zero `W₀` of `K_{p, q, 0}` (`M₀ = 0`), by strong induction on
`s = stackedRank W₀` using `local_isotropic_pivot_scaling` and `zeroTarget_origin_ball_rlct`. -/
theorem zeroTarget_local_small_ball_rlct (s : ℕ) :
    ∀ {p q N : ℕ} (W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ),
      indefSymMap W₀.1 W₀.2 = 0 → stackedRank W₀ = s →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        HasVolumeScaling (paramVolume p q N)
          (indefSymLoss (p := p) (q := q) (0 : Matrix (Fin N) (Fin N) ℝ))
          (paramFrobBall W₀ ρ)
          (indefSymRlct p q N 0 0) (indefSymMultLoc p q N 0 0 s) := by
  induction s with
  | zero =>
    intro p q N W₀ _ hrank
    have hW0 : W₀ = 0 := by
      have hst : stackedMatrix W₀ = 0 := by
        have hker : LinearMap.range (stackedMatrix W₀).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp hrank
        ext x j
        have hcol : (stackedMatrix W₀).mulVec (Pi.single j 1) ∈ LinearMap.range (stackedMatrix W₀).mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        rw [hker, Submodule.mem_bot] at hcol
        have hx := congr_fun hcol x
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hx
      apply Prod.ext <;> ext i j
      · exact congr_fun (congr_fun hst (Sum.inl i)) j
      · exact congr_fun (congr_fun hst (Sum.inr i)) j
    rw [hW0, indefSymMultLoc_zero_eq_box]
    exact ⟨1, zero_lt_one, fun ρ hρ _ => zeroTarget_origin_ball_rlct p q N hρ⟩
  | succ s ih =>
    intro p q N W₀ hZero hrank
    have hEq : W₀.1ᵀ * W₀.1 = W₀.2ᵀ * W₀.2 := sub_eq_zero.mp hZero
    have hU_rank : W₀.1.rank = s + 1 := by
      have h1 : stackedRank W₀ = W₀.1.rank := (stackedRank_eq_of_gram_eq W₀.1 W₀.2 hEq).1
      omega
    have hV_rank : W₀.2.rank = s + 1 := by
      have h1 : stackedRank W₀ = W₀.2.rank :=
        (stackedRank_eq_of_gram_eq W₀.1 W₀.2 hEq).1.trans
          (stackedRank_eq_of_gram_eq W₀.1 W₀.2 hEq).2
      omega
    have hp_pos : 1 ≤ p := by
      by_contra h; push Not at h
      have hp0 : p = 0 := by omega
      subst hp0
      have : W₀.1.rank = 0 := by
        rw [Matrix.rank]; exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
      omega
    have hq_pos : 1 ≤ q := by
      by_contra h; push Not at h
      have hq0 : q = 0 := by omega
      subst hq0
      have : W₀.2.rank = 0 := by
        rw [Matrix.rank]; exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
      omega
    have hN_pos : 1 ≤ N := by
      by_contra h; push Not at h
      have hN0 : N = 0 := by omega
      subst hN0
      have : W₀.1.rank ≤ 0 := by
        simpa using Matrix.rank_le_width W₀.1
      omega
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    -- Spectral diagonalization of `A = U₀ᵀ U₀ = V₀ᵀ V₀ ≠ 0`
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := W₀.1ᵀ * W₀.1
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    let O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (hA_herm.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    have hOtO : Oᵀ * O = 1 := by
      simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hOtO
    have hO_diag : Oᵀ * A * O = Matrix.diagonal hA_herm.eigenvalues := by
      have hspec := hA_herm.spectral_theorem
      have h1 : A = O * Matrix.diagonal hA_herm.eigenvalues * Oᵀ := by
        simpa [O, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
      calc Oᵀ * A * O = Oᵀ * (O * Matrix.diagonal hA_herm.eigenvalues * Oᵀ) * O := by
            conv_lhs => rw [h1]
        _ = (Oᵀ * O) * Matrix.diagonal hA_herm.eigenvalues * (Oᵀ * O) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hA_herm.eigenvalues := by rw [hOtO, Matrix.one_mul, Matrix.mul_one]
    have heig_nn : ∀ j : Fin (n + 1), 0 ≤ hA_herm.eigenvalues j := by
      intro j
      have hjj := congr_fun (congr_fun hO_diag j) j
      have hcol : (Oᵀ * A * O) j j = vecNormSq (fun i => (W₀.1 * O) i j) := by
        have h1 : Oᵀ * A * O = (W₀.1 * O)ᵀ * (W₀.1 * O) := by
          simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [h1, Matrix.mul_apply]
        simp only [vecNormSq, Matrix.transpose_apply, sq]
      rw [hcol, Matrix.diagonal_apply_eq] at hjj
      rw [← hjj]
      exact vecNormSq_nonneg _
    have hex_pos : ∃ j₀ : Fin (n + 1), 0 < hA_herm.eigenvalues j₀ := by
      by_contra h
      push Not at h
      have hall0 : hA_herm.eigenvalues = 0 := funext fun j => le_antisymm (h j) (heig_nn j)
      have hA0 : A = 0 := by
        calc A = 1 * A * 1 := by simp
          _ = (O * Oᵀ) * A * (O * Oᵀ) := by rw [hOOt]
          _ = O * (Oᵀ * A * O) * Oᵀ := by simp only [Matrix.mul_assoc]
          _ = O * Matrix.diagonal hA_herm.eigenvalues * Oᵀ := by rw [hO_diag]
          _ = 0 := by simp [hall0]
      have hArank : A.rank = s + 1 := by
        simpa [A] using (Matrix.rank_transpose_mul_self W₀.1).trans hU_rank
      rw [hA0, Matrix.rank_zero] at hArank
      omega
    rcases hex_pos with ⟨j₀, hj₀_pos⟩
    let μ := hA_herm.eigenvalues j₀
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) id σ
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal fun j : Fin (n + 1) => if j = 0 then (Real.sqrt μ)⁻¹ else 1
    let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := O * P * D
    have hP_orth : Pᵀ * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · simp only [↓reduceIte, one_mul, Equiv.apply_eq_iff_eq]
      · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_det : P.det ≠ 0 := by
      have := abs_det_eq_one_of_orth hP_orth
      intro h0; rw [h0, abs_zero] at this; norm_num at this
    have hO_det : O.det ≠ 0 := by
      have := abs_det_eq_one_of_orth hOtO
      intro h0; rw [h0, abs_zero] at this; norm_num at this
    have hD_det : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      split_ifs
      · exact inv_ne_zero (Real.sqrt_pos.mpr hj₀_pos).ne'
      · exact one_ne_zero
    have hG_unit : IsUnit G.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hO_det hP_det) hD_det
    have hG_cong : Gᵀ * (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * G = 0 := by simp
    -- Step 1: reduce `W₀` to `W₁ = (W₀.1 * G, W₀.2 * G)`
    let U₁ := W₀.1 * G
    let V₁ := W₀.2 * G
    have hGram1 : U₁ᵀ * U₁ = Gᵀ * A * G := by
      simp [U₁, A, Matrix.transpose_mul, Matrix.mul_assoc]
    have hGram1V : V₁ᵀ * V₁ = U₁ᵀ * U₁ := by
      calc V₁ᵀ * V₁ = Gᵀ * (W₀.2ᵀ * W₀.2) * G := by
            simp only [V₁, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Gᵀ * (W₀.1ᵀ * W₀.1) * G := by rw [← hEq]
        _ = U₁ᵀ * U₁ := by simp only [U₁, Matrix.transpose_mul, Matrix.mul_assoc]
    have hGtAG : Gᵀ * A * G =
        Matrix.diagonal fun j : Fin (n + 1) =>
          if j = 0 then (1 : ℝ) else hA_herm.eigenvalues (σ j) := by
      have h1 : Pᵀ * Matrix.diagonal hA_herm.eigenvalues * P =
          Matrix.diagonal fun j : Fin (n + 1) => hA_herm.eigenvalues (σ j) := by
        ext i j
        simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.diagonal_apply, Matrix.one_apply]
        calc ∑ x, (∑ k, (if k = σ i then 1 else 0) * (if k = x then hA_herm.eigenvalues k else 0)) *
              (if x = σ j then 1 else 0)
            = ∑ x, (if σ i = x then hA_herm.eigenvalues (σ i) else 0) *
                (if x = σ j then 1 else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              congr 1
              rw [Finset.sum_eq_single (σ i)]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = if i = j then hA_herm.eigenvalues (σ i) else 0 := by
              rw [Finset.sum_eq_single (σ j)]
              · by_cases hij : i = j
                · subst hij; simp
                · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
                  simp [hij, hne]
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
      calc Gᵀ * A * G = Dᵀ * (Pᵀ * (Oᵀ * A * O) * P) * D := by
            simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = D * Matrix.diagonal (fun j => hA_herm.eigenvalues (σ j)) * D := by
            rw [hO_diag, h1]; simp [D]
        _ = Matrix.diagonal fun j : Fin (n + 1) =>
              if j = 0 then (1 : ℝ) else hA_herm.eigenvalues (σ j) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              by_cases hi : i = 0
              · subst hi
                have hσ0 : σ 0 = j₀ := Equiv.swap_apply_left 0 j₀
                simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ↓reduceIte, hσ0]
                have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hj₀_pos).ne'
                calc (Real.sqrt μ)⁻¹ * μ * (Real.sqrt μ)⁻¹
                    = ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹) * (Real.sqrt μ * Real.sqrt μ) := by
                      rw [Real.mul_self_sqrt hj₀_pos.le]; ring
                  _ = 1 := by field_simp [hsq]
              · simp [D, hi]
            · simp [D, hij]
    -- Step 2: align first columns of `U₁` and `V₁` by `Qu, Qv`
    let u₁ : Fin (p' + 1) → ℝ := fun i => U₁ i 0
    let v₁ : Fin (q' + 1) → ℝ := fun i => V₁ i 0
    have hu₁_norm : vecNormSq u₁ = 1 := by
      have h00 := congr_fun (congr_fun (hGram1.trans hGtAG) 0) 0
      simpa [u₁, vecNormSq, Matrix.mul_apply, Matrix.transpose_apply, sq] using h00
    have hv₁_norm : vecNormSq v₁ = 1 := by
      have h00 := congr_fun (congr_fun (hGram1V.trans (hGram1.trans hGtAG)) 0) 0
      simpa [v₁, vecNormSq, Matrix.mul_apply, Matrix.transpose_apply, sq] using h00
    let Qu := householderMat u₁
    let Qv := householderMat v₁
    have hQu : Quᵀ * Qu = 1 := householderMat_transpose_mul_self u₁
    have hQv : Qvᵀ * Qv = 1 := householderMat_transpose_mul_self v₁
    let L : Matrix (Fin (p' + 1) ⊕ Fin (q' + 1)) (Fin (p' + 1) ⊕ Fin (q' + 1)) ℝ :=
      Matrix.fromBlocks Qu 0 0 Qv
    have hL_orth : Lᵀ * stdJ (p' + 1) (q' + 1) * L = stdJ (p' + 1) (q' + 1) := by
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · have hij := congr_fun (congr_fun hQu i) j
        simp only [L, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, Matrix.diagonal_apply, Sum.elim_inl, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, Sum.inl.injEq] at hij ⊢
        calc ∑ x, (∑ k, Qu k i * if k = x then (1 : ℝ) else 0) * Qu x j
            = ∑ x, Qu x i * Qu x j := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = if i = j then (1 : ℝ) else 0 := by
              rw [← Matrix.one_apply, ← hij]
      · simp [L, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]
      · simp [L, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]
      · have hij := congr_fun (congr_fun hQv i) j
        simp only [L, stdJ, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.diagonal_apply, Sum.elim_inr, zero_mul, mul_zero,
          Finset.sum_const_zero, zero_add, Sum.inr.injEq] at hij ⊢
        calc ∑ x, (∑ k, Qv k i * if k = x then (-1 : ℝ) else 0) * Qv x j
            = -(∑ x, Qv x i * Qv x j) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = -(if i = j then (1 : ℝ) else 0) := by
              rw [← Matrix.one_apply, ← hij]
          _ = if i = j then (-1 : ℝ) else 0 := by split_ifs <;> ring
    let W₂ := stackMulLeft L (U₁, V₁)
    have hW₂_eq : W₂ = (Qu * U₁, Qv * V₁) := by
      apply Prod.ext <;> ext i j
      · have h1 := congr_fun (congr_fun (stackedMatrix_stackMulLeft L (U₁, V₁)) (Sum.inl i)) j
        rw [Matrix.mul_apply, Fintype.sum_sum_type] at h1
        change W₂.1 i j = (∑ a, L (Sum.inl i) (Sum.inl a) * U₁ a j) +
          ∑ b, L (Sum.inl i) (Sum.inr b) * V₁ b j at h1
        simpa [L, Matrix.mul_apply] using h1
      · have h1 := congr_fun (congr_fun (stackedMatrix_stackMulLeft L (U₁, V₁)) (Sum.inr i)) j
        rw [Matrix.mul_apply, Fintype.sum_sum_type] at h1
        change W₂.2 i j = (∑ a, L (Sum.inr i) (Sum.inl a) * U₁ a j) +
          ∑ b, L (Sum.inr i) (Sum.inr b) * V₁ b j at h1
        simpa [L, Matrix.mul_apply] using h1
    let TStar : Matrix (Fin p') (Fin n) ℝ := Matrix.of fun i j => (Qu * U₁) i.succ j.succ
    let SStar : Matrix (Fin q') (Fin n) ℝ := Matrix.of fun i j => (Qv * V₁) i.succ j.succ
    have hW₂_canon : W₂ =
        ((splitFirstColEquiv (p' + 1) n).symm (e0 p', (splitFirstRowEquiv p' n).symm (0, TStar)),
         (splitFirstColEquiv (q' + 1) n).symm (e0 q', (splitFirstRowEquiv q' n).symm (0, SStar))) := by
      rw [hW₂_eq]
      have hQu_col0 : ∀ i, (Qu * U₁) i 0 = e0 p' i := by
        intro i
        have h1 : (Qu * U₁) i 0 = (Qu.mulVec u₁) i := by
          simp [u₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [h1, householderMat_mulVec_self u₁, hu₁_norm, Real.sqrt_one, one_smul]
      have hQv_col0 : ∀ i, (Qv * V₁) i 0 = e0 q' i := by
        intro i
        have h1 : (Qv * V₁) i 0 = (Qv.mulVec v₁) i := by
          simp [v₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [h1, householderMat_mulVec_self v₁, hv₁_norm, Real.sqrt_one, one_smul]
      have hQu_row0 : ∀ j : Fin n, (Qu * U₁) 0 j.succ = 0 := by
        intro j
        have h0j : ((Qu * U₁)ᵀ * (Qu * U₁)) 0 j.succ = 0 := by
          have h1 : (Qu * U₁)ᵀ * (Qu * U₁) = U₁ᵀ * U₁ := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Quᵀ, hQu, Matrix.one_mul]
          rw [h1, hGram1, hGtAG]
          exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm
        have hsum : ((Qu * U₁)ᵀ * (Qu * U₁)) 0 j.succ = (Qu * U₁) 0 j.succ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hQu_col0, e0_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      have hQv_row0 : ∀ j : Fin n, (Qv * V₁) 0 j.succ = 0 := by
        intro j
        have h0j : ((Qv * V₁)ᵀ * (Qv * V₁)) 0 j.succ = 0 := by
          have h1 : (Qv * V₁)ᵀ * (Qv * V₁) = V₁ᵀ * V₁ := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qvᵀ, hQv, Matrix.one_mul]
          rw [h1, hGram1V, hGram1, hGtAG]
          exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm
        have hsum : ((Qv * V₁)ᵀ * (Qv * V₁)) 0 j.succ = (Qv * V₁) 0 j.succ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hQv_col0, e0_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      apply Prod.ext
      · ext i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [splitFirstColEquiv_symm_apply, hQu_col0]
        · refine Fin.cases ?_ (fun i' => ?_) i
          · simp [splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero, hQu_row0]
          · simp [splitFirstColEquiv_symm_apply, splitFirstRow_symm_succ, TStar]
      · ext i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [splitFirstColEquiv_symm_apply, hQv_col0]
        · refine Fin.cases ?_ (fun i' => ?_) i
          · simp [splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero, hQv_row0]
          · simp [splitFirstColEquiv_symm_apply, splitFirstRow_symm_succ, SStar]
    -- Residual zero `(TStar, SStar)` has `indefSymMap = 0` and `stackedRank = s`
    have hTS_gram : TStarᵀ * TStar = SStarᵀ * SStar := by
      have hW2_gram : W₂.1ᵀ * W₂.1 = W₂.2ᵀ * W₂.2 := by
        rw [hW₂_eq]
        have h1 : (Qu * U₁)ᵀ * (Qu * U₁) = U₁ᵀ * U₁ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Quᵀ, hQu, Matrix.one_mul]
        have h2 : (Qv * V₁)ᵀ * (Qv * V₁) = V₁ᵀ * V₁ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qvᵀ, hQv, Matrix.one_mul]
        rw [h1, h2, hGram1V]
      ext i j
      have hij := congr_fun (congr_fun hW2_gram i.succ) j.succ
      rw [hW₂_canon] at hij
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero, splitFirstRow_symm_succ] using hij
    have hTS_zero : indefSymMap TStar SStar = 0 := sub_eq_zero.mpr hTS_gram
    have hW2_rank : stackedRank W₂ = s + 1 := by
      have hLdet : IsUnit L.det := by
        rw [isUnit_iff_ne_zero]
        have h := abs_det_eq_one_of_J_orth hL_orth
        intro h0; rw [h0, abs_zero] at h; norm_num at h
      have hst1 : stackedMatrix (U₁, V₁) = stackedMatrix W₀ * G := by
        ext x j
        rw [Matrix.mul_apply]
        cases x with
        | inl i => change (W₀.1 * G) i j = _; rw [Matrix.mul_apply]; rfl
        | inr i => change (W₀.2 * G) i j = _; rw [Matrix.mul_apply]; rfl
      unfold stackedRank
      rw [stackedMatrix_stackMulLeft, hst1, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hLdet,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG_unit]
      exact hrank
    have hTS_rank : stackedRank (TStar, SStar) = s := by
      have hW2_gram : W₂.1ᵀ * W₂.1 = W₂.2ᵀ * W₂.2 := by
        rw [hW₂_eq]
        have h1 : (Qu * U₁)ᵀ * (Qu * U₁) = U₁ᵀ * U₁ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Quᵀ, hQu, Matrix.one_mul]
        have h2 : (Qv * V₁)ᵀ * (Qv * V₁) = V₁ᵀ * V₁ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qvᵀ, hQv, Matrix.one_mul]
        rw [h1, h2, hGram1V]
      have h1 : stackedRank W₂ = W₂.1.rank := (stackedRank_eq_of_gram_eq W₂.1 W₂.2 hW2_gram).1
      have h2 : W₂.1.rank = 1 + TStar.rank := by
        rw [hW₂_canon]; exact rank_splitLead_one_zero TStar
      have h3 : stackedRank (TStar, SStar) = TStar.rank :=
        (stackedRank_eq_of_gram_eq TStar SStar hTS_gram).1
      omega
    -- Apply IH, local isotropic pivot recursion, and transport back
    obtain ⟨ρ₁, hρ₁, hIH⟩ := ih (TStar, SStar) hTS_zero hTS_rank
    obtain ⟨ρ₂, hρ₂, hPiv⟩ := local_isotropic_pivot_scaling TStar SStar hρ₁ hIH
    have hlam : (((n + 1 : ℕ) : ℝ) / 2) + indefSymRlct p' q' n 0 0 =
        indefSymRlct (p' + 1) (q' + 1) (n + 1) 0 0 := by
      have := indefSymRlct_zero_step p' q' n
      linarith
    have hmult : indefSymMultLoc p' q' n 0 0 s =
        indefSymMultLoc (p' + 1) (q' + 1) (n + 1) 0 0 (s + 1) :=
      (indefSymMultLoc_zero_step p' q' n s).symm
    have hW2_scale : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₂ →
        HasVolumeScaling (paramVolume (p' + 1) (q' + 1) (n + 1))
          (indefSymLoss (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
          (paramFrobBall (stackMulLeft L (U₁, V₁)) ρ)
          (indefSymRlct (p' + 1) (q' + 1) (n + 1) 0 0)
          (indefSymMultLoc (p' + 1) (q' + 1) (n + 1) 0 0 (s + 1)) := by
      intro ρ hρ hlt
      have h := hPiv ρ hρ hlt
      rw [hlam, hmult] at h
      simpa [W₂, hW₂_canon] using h
    obtain ⟨ρ₃, hρ₃, hU1V1⟩ := small_ball_scaling_of_O_pq L hL_orth hρ₂ hW2_scale
    exact small_ball_scaling_of_mul_right G hG_unit hG_cong hρ₃ hU1V1

/-! ### 4. Nonzero-target recursive peeling (`nonzeroTarget_small_ball_rlct`) -/

lemma stdInertiaMatrix_pos_step (n rPlus rMinus : ℕ) :
    stdInertiaMatrix (n + 1) (rPlus + 1) rMinus = diagExtend 1 (stdInertiaMatrix n rPlus rMinus) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [stdInertiaMatrix, diagExtend]
  · simp only [stdInertiaMatrix, diagExtend, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm
  · simp only [stdInertiaMatrix, diagExtend, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')
  · simp only [stdInertiaMatrix, diagExtend, Matrix.diagonal_apply, Matrix.of_apply, Fin.cases_succ,
      Fin.succ_inj, Fin.val_succ, Nat.add_lt_add_iff_right]
    have hadd : i'.1 + 1 < rPlus + 1 + rMinus ↔ i'.1 < rPlus + rMinus := by omega
    simp only [hadd]

lemma stdInertiaMatrix_neg_step (n rMinus : ℕ) :
    stdInertiaMatrix (n + 1) 0 (rMinus + 1) = diagExtend (-1) (stdInertiaMatrix n 0 rMinus) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [stdInertiaMatrix, diagExtend]
  · simp only [stdInertiaMatrix, diagExtend, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm
  · simp only [stdInertiaMatrix, diagExtend, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')
  · simp only [stdInertiaMatrix, diagExtend, Matrix.diagonal_apply, Matrix.of_apply, Fin.cases_succ,
      Fin.succ_inj, Fin.val_succ, zero_add, Nat.add_lt_add_iff_right, Nat.not_lt_zero, ↓reduceIte]

lemma stdInertiaMatrix_zero (N : ℕ) : stdInertiaMatrix N 0 0 = 0 := by
  ext i j
  simp [stdInertiaMatrix, Matrix.diagonal_apply]

/-- Canonical Witt frame predicate for a zero `W` of `stdInertiaMatrix N rPlus rMinus`. -/
def IsWittCanonical {p q N : ℕ} (rPlus rMinus : ℕ)
    (W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) : Prop :=
  indefSymMap W.1 W.2 = stdInertiaMatrix N rPlus rMinus ∧
  (∀ (j : Fin N), (j : ℕ) < rPlus →
    (∀ i : Fin p, W.1 i j = if (i : ℕ) = (j : ℕ) then 1 else 0) ∧
    (∀ i : Fin q, W.2 i j = 0)) ∧
  (∀ (j : Fin N), rPlus ≤ (j : ℕ) → (j : ℕ) < rPlus + rMinus →
    (∀ i : Fin p, W.1 i j = 0) ∧
    (∀ i : Fin q, W.2 i j = if (i : ℕ) = (j : ℕ) - rPlus then 1 else 0)) ∧
  (∀ (j : Fin N), rPlus + rMinus ≤ (j : ℕ) →
    (∀ i : Fin p, (i : ℕ) < rPlus → W.1 i j = 0) ∧
    (∀ i : Fin q, (i : ℕ) < rMinus → W.2 i j = 0))

/-- Peeling `rMinus` negative pivots on canonical Witt zeros of `stdInertiaMatrix N 0 rMinus`. -/
lemma wittCanonical_neg_peel (rMinus : ℕ) :
    ∀ {p q N : ℕ}, rMinus ≤ q → rMinus ≤ N →
      ∀ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
        IsWittCanonical 0 rMinus W →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
          HasVolumeScaling (paramVolume p q N) (indefSymLoss (stdInertiaMatrix N 0 rMinus))
            (paramFrobBall W ρ)
            (indefSymRlct p q N 0 rMinus) (indefSymMultLoc p q N 0 rMinus (stackedRank W)) := by
  induction rMinus with
  | zero =>
    intro p q N _ _ W hCan
    have hZero : indefSymMap W.1 W.2 = 0 := by
      rw [hCan.1, stdInertiaMatrix_zero]
    rw [stdInertiaMatrix_zero]
    exact zeroTarget_local_small_ball_rlct (stackedRank W) W hZero rfl
  | succ rM ih =>
    intro p q N hrm hrN W hCan
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rcases hCan with ⟨hZero, _, hNeg, hTail⟩
    let TStar : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun i j => W.1 i j.succ
    let SStar : Matrix (Fin q') (Fin n) ℝ := Matrix.of fun i j => W.2 i.succ j.succ
    have hW_eq : W =
        ((splitFirstColEquiv p n).symm (0, TStar),
         (splitFirstColEquiv (q' + 1) n).symm (e0 q', (splitFirstRowEquiv q' n).symm (0, SStar))) := by
      have hcol0 := hNeg 0 (by simp) (by simp)
      apply Prod.ext
      · ext i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [splitFirstColEquiv_symm_apply, hcol0.1 i]
        · simp [splitFirstColEquiv_symm_apply, TStar]
      · ext i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [splitFirstColEquiv_symm_apply, Matrix.of_apply, Fin.cases_zero, e0_apply,
            hcol0.2 i, Fin.val_zero, Nat.zero_sub]
          by_cases hi : i = 0
          · subst hi; simp
          · have hi_ne : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
            simp [hi, hi_ne]
        · refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [splitFirstColEquiv_symm_apply, Matrix.of_apply, Fin.cases_succ,
              splitFirstRow_symm_zero, Pi.zero_apply]
            by_cases hj : j'.1 + 1 < rM + 1
            · have h2 := (hNeg j'.succ (by simp) (by simp; omega)).2 0
              simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero] at h2
              have : (0 : ℕ) ≠ j'.1 + 1 := by omega
              simpa [this] using h2
            · exact (hTail j'.succ (by simp; omega)).2 0 (by simp)
          · simp [splitFirstColEquiv_symm_apply, splitFirstRow_symm_succ, SStar]
    have hTS_can : IsWittCanonical 0 rM (TStar, SStar) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j
        have hij := congr_fun (congr_fun hZero i.succ) j.succ
        rw [hW_eq, stdInertiaMatrix_neg_step] at hij
        simpa [indefSymMap, diagExtend, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero, splitFirstRow_symm_succ] using hij
      · intro j hj; omega
      · intro j hj1 hj2
        have h := hNeg j.succ (by omega) (by simp; omega)
        refine ⟨fun i => h.1 i, fun i => ?_⟩
        simpa [SStar, Fin.val_succ] using h.2 i.succ
      · intro j hj
        have h := hTail j.succ (by simp; omega)
        exact ⟨fun i hi => by omega, fun i hi => h.2 i.succ (by simp; omega)⟩
    have hrank_eq : stackedRank W = 1 + stackedRank (TStar, SStar) := by
      rw [hW_eq]; exact stackedRank_neg_pivot_step TStar SStar
    obtain ⟨ρ₁, hρ₁, hIH⟩ := ih (by omega) (by omega) (TStar, SStar) hTS_can
    obtain ⟨ρ₀, hρ₀, hPiv⟩ := local_negative_pivot_scaling (stdInertiaMatrix_transpose n 0 rM)
      TStar SStar hρ₁ hIH
    have hlam : (((n + 1 : ℕ) : ℝ) / 2) + indefSymRlct p q' n 0 rM =
        indefSymRlct p (q' + 1) (n + 1) 0 (rM + 1) :=
      (indefSymRlct_neg_step (Nat.zero_le p) (by omega) (by omega)).symm
    have hmult : indefSymMultLoc p q' n 0 rM (stackedRank (TStar, SStar)) =
        indefSymMultLoc p (q' + 1) (n + 1) 0 (rM + 1) (stackedRank W) := by
      rw [hrank_eq, add_comm 1]
      exact (indefSymMultLoc_neg_step p q' n 0 rM (stackedRank (TStar, SStar))).symm
    refine ⟨ρ₀, hρ₀, fun ρ hρ hlt => ?_⟩
    have h := hPiv ρ hρ hlt
    rw [hlam, hmult, ← stdInertiaMatrix_neg_step] at h
    simpa [← hW_eq] using h

/-- Peeling `rPlus` positive pivots (followed by `rMinus` negative pivots) on canonical Witt zeros
of `stdInertiaMatrix N rPlus rMinus`. -/
lemma wittCanonical_pos_peel (rPlus : ℕ) :
    ∀ {p q N rMinus : ℕ}, rPlus ≤ p → rMinus ≤ q → rPlus + rMinus ≤ N →
      ∀ W : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
        IsWittCanonical rPlus rMinus W →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
          HasVolumeScaling (paramVolume p q N) (indefSymLoss (stdInertiaMatrix N rPlus rMinus))
            (paramFrobBall W ρ)
            (indefSymRlct p q N rPlus rMinus) (indefSymMultLoc p q N rPlus rMinus (stackedRank W)) := by
  induction rPlus with
  | zero =>
    intro p q N rMinus _ hrm hrN W hCan
    exact wittCanonical_neg_peel rMinus hrm (by omega) W hCan
  | succ rP ih =>
    intro p q N rMinus hrp hrm hrN W hCan
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rcases hCan with ⟨hZero, hPos, hNeg, hTail⟩
    let TStar : Matrix (Fin p') (Fin n) ℝ := Matrix.of fun i j => W.1 i.succ j.succ
    let SStar : Matrix (Fin q) (Fin n) ℝ := Matrix.of fun i j => W.2 i j.succ
    have hW_eq : W =
        ((splitFirstColEquiv (p' + 1) n).symm (e0 p', (splitFirstRowEquiv p' n).symm (0, TStar)),
         (splitFirstColEquiv q n).symm (0, SStar)) := by
      have hcol0 := hPos 0 (by simp)
      apply Prod.ext
      · ext i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [splitFirstColEquiv_symm_apply, Matrix.of_apply, Fin.cases_zero, e0_apply,
            hcol0.1 i, Fin.val_zero]
          by_cases hi : i = 0
          · subst hi; simp
          · have hi_ne : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
            simp [hi, hi_ne]
        · refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [splitFirstColEquiv_symm_apply, Matrix.of_apply, Fin.cases_succ,
              splitFirstRow_symm_zero, Pi.zero_apply]
            by_cases hj1 : j'.1 + 1 < rP + 1
            · have h1 := (hPos j'.succ (by simpa using hj1)).1 0
              have : (0 : ℕ) ≠ j'.1 + 1 := by omega
              simpa [this] using h1
            · by_cases hj2 : j'.1 + 1 < rP + 1 + rMinus
              · exact (hNeg j'.succ (by simp; omega) (by simp; omega)).1 0
              · exact (hTail j'.succ (by simp; omega)).1 0 (by simp)
          · simp [splitFirstColEquiv_symm_apply, splitFirstRow_symm_succ, TStar]
      · ext i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [splitFirstColEquiv_symm_apply, hcol0.2 i]
        · simp [splitFirstColEquiv_symm_apply, SStar]
    have hTS_can : IsWittCanonical rP rMinus (TStar, SStar) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j
        have hij := congr_fun (congr_fun hZero i.succ) j.succ
        rw [hW_eq, stdInertiaMatrix_pos_step] at hij
        simpa [indefSymMap, diagExtend, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          splitFirstColEquiv_symm_apply, splitFirstRow_symm_zero, splitFirstRow_symm_succ] using hij
      · intro j hj
        have h := hPos j.succ (by simp; omega)
        refine ⟨fun i => ?_, fun i => h.2 i⟩
        simpa [TStar, Fin.val_succ] using h.1 i.succ
      · intro j hj1 hj2
        have h := hNeg j.succ (by simp; omega) (by simp; omega)
        refine ⟨fun i => h.1 i.succ, fun i => ?_⟩
        have hsub : j.succ.1 - (rP + 1) = j.1 - rP := by simp
        simpa [SStar, hsub] using h.2 i
      · intro j hj
        have h := hTail j.succ (by simp; omega)
        exact ⟨fun i hi => h.1 i.succ (by simp; omega), fun i hi => h.2 i hi⟩
    have hrank_eq : stackedRank W = 1 + stackedRank (TStar, SStar) := by
      rw [hW_eq]; exact stackedRank_pos_pivot_step TStar SStar
    obtain ⟨ρ₁, hρ₁, hIH⟩ := ih (by omega) hrm (by omega) (TStar, SStar) hTS_can
    obtain ⟨ρ₀, hρ₀, hPiv⟩ := local_positive_pivot_scaling (stdInertiaMatrix_transpose n rP rMinus)
      TStar SStar hρ₁ hIH
    have hlam : (((n + 1 : ℕ) : ℝ) / 2) + indefSymRlct p' q n rP rMinus =
        indefSymRlct (p' + 1) q (n + 1) (rP + 1) rMinus :=
      (indefSymRlct_pos_step (by omega) hrm (by omega)).symm
    have hmult : indefSymMultLoc p' q n rP rMinus (stackedRank (TStar, SStar)) =
        indefSymMultLoc (p' + 1) q (n + 1) (rP + 1) rMinus (stackedRank W) := by
      rw [hrank_eq, add_comm 1]
      exact (indefSymMultLoc_pos_step p' q n rP rMinus (stackedRank (TStar, SStar))).symm
    refine ⟨ρ₀, hρ₀, fun ρ hρ hlt => ?_⟩
    have h := hPiv ρ hρ hlt
    rw [hlam, hmult, ← stdInertiaMatrix_pos_step] at h
    simpa [← hW_eq] using h

/-- Pointwise small-ball scaling at EVERY real zero `W₀` of ANY real symmetric target `M₀` of
inertia signature `(r₊, r₋)` (`r₊ ≤ p`, `r₋ ≤ q`). -/
theorem nonzeroTarget_small_ball_rlct {p q N rPlus rMinus : ℕ}
    (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    {W₀ : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hZero : indefSymMap W₀.1 W₀.2 = M₀) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall W₀ ρ)
        (indefSymRlct p q N rPlus rMinus)
        (indefSymMultLoc p q N rPlus rMinus (stackedRank W₀)) := by
  rcases hSig with ⟨hrN, G, hG, hCong⟩
  let W₁ := (W₀.1 * G, W₀.2 * G)
  have hW₁_zero : indefSymMap W₁.1 W₁.2 = stdInertiaMatrix N rPlus rMinus := by
    have : indefSymMap W₁.1 W₁.2 = Gᵀ * indefSymMap W₀.1 W₀.2 * G := by
      simp [W₁, indefSymMap, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [this, hZero, hCong]
  obtain ⟨L, hL_orth, hL_det, hL_pos, hL_neg, hL_tail⟩ :=
    witt_completion_std hrp hrm hrN hW₁_zero
  let W₂ := stackMulLeft L W₁
  have hL_unit : IsUnit L.det := by
    rw [isUnit_iff_ne_zero]
    intro h0; rw [h0, abs_zero] at hL_det; norm_num at hL_det
  have hW₂_rank : stackedRank W₂ = stackedRank W₀ := by
    have hst1 : stackedMatrix W₁ = stackedMatrix W₀ * G := by
      ext x j
      rw [Matrix.mul_apply]
      cases x with
      | inl i => change (W₀.1 * G) i j = _; rw [Matrix.mul_apply]; rfl
      | inr i => change (W₀.2 * G) i j = _; rw [Matrix.mul_apply]; rfl
    unfold stackedRank
    rw [stackedMatrix_stackMulLeft, hst1, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL_unit,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG]
  have hW₂_can : IsWittCanonical rPlus rMinus W₂ := by
    have hW₂_zero : indefSymMap W₂.1 W₂.2 = stdInertiaMatrix N rPlus rMinus := by
      rw [← stackedMatrix_transpose_mul_J_mul W₂, stackedMatrix_stackMulLeft, Matrix.transpose_mul]
      calc (stackedMatrix W₁)ᵀ * Lᵀ * stdJ p q * (L * stackedMatrix W₁)
          = (stackedMatrix W₁)ᵀ * (Lᵀ * stdJ p q * L) * stackedMatrix W₁ := by
            simp only [Matrix.mul_assoc]
        _ = (stackedMatrix W₁)ᵀ * stdJ p q * stackedMatrix W₁ := by rw [hL_orth]
        _ = indefSymMap W₁.1 W₁.2 := stackedMatrix_transpose_mul_J_mul W₁
        _ = stdInertiaMatrix N rPlus rMinus := hW₁_zero
    refine ⟨hW₂_zero, ?_, ?_, ?_⟩
    · intro j hj
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h := hL_pos j hj (Sum.inl i)
        have hst := congr_fun (congr_fun (stackedMatrix_stackMulLeft L W₁) (Sum.inl i)) j
        rw [← hst] at h
        simp only [Sum.inl.injEq, Fin.ext_iff] at h
        exact h
      · have h := hL_pos j hj (Sum.inr i)
        have hst := congr_fun (congr_fun (stackedMatrix_stackMulLeft L W₁) (Sum.inr i)) j
        rw [← hst] at h
        exact h
    · intro j hj1 hj2
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h := hL_neg j hj1 hj2 (Sum.inl i)
        have hst := congr_fun (congr_fun (stackedMatrix_stackMulLeft L W₁) (Sum.inl i)) j
        rw [← hst] at h
        exact h
      · have h := hL_neg j hj1 hj2 (Sum.inr i)
        have hst := congr_fun (congr_fun (stackedMatrix_stackMulLeft L W₁) (Sum.inr i)) j
        rw [← hst] at h
        simp only [Sum.inr.injEq, Fin.ext_iff] at h
        exact h
    · intro j hj
      have h := hL_tail j hj
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := h.1 i hi
        have hst := congr_fun (congr_fun (stackedMatrix_stackMulLeft L W₁) (Sum.inl i)) j
        rw [← hst] at h1
        exact h1
      · have h2 := h.2 i hi
        have hst := congr_fun (congr_fun (stackedMatrix_stackMulLeft L W₁) (Sum.inr i)) j
        rw [← hst] at h2
        exact h2
  obtain ⟨ρ₂, hρ₂, hScale₂⟩ := wittCanonical_pos_peel rPlus hrp hrm hrN W₂ hW₂_can
  rw [hW₂_rank] at hScale₂
  obtain ⟨ρ₁, hρ₁, hScale₁⟩ := small_ball_scaling_of_O_pq L hL_orth hρ₂ hScale₂
  exact small_ball_scaling_of_mul_right G hG hCong hρ₁ hScale₁

/-! ### 5. Compact upper-bound gluing and Compared Theorems 4–7 -/

/-- Compact upper-bound gluing: if `W₀` is compact and every zero `w ∈ W₀` of `indefSymLoss M₀`
admits a Frobenius ball with upper scaling `(lam, m)`, then `W₀` has upper scaling `(lam, m)`. -/
lemma compact_upper_of_local {p q N : ℕ} {M₀ : Matrix (Fin N) (Fin N) ℝ}
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hLoc : ∀ w ∈ W₀, indefSymMap w.1 w.2 = M₀ →
      ∃ r : ℝ, 0 < r ∧
        HasVolumeUpper (paramVolume p q N) (indefSymLoss M₀) (paramFrobBall w r) lam m) :
    HasVolumeUpper (paramVolume p q N) (indefSymLoss M₀) W₀ lam m := by
  classical
  have hcover : ∀ w ∈ W₀, ∃ U : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ),
      IsOpen U ∧ w ∈ U ∧ HasVolumeUpper (paramVolume p q N) (indefSymLoss M₀) U lam m := by
    intro w hw
    by_cases hz : indefSymMap w.1 w.2 = M₀
    · obtain ⟨r, hr, hup⟩ := hLoc w hw hz
      refine ⟨{x | paramDist x w < r}, isOpen_paramFrobOpenBall w r, ?_, ?_⟩
      · simpa [paramDist_self] using hr
      · exact hup.mono_set (fun x hx => le_of_lt (show paramDist x w < r from hx))
    · have hpos : 0 < indefSymLoss M₀ w := by
        unfold indefSymLoss
        have hne : indefSymMap w.1 w.2 - M₀ ≠ 0 := sub_ne_zero.mpr hz
        exact lt_of_le_of_ne (frobeniusSq_nonneg _) (Ne.symm (mt frobeniusSq_eq_zero.mp hne))
      let U : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :=
        {x | indefSymLoss M₀ w / 2 < indefSymLoss M₀ x}
      have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_indefSymLoss M₀)
      have hwU : w ∈ U := by change indefSymLoss M₀ w / 2 < indefSymLoss M₀ w; linarith
      refine ⟨U, hU_open, hwU, HasVolumeUpper.of_pos_on_set hm (half_pos hpos) (fun x hx => le_of_lt hx)⟩
  choose U hU_open hwU hU_up using fun w : W₀ => hcover w.1 w.2
  have hsub : W₀ ⊆ ⋃ w : W₀, U w := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hwU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hComp.elim_finite_subcover U hU_open hsub
  have hbi : HasVolumeUpper (paramVolume p q N) (indefSymLoss M₀) (⋃ w ∈ t, U w) lam m :=
    HasVolumeUpper.biUnion_finset hm fun w _ => hU_up w
  exact hbi.mono_set ht

/-- Theorem 1B Part 1 (Global Compact Domain RLCT and Multiplicity): for any compact `W₀`
containing an interior zero `W_*` with `m_box = 1` or `rank(W_*) < r + q'`, `K_{p,q,M₀}` on
`W₀` scales with `(indefSymRlct p q N r₊ r₋, indefSymMultBox p q N r₊ r₋)`. -/
theorem nonzeroTarget_global_compact_rlct {p q N rPlus rMinus : ℕ}
    (_hpq : 1 ≤ p + q) (_hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hInt : WStar ∈ interior W₀) (hZero : indefSymMap WStar.1 WStar.2 = M₀)
    (hRank : indefSymMultBox p q N rPlus rMinus = 1 ∨
      stackedRank WStar < rPlus + rMinus + (q - rMinus)) :
    HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) W₀
      (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus) := by
  have hm_box : 1 ≤ indefSymMultBox p q N rPlus rMinus := one_le_indefSymMultBox _ _ _ _ _
  -- Upper bound via compact open-ball subcover
  have hUp : HasVolumeUpper (paramVolume p q N) (indefSymLoss M₀) W₀
      (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus) := by
    refine compact_upper_of_local hComp hm_box fun w _ hw0 => ?_
    obtain ⟨ρ₀, hρ₀, hSc⟩ := nonzeroTarget_small_ball_rlct hrp hrm hSig hw0
    refine ⟨ρ₀ / 2, half_pos hρ₀, ?_⟩
    have h1 := (hasVolumeScaling_iff.mp (hSc (ρ₀ / 2) (half_pos hρ₀) (half_lt_self hρ₀))).2
    exact h1.mono_mult (indefSymMultLoc_le_box p q N rPlus rMinus (stackedRank w))
  -- Lower bound from small ball around interior witness `WStar`
  obtain ⟨ρ_in, hρ_in, hball_sub⟩ := exists_paramFrobBall_subset_of_mem_interior hInt
  obtain ⟨ρ₀, hρ₀, hSc⟩ := nonzeroTarget_small_ball_rlct hrp hrm hSig hZero
  let ρ := min ρ_in (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min hρ_in (half_pos hρ₀)
  have hρ_lt : ρ < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀)
  have hball_in : paramFrobBall WStar ρ ⊆ W₀ :=
    fun w hw => hball_sub (le_trans (show paramDist w WStar ≤ ρ from hw) (min_le_left _ _))
  have hSc_star := hSc ρ hρ_pos hρ_lt
  rw [indefSymMultLoc_eq_box_of_lt_or_one hRank] at hSc_star
  have hLow := (hasVolumeScaling_iff.mp hSc_star).1.mono_set hball_in
  exact hasVolumeScaling_iff.mpr ⟨hLow, hUp⟩

/-- Theorem 1B Part 1 (Cube Specialization): on the centered cube `[-R, R]^{(p+q) × N}`, if
`R > 0` strictly exceeds `√|μ_i(M₀)|` for every eigenvalue `μ_i` of `M₀`, then `K_{p,q,M₀}`
scales with `(indefSymRlct p q N r₊ r₋, indefSymMultBox p q N r₊ r₋)`. -/
theorem nonzeroTarget_cube_rlct {p q N rPlus rMinus : ℕ}
    (hpq : 1 ≤ p + q) (hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    (hM : M₀.IsHermitian) {R : ℝ} (hR : 0 < R)
    (hEig : ∀ i : Fin N, Real.sqrt |hM.eigenvalues i| < R) :
    HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) (paramBox p q N R)
      (indefSymRlct p q N rPlus rMinus) (indefSymMultBox p q N rPlus rMinus) := by
  obtain ⟨WStar, hInt, hZero, hRank⟩ := exists_minRank_zero_in_box hrp hrm hSig hM hR hEig
  have hCond : indefSymMultBox p q N rPlus rMinus = 1 ∨
      stackedRank WStar < rPlus + rMinus + (q - rMinus) := by
    unfold indefSymMultBox
    dsimp only
    split_ifs with h
    · right; omega
    · left; rfl
  exact nonzeroTarget_global_compact_rlct hpq hN hrp hrm hSig (isCompact_paramBox p q N R)
    hInt hZero hCond

/-- Theorem 1B Part 2 (Pure Maximal-Rank Compact Domain): if `m_box = 2`, `W₀` is compact with
an interior zero, and every zero in `W₀` (including the boundary) has maximal stacked rank
`r + q'`, then `K_{p,q,M₀}` on `W₀` scales with `(indefSymRlct p q N r₊ r₋, 1)`. -/
theorem nonzeroTarget_maximalRank_compact_rlct {p q N rPlus rMinus : ℕ}
    (_hpq : 1 ≤ p + q) (_hN : 1 ≤ N) (hrp : rPlus ≤ p) (hrm : rMinus ≤ q)
    {M₀ : Matrix (Fin N) (Fin N) ℝ} (hSig : HasRealInertiaSignature M₀ rPlus rMinus)
    (_hBox : indefSymMultBox p q N rPlus rMinus = 2)
    {W₀ : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ)} (hComp : IsCompact W₀)
    {WStar : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ}
    (hInt : WStar ∈ interior W₀) (hZero : indefSymMap WStar.1 WStar.2 = M₀)
    (hMax : ∀ W ∈ W₀, indefSymMap W.1 W.2 = M₀ →
      stackedRank W = rPlus + rMinus + (q - rMinus)) :
    HasVolumeScaling (paramVolume p q N) (indefSymLoss M₀) W₀
      (indefSymRlct p q N rPlus rMinus) 1 := by
  have hloc_one : ∀ W ∈ W₀, indefSymMap W.1 W.2 = M₀ →
      indefSymMultLoc p q N rPlus rMinus (stackedRank W) = 1 := by
    intro W hW hZ
    have hr := hMax W hW hZ
    unfold indefSymMultLoc
    simp [hr]
  have hUp : HasVolumeUpper (paramVolume p q N) (indefSymLoss M₀) W₀
      (indefSymRlct p q N rPlus rMinus) 1 := by
    refine compact_upper_of_local hComp (le_refl 1) fun w hw hw0 => ?_
    obtain ⟨ρ₀, hρ₀, hSc⟩ := nonzeroTarget_small_ball_rlct hrp hrm hSig hw0
    rw [hloc_one w hw hw0] at hSc
    exact ⟨ρ₀ / 2, half_pos hρ₀,
      (hasVolumeScaling_iff.mp (hSc (ρ₀ / 2) (half_pos hρ₀) (half_lt_self hρ₀))).2⟩
  obtain ⟨ρ_in, hρ_in, hball_sub⟩ := exists_paramFrobBall_subset_of_mem_interior hInt
  obtain ⟨ρ₀, hρ₀, hSc⟩ := nonzeroTarget_small_ball_rlct hrp hrm hSig hZero
  rw [hloc_one WStar (interior_subset hInt) hZero] at hSc
  let ρ := min ρ_in (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min hρ_in (half_pos hρ₀)
  have hρ_lt : ρ < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀)
  have hball_in : paramFrobBall WStar ρ ⊆ W₀ :=
    fun w hw => hball_sub (le_trans (show paramDist w WStar ≤ ρ from hw) (min_le_left _ _))
  have hLow := (hasVolumeScaling_iff.mp (hSc ρ hρ_pos hρ_lt)).1.mono_set hball_in
  exact hasVolumeScaling_iff.mpr ⟨hLow, hUp⟩

/-- Theorem 1A (Exact Pointwise Local RLCT, Rank-Stratum Multiplicity, and Radius Dichotomy). -/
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
  constructor
  · intro hCond ρ hρ
    rw [indefSymMultLoc_eq_box_of_lt_or_one hCond]
    exact nonzeroTarget_global_compact_rlct hpq hN hrp hrm hSig (isCompact_paramFrobBall W₀ ρ)
      (mem_interior_paramFrobBall W₀ (by simpa [paramDist_self] using hρ)) hZero hCond
  · rintro ⟨hBox, hMaxRank⟩
    have hbox_cond : p - rPlus = q - rMinus ∧ 1 ≤ q - rMinus ∧ q - rMinus ≤ N - (rPlus + rMinus) := by
      unfold indefSymMultBox at hBox
      dsimp only at hBox
      split_ifs at hBox with hc
      · exact hc
      · omega
    let DSet : Set ℝ := {d : ℝ | ∃ w : Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ,
      indefSymMap w.1 w.2 = M₀ ∧ stackedRank w < stackedRank W₀ ∧ d = paramDist w W₀}
    have hD_bdd : BddBelow DSet := ⟨0, by rintro d ⟨w, _, _, rfl⟩; exact paramDist_nonneg w W₀⟩
    have hClass := nonzeroTarget_zero_rank_classification hpq hN hrp hrm hSig
    have hD_nonempty : DSet.Nonempty := by
      obtain ⟨Wmin, hWmin_zero, hWmin_rank⟩ := hClass.2 0 (Nat.zero_le _)
      refine ⟨paramDist Wmin W₀, Wmin, hWmin_zero, ?_, rfl⟩
      omega
    -- Show `S_low = {w | indefSymMap w = M₀ ∧ stackedRank w < stackedRank W₀}` is closed
    let SLow : Set (Matrix (Fin p) (Fin N) ℝ × Matrix (Fin q) (Fin N) ℝ) :=
      {w | indefSymMap w.1 w.2 = M₀ ∧ stackedRank w < stackedRank W₀}
    have hSLow_closed : IsClosed SLow := by
      have heq : SLow = {w | indefSymLoss M₀ w = 0} ∩
          {w | (stackedMatrix w).rank ≤ rPlus + rMinus + (q - rMinus) - 1} := by
        have hMaxRank' : (stackedMatrix W₀).rank = rPlus + rMinus + (q - rMinus) := hMaxRank
        have hq1 : 1 ≤ q - rMinus := hbox_cond.2.1
        ext w
        simp only [SLow, Set.mem_ofPred_eq, Set.mem_inter_iff, indefSymLoss, frobeniusSq_eq_zero,
          sub_eq_zero, stackedRank]
        rw [hMaxRank']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      rw [heq]
      refine IsClosed.inter (isClosed_eq (continuous_indefSymLoss M₀) continuous_const) ?_
      have hcont_st : Continuous (stackedMatrix (p := p) (q := q) (N := N)) := by
        refine continuous_pi fun x => continuous_pi fun j => ?_
        cases x with
        | inl i => exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
        | inr i => exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
      exact (isClosed_rank_le (rPlus + rMinus + (q - rMinus) - 1)).preimage hcont_st
    have hW0_not : W₀ ∉ SLow := by
      simp [SLow]
    have hW0_int : W₀ ∈ interior SLowᶜ := by
      rw [hSLow_closed.isOpen_compl.interior_eq]
      exact hW0_not
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_paramFrobBall_subset_of_mem_interior hW0_int
    have hdist_pos : 0 < lowerRankDist M₀ W₀ := by
      have hle : δ ≤ lowerRankDist M₀ W₀ := by
        refine le_csInf hD_nonempty ?_
        rintro d ⟨w, hw0, hwr, rfl⟩
        by_contra hlt
        push Not at hlt
        have hw_ball : w ∈ paramFrobBall W₀ δ := le_of_lt hlt
        exact hδ_sub hw_ball ⟨hw0, hwr⟩
      exact lt_of_lt_of_le hδ_pos hle
    refine ⟨hdist_pos, ?_, ?_⟩
    · -- Sub-threshold balls `0 < ρ < lowerRankDist M₀ W₀`: pure maximal-rank (m = 1)
      intro ρ hρ hρ_lt
      refine nonzeroTarget_maximalRank_compact_rlct hpq hN hrp hrm hSig hBox
        (isCompact_paramFrobBall W₀ ρ)
        (mem_interior_paramFrobBall W₀ (by simpa [paramDist_self] using hρ)) hZero ?_
      intro w hw_ball hw0
      have hbound := (hClass.1 w hw0).2
      have hmin : min (min (p - rPlus) (q - rMinus)) (N - (rPlus + rMinus)) = q - rMinus := by
        omega
      rw [hmin] at hbound
      by_contra hne
      have hlt_rank : stackedRank w < stackedRank W₀ := by omega
      have hmem : paramDist w W₀ ∈ DSet := ⟨w, hw0, hlt_rank, rfl⟩
      have hle : lowerRankDist M₀ W₀ ≤ paramDist w W₀ := csInf_le hD_bdd hmem
      have hball : paramDist w W₀ ≤ ρ := hw_ball
      linarith
    · -- Super-threshold balls `lowerRankDist M₀ W₀ < ρ`: contains an interior lower-rank zero (m = 2)
      intro ρ hρ_gt
      have hρ_pos : 0 < ρ := hdist_pos.trans hρ_gt
      obtain ⟨d, ⟨w₁, hw₁_zero, hw₁_rank, rfl⟩, hd_lt⟩ :=
        (csInf_lt_iff hD_bdd hD_nonempty).mp hρ_gt
      have hw₁_int : w₁ ∈ interior (paramFrobBall W₀ ρ) := mem_interior_paramFrobBall W₀ hd_lt
      have hw₁_cond : indefSymMultBox p q N rPlus rMinus = 1 ∨
          stackedRank w₁ < rPlus + rMinus + (q - rMinus) := by
        right; omega
      have hSc := nonzeroTarget_global_compact_rlct hpq hN hrp hrm hSig
        (isCompact_paramFrobBall W₀ ρ) hw₁_int hw₁_zero hw₁_cond
      rwa [hBox] at hSc

end IndefiniteSymmetricRlct
