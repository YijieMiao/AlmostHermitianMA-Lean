module

public import MAKH.Almost

@[expose] public section

/-! Equation (1.1) and its normalization on a compact almost Hermitian
manifold. The two backgrounds on the tangent bundle may be different.
We first determine the positive background volume ratio without using
the unknown potential, then compare with it at the two extrema. -/

noncomputable section
open Bundle Filter Topology ContinuousLinearMap Matrix
open scoped Manifold ContDiff ComplexOrder
namespace MAKH.AH
open MAKH.Riemannian MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

theorem volume_ratio (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (hd : Module.finrank ℝ E = 2 * n)
    (A B : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hb : ∀ X Y, B X Y = -B Y X) (htb : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpb : ∀ X, X ≠ 0 → 0 < B X (j X)) :
    ∃! g : ℝ, realWedge A ha ^ n = Real.exp g • realWedge B hb ^ n := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj B hb htb hpb
  have ho := frameJ_orthogonal j hjj B hb T hT
  obtain ⟨e, he⟩ := exists_adapted _ (frameJ_sq j hjj T) ho hd
  have hu : frameMatrix j B T e = 1 := by
    rw [frameMatrix, pull_metric j B htb T hT, fundamental_matrix _ ho e he]
  let d := (frameMatrix j A T e).det
  have hpos : 0 < d := (frameMatrix_posDef j hjj A ha ht T e he hp).det_pos
  have hd' := Complex.pos_iff.mp hpos
  have hiff (g : ℝ) : realWedge A ha ^ n = Real.exp g • realWedge B hb ^ n ↔
      d = (Real.exp g : ℂ) := by
    rw [realWedge_equation j hjj A ha ht T e he hp B hb htb hpb,hu,det_one,mul_one]
  refine ⟨Real.log d.re,(hiff _).2 ?_,?_⟩
  · rw [Real.exp_log hd'.1]
    exact Complex.ext rfl hd'.2.symm
  · intro g hg
    have hr := congrArg Complex.re ((hiff g).1 hg)
    rw [Complex.ofReal_re] at hr
    rw [hr,Real.log_exp]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

def solution (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (φ F : M → ℝ) (b : ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ ∧ sSup (Set.range φ) = 0 ∧
   (∀ p X, X ≠ 0 → 0 < potentialForm φ (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X)) ∧
   ∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
     Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem background_ratio (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃! G : M → ℝ, ∀ p, realWedge (atCenter ωg p) (center_skew hw p) ^ n =
      Real.exp (G p) • realWedge (atCenter χ p) (center_skew hχ p) ^ n := by
  have hex (p : M) := volume_ratio _ (frame_square hJ p (mem_extChartAt_target p))
    hd _ _ (center_skew hw p) (center_type hw p) (center_positive hw p)
    (center_skew hχ p) (center_type hχ p) (center_positive hχ p)
  choose G he using fun p => (hex p).exists
  exact ⟨G,he,fun H hh => funext fun p => (hex p).unique (hh p) (he p)⟩

theorem solution_in_frames (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hs : solution n hw hχ φ F b) (p : M) :
    ∃ (V : (Fin n → ℂ) → E) (A : Matrix (Fin n) (Fin n) ℂ),
      Function.Bijective V ∧ A.PosDef ∧ A.det.re = Real.exp (F p + b) ∧ ∀ v,
        (star v ⬝ᵥ A *ᵥ v).re =
          potentialForm φ (inFrame J) (atCenter ωg) p (V v)
            (inFrame J p (chartAt E p p) (V v)) ∧
        (star v ⬝ᵥ v).re = atCenter χ p (V v) (inFrame J p (chartAt E p p) (V v)) := by
  have hj := frame_square hJ p (mem_extChartAt_target p)
  exact matrix_of_density _ hj _ (potentialForm_skew _ _ _ _ (center_skew hw p))
    (potentialForm_type _ _ _ _ hj (center_type hw p)) hd (hs.2.2.1 p) _
    (center_skew hχ p) (center_type hχ p) (center_positive hχ p) _ (hs.2.2.2 p)

/-- The same G works for all normalized solutions. -/
theorem normalization [CompactSpace M] [Nonempty M]
    (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ G : M → ℝ, (∀ p, realWedge (atCenter ωg p) (center_skew hw p) ^ n =
        Real.exp (G p) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
        ∃ x y, (∀ z, φ x ≤ φ z) ∧ (∀ z, φ z ≤ φ y) ∧
          G x - F x ≤ b ∧ b ≤ G y - F y := by
  obtain ⟨G,hg⟩ := (background_ratio hd hJ hw hχ).exists
  refine ⟨G,hg,?_⟩
  intro φ F b hs
  have hu (p : M) : ContDiffAt ℝ 2 (localPotential E φ p) (chartAt E p p) := by
    have h := hs.1 p
    rw [contMDiffAt_iff_source] at h
    have hr : Set.range 𝓘(ℝ, E) = Set.univ := by simp
    rw [hr,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at h
    exact h
  exact normalization_of_forms hd φ F G b (inFrame J) (atCenter ωg) (atCenter χ)
    hs.1.continuous hu (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p))
    (center_skew hw) (center_type hw) (center_positive hw)
    (center_skew hχ) hs.2.2.1 hg hs.2.2.2

end MAKH.AH
