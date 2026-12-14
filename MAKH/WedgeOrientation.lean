module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import TauCeti.Topology.VectorBundle.Trivialization

@[expose] public section
noncomputable section
open Bundle Module Filter Topology TauCeti
open scoped Manifold ContDiff
namespace MAKH.AH

private theorem ray_positive {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (a : V [⋀^Fin k]→ₗ[ℝ] ℝ) (ha : a ≠ 0) (b : Basis (Fin k) ℝ V) :
    rayOfNeZero ℝ a ha = b.orientation ↔ 0 < a b := by
  have h := (a.map_basis_ne_zero_iff b).mpr ha
  calc
    _ ↔ SameRay ℝ a b.det := ray_eq_iff _ _
    _ ↔ SameRay ℝ (a b • b.det) b.det := by rw [← a.eq_smul_basis_det b]
    _ ↔ 0 < a b := sameRay_smul_left_iff_of_ne b.det_ne_zero h

private theorem sign_unique {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Basis (Fin k) ℝ V) (u v : _root_.Orientation ℝ V (Fin k))
    (h : u = b.orientation ↔ v = b.orientation) : u = v := by
  by_cases hu : u = b.orientation
  · exact hu.trans (h.mp hu).symm
  · exact ((b.orientation_ne_iff_eq_neg u).mp hu).trans
      ((b.orientation_ne_iff_eq_neg v).mp (mt h.mpr hu)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M] {k : ℕ}
local notation "I₀" => 𝓘(ℝ,E)

/-- A continuous nowhere-zero top form determines an orientation.
Each fibre orientation is the positive ray of the corresponding
alternating map. Local constancy follows by testing on one moving basis. -/
theorem exists_orientation {β : RoughForm I₀ M ℝ k}
    (h : IsSmoothForm I₀ 0 β) (hd : Module.finrank ℝ E = k) (hb : ∀ x, β x ≠ 0) :
    ∃ o : TauCeti.Manifold.Orientation I₀ M (Fin k), ∀ x : M,
      ∀ c : Module.Basis (Fin k) ℝ (TangentSpace I₀ x),
        c.orientation = o.orientationAt x → 0 < β x c := by
  have hn (x : M) : (β x).toAlternatingMap ≠ 0 := by
    intro he
    apply hb x
    ext w
    exact DFunLike.congr_fun he w
  let o := fun x => rayOfNeZero ℝ (β x).toAlternatingMap (hn x)
  let b := finBasisOfFinrankEq ℝ E hd
  have hc (x : M) : ∀ᶠ y in 𝓝 x,
      ∀ hy : y ∈ (trivializationAt E (TangentSpace I₀) x).baseSet,
        (trivializationAt E (TangentSpace I₀) x).mapOrientation (Fin k) hy (o y) =
          (trivializationAt E (TangentSpace I₀) x).mapOrientation (Fin k)
            (FiberBundle.mem_baseSet_trivializationAt' x) (o x) := by
    let T := trivializationAt E (TangentSpace I₀) x
    have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x
    let v := fun (y : M) (j : Fin k) => T.symmL ℝ y (b j)
    let f := fun y => β y (v y)
    have hv (j : Fin k) : Tendsto (fun y => (⟨y, v y j⟩ : TangentBundle I₀ M))
        (𝓝 x) (𝓝 ⟨x,v x j⟩) := by
      refine (T.tendsto_mk_nhds_mk_iff ℝ (x:=id) (ξ:=fun y => v y j) hx).mpr ⟨tendsto_id,?_⟩
      unfold v
      rw [T.continuousLinearMapAt_symmL hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [T.open_baseSet.mem_nhds hx] with y hy
      exact (T.continuousLinearMapAt_symmL hy _).symm
    have hf : Tendsto f (𝓝 x) (𝓝 (f x)) :=
      h.tendsto_apply (x:=id) (v:=v) (v₀:=v x) tendsto_id hv
    have he (y : M) (hy : y ∈ T.baseSet) :
        (T.mapOrientation (Fin k) hy (o y) = b.orientation ↔ 0 < f y) ∧ f y ≠ 0 := by
      let L := (T.linearEquivAt ℝ y hy).symm
      let a := (β y).toAlternatingMap.compLinearMap L.toLinearMap
      have h₁ : a ≠ 0 := mt ((β y).toAlternatingMap.compLinearEquiv_eq_zero_iff L).mp (hn y)
      have h₂ : a b = f y := by
        change β y (fun j => L (b j)) = β y (v y)
        congr 1
        funext j
        exact (T.symmL_apply hy _).symm
      rw [← h₂,Trivialization.mapOrientation_apply]
      exact ⟨ray_positive a h₁ b,(a.map_basis_ne_zero_iff b).mpr h₁⟩
    have hsg : ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < f x := by
      rcases (he x hx).2.lt_or_gt with hn'|hp'
      · filter_upwards [hf.eventually (gt_mem_nhds hn')] with y hy
        exact iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hn'.le)
      · filter_upwards [hf.eventually (lt_mem_nhds hp')] with y hy
        exact iff_of_true hy hp'
    filter_upwards [hsg] with y hy hy'
    exact sign_unique b _ _ ((he y hy').1.trans (hy.trans (he x hx).1.symm))
  let O : VectorBundleOrientation E (TangentSpace I₀ : M → Type _) (Fin k) := ⟨o,hc⟩
  have hk : Fintype.card (Fin k) = Module.finrank ℝ E := by rw [Fintype.card_fin,hd]
  refine ⟨TauCeti.Manifold.Orientation.ofVectorBundleOrientation b.orientation hk O,?_⟩
  intro x c hc'
  rw [TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation] at hc'
  exact (ray_positive _ (hn x) c).mp hc'.symm

end MAKH.AH
