module

public import MAKH.TwoPointMatch
public import MAKH.TwoPointTransfer

@[expose] public section

/-!
# From parallel transport of J to a pair of normalized chart frames
-/

noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian MAKH.GeoPath Bundle Module
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin n)

theorem Frame.vec_sub (f : Frame n E) (X Y : V) : f.vec (X-Y) = f.vec X - f.vec Y := by
  unfold Frame.vec
  rw [← map_sub]
  apply congrArg
  apply coordinates_injective f.basis
  have he (u v : E) : coordinates f.basis (u-v) = coordinates f.basis u - coordinates f.basis v := by
    funext i
    apply Complex.ext <;> simp [coordinates]
  rw [he,f.encode_vec,f.encode_vec,f.encode_vec]
  rfl

variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem center_tangent (p : M) (X : E) :
    (chartTangent p (chartAt E p p) X : E) = X := by
  change (chartTangent p (extChartAt 𝓘(ℝ,E) p p) X : E) = X
  unfold chartTangent
  erw [← mfderivWithin_of_mem_nhds (s := Set.range 𝓘(ℝ,E)) (by simp),
    mfderivWithin_range_extChartAt_symm]
  rfl

private theorem center_j (j : EndField E M) (p : M) (X : E) :
    inFrame j p (chartAt E p p) X = (j p X : E) := by
  let f : M → E → E := fun q v ↦ j q v
  have h := frame_intertwines j p (mem_extChartAt_target p) X
  change (chartTangent p (chartAt E p p) (inFrame j p (chartAt E p p) X) : E) =
    f ((extChartAt 𝓘(ℝ,E) p).symm (extChartAt 𝓘(ℝ,E) p p)) (chartTangent p (chartAt E p p) X) at h
  rw [center_tangent,center_tangent,(extChartAt 𝓘(ℝ,E) p).left_inv (mem_extChartAt_source p)] at h
  exact h

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg : TwoField E M}

private theorem center_w (ωg : TwoField E M) (p : M) (X Y : E) :
    atCenter ωg p X Y = ωg p X Y := by
  let w : M → E → E → ℝ := fun q u v ↦ ωg q u v
  change w ((extChartAt 𝓘(ℝ,E) p).symm (extChartAt 𝓘(ℝ,E) p p)) (chartTangent p (chartAt E p p) X)
    (chartTangent p (chartAt E p p) Y) = _
  rw [center_tangent,center_tangent,(extChartAt 𝓘(ℝ,E) p).left_inv (mem_extChartAt_source p)]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem norm_j (hj : IsComplexField j) (hw : IsPositiveForm j ωg)
    (hm : ∀ p (X Y : TangentSpace 𝓘(ℝ,E) p), ωg p X (j p Y) = inner ℝ X Y)
    (p : M) (X : TangentSpace 𝓘(ℝ,E) p) : ‖j p X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hj.2,map_neg,hw.2.1,neg_neg]

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

/-- An isometric chart frame with a prescribed real basis. -/
def chartFrame (p : M) (S : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) p)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) : Frame n E :=
  ⟨S.toContinuousLinearEquiv,b,chartGamma E p⟩

private theorem chartFrame_adapted
    (hm : ∀ p (X Y : TangentSpace 𝓘(ℝ,E) p), ωg p X (j p Y) = inner ℝ X Y)
    (p : M) (S : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) p)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, S (b (.inr i)) = j p (S (b (.inl i)))) :
    (chartFrame p S b).adapted j ωg p := by
  refine ⟨fun X Y ↦ ?_,fun i ↦ ?_,chartGamma_symm p⟩
  · rw [center_w,center_j]
    exact (hm _ _ _).trans (S.inner_map_map X Y)
  · let T := (chartFrame p S b).scale
    apply T.injective
    rw [frameJ_apply,center_j]
    exact hb i

private theorem chartFrame_control (hj : IsComplexField j) (hw : IsPositiveForm j ωg)
    (hm : ∀ p (X Y : TangentSpace 𝓘(ℝ,E) p), ωg p X (j p Y) = inner ℝ X Y)
    (p : M) (S : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) p)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (ha : (chartFrame p S b).adapted j ωg p) (i : Fin n) (X : V) :
    ‖atPoint p (chartFrame p S b) X‖ = ‖X‖ ∧
      inner ℝ (S (b (.inl i))) (atPoint p (chartFrame p S b) X) = (X i).re := by
  let f := chartFrame p S b
  constructor
  · have h := Frame.vec_norm (j := inFrame j p (chartAt E p p)) (frame_square hj p (mem_extChartAt_target p)) (center_skew hw p) (center_type hw p) ha X
    rw [center_w,center_j] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← hm]
    exact h
  · change inner ℝ (S (b (.inl i))) (S (f.encode.symm X.ofLp)) = _
    rw [S.inner_map_map,← dual_inner]
    exact congrArg Complex.re (congrFun (f.encode_vec X) i)

omit [IsManifold 𝓘(ℝ,E) ∞ M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
private theorem tangent_iso (x : M) :
    Nonempty (E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hd : finrank ℝ (TangentSpace 𝓘(ℝ,E) x) = finrank ℝ E := rfl
  exact ⟨(stdOrthonormalBasis ℝ E).repr.trans
    (((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) x)).reindex (finCongr hd)).repr.symm)⟩

private theorem atPoint_trans (x y : M) (S : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (T : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) y)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (Y : V) :
    atPoint y (chartFrame y (S.trans T) b) Y = T (atPoint x (chartFrame x S b) Y) := rfl

set_option maxHeartbeats 160000 in
/-- Given a transport estimate for J, construct two actual chart frames
adapted to the form. They agree on the prescribed real direction after
transport. Their mismatch on all complex unit vectors is O(distance). -/
theorem aligned_pair (hd : finrank ℝ E = 2*n) (hj : IsComplexField j) (hw : IsPositiveForm j ωg)
    (hm : ∀ p (X Y : TangentSpace 𝓘(ℝ,E) p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) (x y : M)
    (U : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) y)
    (e : TangentSpace 𝓘(ℝ,E) x) (he : ‖e‖ = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hclose : ∀ X, ‖X‖ ≤ 1 → ‖U.symm (j y (U X)) - j x X‖ ≤ C*dist x y) :
    ∃ ex ey : Frame n E,
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧ ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      (∀ X : V, ‖atPoint x ex X‖ = ‖X‖ ∧ inner ℝ e (atPoint x ex X) = (X i).re) ∧
      (∀ Y : V, ‖atPoint y ey Y‖ = ‖Y‖ ∧ inner ℝ e (U.symm (atPoint y ey Y)) = (Y i).re) ∧
      (∀ X Y : V, ‖atPoint x ex Y - atPoint x ex X‖ = ‖Y-X‖) ∧
      (∀ Y : V, ‖Y‖ ≤ 1 → ‖U.symm (atPoint y ey Y) - atPoint x ex Y‖ ≤
        13^(n+1)*C*dist x y) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hd' : finrank ℝ (TangentSpace 𝓘(ℝ,E) x) = 2*n := hd
  obtain ⟨a,ha,hJ⟩ := adapted_at (E := TangentSpace 𝓘(ℝ,E) x) hd' (j x) (hj.2 x) (norm_j hj hw hm x) i e he
  obtain ⟨T,hT,hK,hbnd⟩ := match_basis (K := j y) (U := U) (hj.2 y) (norm_j hj hw hm y) hJ i
    (mul_nonneg hC dist_nonneg) hclose
  obtain ⟨S⟩ := tangent_iso (E := E) x
  let b := a.map S.symm
  have hS (k : Fin n ⊕ Fin n) : S (b k) = a k := S.apply_symm_apply _
  let ex := chartFrame x S b
  let ey := chartFrame y (S.trans T) b
  have hx : ex.adapted j ωg x := chartFrame_adapted hm x S b (by
    intro k
    rw [hS,hS,hJ])
  have hy : ey.adapted j ωg y := chartFrame_adapted hm y (S.trans T) b (by
    intro k
    simp only [LinearIsometryEquiv.trans_apply,hS,hK])
  have hx' (X : V) : ‖atPoint x ex X‖ = ‖X‖ ∧ inner ℝ e (atPoint x ex X) = (X i).re := by
    have h := chartFrame_control hj hw hm x S b hx i X
    rw [hS,ha] at h
    exact h
  refine ⟨ex,ey,hx,hy,rfl,rfl,hx',?_,?_,?_⟩
  · intro Y
    have h := chartFrame_control hj hw hm y (S.trans T) b hy i Y
    rw [LinearIsometryEquiv.trans_apply,hS,hT,ha] at h
    exact ⟨h.1,by rw [← U.inner_map_map,U.apply_symm_apply]; exact h.2⟩
  · intro X Y
    have hsub : atPoint x ex Y - atPoint x ex X = atPoint x ex (Y-X) :=
      (Frame.vec_sub ex Y X).symm
    rw [hsub]
    exact (hx' _).1
  · intro Y hY
    rw [← U.norm_map,map_sub,U.apply_symm_apply,mul_assoc]
    rw [show atPoint y ey Y = T (atPoint x ex Y) from atPoint_trans x y S T b Y]
    exact hbnd (atPoint x ex Y) ((hx' Y).1.le.trans hY)

end MAKH.TwoPoint
