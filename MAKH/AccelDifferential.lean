module
public import MAKH.AccelEndpoint
public import MAKH.AccelGradient
public import MAKH.AccelFamily
public import MAKH.OrbitCenterUniform
public import MAKH.PairedSlice
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open scoped RealInnerProductSpace

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

theorem endpoint_smooth (x : M) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) (v H : TangentSpace I₀ x) :
    ContMDiffAt 𝓘(ℝ) I₀ ∞ (endpoint x X P v H) 0 ∧
      endpoint x X P v H 0 = maximalGeodesic I₀ M x v 1 := by
  let γ := maximalGeodesic I₀ M x X
  let Y := fun t => (⟨γ t,P t (v+t • H)⟩ : TangentBundle I₀ M)
  have hc : ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞ Y 0 := by
    have ht : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t) 0 := contMDiffAt_id
    have hH := ht.smul_totalSpace (hp.2.self_of_nhds H).1
    have hs := ContMDiffAt.add_sectionAlong (b:=γ) (s:=fun t => P t v)
      (t:=fun t => t • P t H) (hp.2.self_of_nhds v).1 hH
    simpa only [Y,map_add,map_smul] using hs
  have he : ContMDiffAt (I₀).tangent I₀ ∞
      (fun z : TangentBundle I₀ M => riemannianExp I₀ M z.1 z.2) (Y 0) := by
    apply contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    apply isOpen_setOfPred_mem_expDomain.mem_nhds
    change (Y 0).2 ∈ expDomain I₀ M (Y 0).1
    rw [expDomain_eq_univ_of_completeSpace]
    exact mem_univ _
  refine ⟨he.comp 0 hc,?_⟩
  have h0 {y : M} (W : TangentSpace I₀ y) (hy : y=x) (hW : W=v) :
      riemannianExp I₀ M y W = maximalGeodesic I₀ M x v 1 := by
    subst y;rw [hW,riemannianExp_def]
  unfold endpoint
  rw [zero_smul,add_zero]
  exact h0 _ (maximalGeodesic_zero _ _) (hp.1 v)

theorem dphi_family (x : M) {s : Set ℝ} {V : ℝ → TangentSpace I₀ x}
    {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (hv : ContinuousOn V s)
    {S : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (V z) t)}
    (hS : ∀ z ∈ s, Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x (V z)) (S z))
    (h0 : ∀ z ∈ s, ∀ W, S z 0 W = W)
    (hS' : ∀ W, ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (V z) 1,S z 1 W⟩ :
        TangentBundle I₀ M)) s)
    {a K : ℝ} (hK : 0 ≤ K) (ha : ∀ z ∈ s, ‖V z‖ ≤ a)
    (hk : ∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
      |hessian I₀ φ y U W| ≤ K*‖U‖*‖W‖) (ha' : 0 ≤ a) :
    ∃ g : ℝ → TangentSpace I₀ x →L[ℝ] ℝ, ContinuousOn g s ∧
      ∀ z ∈ s, ‖g z - mvfderiv I₀ φ x‖ ≤ K*a ∧
        ∀ Z, g z Z = mvfderiv I₀ φ (maximalGeodesic I₀ M x (V z) 1) (S z 1 Z) := by
  let y := fun z => maximalGeodesic I₀ M x (V z) 1
  have hc : ContinuousOn y s := by
    rw [show y = riemannianExp I₀ M x ∘ V from funext fun z => (riemannianExp_def x (V z)).symm]
    exact (Orbit.radial_contMDiff x).continuous.comp_continuousOn hv
  have hw : ContinuousOn (fun z => (⟨y z,mgradient I₀ φ (y z)⟩ : TangentBundle I₀ M)) s :=
    (mdifferentiable_mgradient hφ).continuous.comp_continuousOn hc
  obtain ⟨w,hc',hw'⟩ := Orbit.continuous_inverse (x:=x)
    (P:=fun z => S z 1) (fun z h => (hS z h 1 (right_mem_Icc.mpr zero_le_one)).1) hS' hw
  let g := fun z => innerSL ℝ (w z)
  refine ⟨g,(innerSL ℝ).continuous.comp_continuousOn hc',?_⟩
  intro z hz
  have hW (Z) : g z Z = mvfderiv I₀ φ (y z) (S z 1 Z) := by
    have hh := (hw' z hz).2.2 Z
    change ⟪w z,Z⟫ = _
    rw [real_inner_comm,hh,real_inner_comm,inner_mgradient]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun W => ?_),hW⟩
  rw [sub_apply,hW,Real.norm_eq_abs]
  exact (dphi_change x (V z) (hS z hz) (h0 z hz) hφ
    (fun y hy => hk y (hy.trans (ha z hz))) W).trans (by gcongr; exact ha z hz)

end MAKH.Accel
