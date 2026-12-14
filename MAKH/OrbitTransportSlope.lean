module

public import MAKH.OrbitTransportPoint
public import MAKH.OrbitTransportBlocks
public import MAKH.GeoTriple
public import MAKH.MaxBasePairs

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}


/-- Horizontal derivative of a scalar function of two tangent vectors, in a fixed chart. -/
def pairSlope (f : ∀ x : M, TangentSpace I₀ x → TangentSpace I₀ x → ℝ)
    (p x : M) (X Y : TangentSpace I₀ x) : TangentSpace I₀ x →L[ℝ] ℝ :=
  let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x
  let Γ := localConnection E p x
  (fderiv ℝ (inPairChart E f p) (extChartAt I₀ p x,T X,T Y)).comp
    (T.prod (((-Γ (T X)).comp T).prod ((-Γ (T Y)).comp T)))

omit [CompactSpace M] [IsRiemannianManifold I₀ M] in
theorem pairSlope_deriv (hf : SmoothPair E f) {γ : ℝ → M} {t : ℝ} (p : M)
    (hp : γ t ∈ (extChartAt I₀ p).source) (hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t)
    (W Z : ∀ s, TangentSpace I₀ (γ s))
    (hW : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (W s)) t)
    (hZ : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (Z s)) t)
    (hW₀ : alongCurve (leviCivitaConnection I₀ M) γ W t = 0)
    (hZ₀ : alongCurve (leviCivitaConnection I₀ M) γ Z t = 0) :
    HasDerivAt (fun u => f (γ u) (W u) (Z u))
      (pairSlope f p (γ t) (W t) (Z t) (curveVelocity I₀ γ t)) t := by
  let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ t)
  let cv := curveVelocity I₀ γ t
  let w := sectionCoord ℝ (F:=E) γ W p
  let z := sectionCoord ℝ (F:=E) γ Z p
  let β := fun u ↦ (extChartAt I₀ p (γ u), w u, z u)
  let Γ := localConnection E p (γ t)
  let β' := (T cv, -(Γ (w t) (T cv)), -(Γ (z t) (T cv)))
  have hbase := base_coord_deriv p hp hγ
  have h₁ := parallel_coord_deriv p hp hγ W hW hW₀
  have h₂ := parallel_coord_deriv p hp hγ Z hZ hZ₀
  rw [hbase.deriv] at h₁ h₂
  have hd : HasDerivAt β β' t := hbase.prodMk (h₁.prodMk h₂)
  have heq : (fun s ↦ f (γ s) (W s) (Z s)) =ᶠ[𝓝 t] (inPairChart E f p ∘ β) := by
    filter_upwards [hγ.continuousAt.eventually
      ((isOpen_extChartAt_source (I:=I₀) p).mem_nhds hp)] with s hs
    simp only [Function.comp_apply,β,w,z,sectionCoord_apply]
    exact (inPairChart_apply (f:=f) p hs (W s) (Z s)).symm
  have hf' := (hf p (β t) ((extChartAt I₀ p).map_source hp)).differentiableAt_one
  have h := (hf'.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq heq
  simp only [β',β,w,z,sectionCoord_apply] at h
  exact h

/-- Independence of the auxiliary chart follows by testing both
derivatives on the same radial parallel fields at time zero. -/
theorem pairSlope_eq (hf : SmoothPair E f) (p x : M)
    (hp : x ∈ (extChartAt I₀ p).source) (X Y V : TangentSpace I₀ x) :
    pairSlope f x x X Y V = pairSlope f p x X Y V := by
  obtain ⟨P,hP⟩ := Accel.radial_exists (x:=x) V
  let γ := maximalGeodesic I₀ M x V
  have h0 : γ 0 = x := maximalGeodesic_zero x V
  have hh := hP.2.self_of_nhds
  have h (q : M) (hq : x ∈ (extChartAt I₀ q).source) :
      HasDerivAt (fun s => f (γ s) (P s X) (P s Y)) (pairSlope f q x X Y V) 0 := by
    have he {y : M} (U W Z : TangentSpace I₀ y) (hy : y=x) (hu : U=X) (hw : W=Y) (hz : Z=V) :
        pairSlope f q y U W Z = pairSlope f q x X Y V := by
      subst y;rw [hu,hw,hz]
    have ha := pairSlope_deriv hf (γ:=γ) (t:=0) q (h0.symm ▸ hq) (radial_md x V 0)
      (fun s => P s X) (fun s => P s Y) ((hh X).1.mdifferentiableAt (by simp))
      ((hh Y).1.mdifferentiableAt (by simp)) (hh X).2 (hh Y).2
    rw [← he (P 0 X) (P 0 Y) (curveVelocity I₀ γ 0) h0 (hP.1 X) (hP.1 Y)
      (curveVelocity_maximalGeodesic_zero x V)]
    exact ha
  exact (h x (mem_extChartAt_source _)).unique (h p hp)

end MAKH.Orbit


