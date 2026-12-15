module

public import Geometry.JacobiSecond
public import Geometry.RadialLinear

/-! The particular family from Section 5.1. The transverse initial speed
is affine in a parallel frame, including the general vertical direction U. -/
@[expose] public section
noncomputable section
open Bundle Filter Set TauCeti.Manifold CovariantDerivative
open MAKH.Accel MAKH.GeoPath
open scoped ContDiff Manifold Topology
namespace MAKH.AB.SecondVariation

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "LC" => leviCivitaConnection I₀ M

/-- The base point, directions and initial velocity are arbitrary. The
parallel frame is chosen before the vertical perturbation or the time. -/
theorem radial_jacobi {x : M} (X : TangentSpace I₀ x) :
    ∃ P, Radial (x:=x) X P ∧ ∀ z U : TangentSpace I₀ x,
      let c := maximalGeodesic I₀ M x X
      let F := fun a => maximalGeodesic I₀ M (c a) (P a (z + a • U))
      let w := W I₀ F
      let v := Z I₀ F
      let y := Da I₀ F w
      y 0 0 = 0 ∧ Da I₀ F v 0 0 = U ∧
      Ds I₀ F y 0 0 = -(LC).curvatureTensor x X z X ∧
      ∀ s, Ds I₀ F (Ds I₀ F y) 0 s + R I₀ F y v v 0 s =
        -dR I₀ F (Ds I₀ F) w v w 0 s - dR I₀ F (Da I₀ F) w v v 0 s -
         4 • R I₀ F w v (Ds I₀ F w) 0 s := by
  obtain ⟨P,hP⟩ := radial_exists (x:=x) X
  refine ⟨P,hP,?_⟩
  intro z U c F w v y
  have hall (b : M) (A : TangentSpace I₀ b) (t : ℝ) : t ∈ geodesicInterval I₀ M b A := by
    rw [mem_geodesicInterval_iff_smul_mem_expDomain,expDomain_eq_univ_of_completeSpace]
    exact mem_univ _
  have smooth (s : ℝ) : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I₀ 4
      (fun p : ℝ × ℝ => F p.1 p.2) (0,s) := by
    have ht : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t) 0 := contMDiffAt_id
    have ha := ContMDiffAt.add_sectionAlong (b:=c) (s:=fun a => P a z)
      (t:=fun a => a • P a U) (hP.2.self_of_nhds z).1 (ht.smul_totalSpace (hP.2.self_of_nhds U).1)
    have hs : ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞
        (fun a => TotalSpace.mk' E (c a) (P a (z+a • U))) 0 := by
      simpa only [map_add,map_smul] using ha
    exact (lifted_smooth (a:=c) (v:=fun a => P a (z+a • U)) hs (hall _ _ s)).of_le (by simp)
  have hc : (fun a => F a 0) = c := funext fun _ => maximalGeodesic_zero _ _
  have hV : ∀ᶠ a in 𝓝 (0:ℝ), Da I₀ F v a 0 = P a U := by
    filter_upwards [hP.2] with a hpa
    have hv := alongCurve_congr_heq LC (γ:=fun b => F b 0) (fun b => v b 0)
      (δ:=c) (W:=fun b => P b (z+b • U)) (t:=a)
      (Eventually.of_forall fun b => congrFun hc b)
      (Eventually.of_forall fun _ => heq_of_eq (curveVelocity_maximalGeodesic_zero _ _))
    refine (eq_of_heq hv).trans ?_
    have hu (A : TangentSpace I₀ x) := differentiableAt_sectionCoord c (fun b => P b A)
      ((hpa A).1.mdifferentiableAt (by simp)) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) _)
    have ht : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t) a := contMDiffAt_id
    have hf := differentiableAt_sectionCoord c (fun b => b • P b U)
      ((ht.smul_totalSpace (hpa U).1).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) _)
    simp only [map_add,map_smul]
    rw [alongCurve_add LC _ _ _ (hu z) hf,
        alongCurve_smul LC _ _ (fun b => b) differentiableAt_id (hu U)]
    simp only [c,(hpa z).2,(hpa U).2,deriv_id'',one_smul,smul_zero,add_zero,zero_add]; rfl
  have hsecond : Da I₀ F (Da I₀ F v) 0 0 = 0 := by
    have he := alongCurve_congr_heq LC (γ:=fun a => F a 0) (fun a => Da I₀ F v a 0)
      (δ:=c) (W:=fun a => P a U) (t:=0) (Eventually.of_forall fun a => congrFun hc a)
      (hV.mono fun _ h => heq_of_eq h)
    exact (eq_of_heq he).trans (hP.2.self_of_nhds U).2
  refine ⟨?_,hV.self_of_nhds.trans (hP.1 U),?_,?_⟩
  · change alongCurve LC (fun a => F a 0) (fun a => curveVelocity I₀ (fun b => F b 0) a) 0 = 0
    rw [hc]
    exact (acceleration_def LC c 0).symm.trans
      (acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval)
  · refine (initial_derivative I₀ F (smooth 0) hsecond).trans ?_
    have hX : W I₀ F 0 0 = X := by
      change curveVelocity I₀ (fun a => F a 0) 0 = X
      rw [hc]; exact curveVelocity_maximalGeodesic_zero _ _
    have hz : Z I₀ F 0 0 = z := by
      refine (curveVelocity_maximalGeodesic_zero _ _).trans ?_
      simp [hP.1]; rfl
    have h0 : F 0 0 = x := (congrFun hc 0).trans (maximalGeodesic_zero _ _)
    have hR {b : M} (L N : TangentSpace I₀ b) (hb : b = x) (hl : L = X) (hn : N = z) :
        -(LC).curvatureTensor b L N L = -(LC).curvatureTensor x X z X := by
      subst b; rw [hl,hn]
    exact hR _ _ h0 hX hz
  · intro s
    apply second_jacobi I₀ F (smooth s)
    apply Eventually.of_forall
    intro t
    exact (acceleration_def LC (F t.1) t.2).symm.trans
      (acceleration_maximalGeodesic_eq_zero (hall _ _ _))

end MAKH.AB.SecondVariation
