module

public import MAKH.MaxBasePaper
public import MAKH.PairedDeficit

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Isometric fibre coordinates over the exponential chart at x. -/
abbrev Frame (x : M) :=
  ∀ X : TangentSpace I x, TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (riemannianExp I M x X)

variable {x : M}

/-- Joint base and fibre variation, as an actual point of the tangent bundle. -/
def lift (F : Frame (I:=I) x) (a : TangentSpace I x × TangentSpace I x) : TangentBundle I M :=
  ⟨riemannianExp I M x a.1,F a.1 a.2⟩

def Centered (F : Frame (I:=I) x) : Prop :=
  ∀ v : TangentSpace I x, lift F (0,v) = (⟨x,v⟩ : TangentBundle I M)

def SmoothFrame (δ : ℝ) (F : Frame (I:=I) x) : Prop :=
  Centered F ∧ ∀ X : TangentSpace I x, ‖X‖ < δ → ∀ v : TangentSpace I x,
    ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) I.tangent ∞ (lift F) (X,v)

def base (φ : M → ℝ) (x : M) (X : TangentSpace I x) : ℝ := φ (riemannianExp I M x X)

def endpoint (φ : M → ℝ) (F : Frame (I:=I) x) (a : TangentSpace I x × TangentSpace I x) : ℝ :=
  φ (riemannianExp I M (riemannianExp I M x a.1) (F a.1 a.2))

theorem base_zero (φ : M → ℝ) (x : M) : base (I:=I) φ x 0 = φ x := by
  simp [base]

omit [I.Boundaryless] in
theorem endpoint_zero {F : Frame (I:=I) x} (hF : Centered F) (φ : M → ℝ) (v : TangentSpace I x) :
    endpoint φ F (0,v) = base (I:=I) φ x v :=
  congrArg (fun z : TangentBundle I M => φ (riemannianExp I M z.1 z.2)) (hF v)

variable [IsRiemannianManifold I M] [CompactSpace M]

theorem exp_smooth (x : M) (v : TangentSpace I x) :
    ContMDiffAt 𝓘(ℝ,TangentSpace I x) I ∞ (riemannianExp I M x) v := by
  apply contMDiffAt_riemannianExp
  rw [expDomain_eq_univ_of_completeSpace]
  exact mem_univ _

theorem base_smooth {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    ContDiff ℝ ∞ (base (I:=I) φ x) :=
  contDiff_iff_contDiffAt.mpr fun v => ((hφ _).comp v (exp_smooth x v)).contDiffAt

theorem endpoint_smooth {φ : M → ℝ} {δ : ℝ} {F : Frame (I:=I) x}
    (hF : SmoothFrame δ F) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : TangentSpace I x) (hX : ‖X‖ < δ) (v : TangentSpace I x) :
    ContDiffAt ℝ ∞ (endpoint φ F) (X,v) := by
  have he : ContMDiffAt I.tangent I ∞
      (fun z : TangentBundle I M => riemannianExp I M z.1 z.2) (lift F (X,v)) := by
    apply contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    apply isOpen_setOfPred_mem_expDomain.mem_nhds
    change (lift F (X,v)).2 ∈ expDomain I M (lift F (X,v)).1
    rw [expDomain_eq_univ_of_completeSpace]
    exact mem_univ _
  exact ((hφ _).comp (X,v) (he.comp (X,v) (hF.2 X hX v))).contDiffAt

end MAKH.OrbitCenter
