module

public import DiniEndpoint.ABGaugeCover
public import DiniEndpoint.ABEntries

/-! A unitary atlas for the double exponential map. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
open Metric Manifold TauCeti.Manifold MAKH.Riemannian
open MAKH.Frozen MAKH.ABSharp MAKH.Strong MAKH.Chart MAKH.Intrinsic MAKH.CTW MAKH.AH

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {F u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

variable [CompactSpace M] [ConnectedSpace M]
local notation "Fld" => FrameField E M
variable {x : M} {U : Set M}



open Profile Paired OrbitCenter
local notation "Ix" => Fin n ⊕ Fin n
local notation "W" => FrameSpace E

def AdaptedAtlas (J : EndField E M) (e : AtlasFrame I₀ M) (U : Set M) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ v : TangentSpace I₀ x, e y ((e x).symm (J x v)) =
    J y (e y ((e x).symm v))

omit [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)]
  [CompactSpace M] [ConnectedSpace M] [IsManifold I₀ ∞ M] in
theorem intrinsic_basis (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (v : Fin n → TangentSpace I₀ x) (hn : entries (J x) (ωg x) v = 1) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace I₀ x),
      (∀ i, b (.inl i) = v i) ∧ ∀ i, b (.inr i) = J x (v i) := by
  have he (i k : Fin n) : hermitian (J x) (v i) (v k) = if i = k then 1 else 0 := by
    have hv := congrArg (fun A : Mat => A i k) hn
    simp only [entries,of_apply,Matrix.one_apply] at hv
    refine Eq.trans ?_ hv
    apply Complex.ext
    · exact (hg x (v i) (v k)).symm
    · change ⟪J x (v i),v k⟫ = ωg x (v i) (v k)
      rw [← hg,hw.2.2.1]
  have ho := real_orthonormal_of_unitary (J x) (J_norm hJ hw hg) he
  have hcard : Fintype.card (Fin n ⊕ Fin n) = finrank ℝ (TangentSpace I₀ x) := by
    have hd' : finrank ℝ (TangentSpace I₀ x) = 2*n := hd
    simp [hd',two_mul]
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨OrthonormalBasis.mk ho hsp.ge,fun i => ?_,fun i => ?_⟩
  all_goals rw [OrthonormalBasis.coe_mk]; rfl

theorem unitary_patch (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hv : Auxiliary.LogVolume n hw u F) (p : M) :
    ∃ (U : Set M) (e : AtlasFrame I₀ M), IsOpen U ∧ p ∈ U ∧
      AtlasSmooth e U ∧ AdaptedAtlas J e U := by
  classical
  obtain ⟨P⟩ := diagonal_gauge hd hJ hv p
  obtain ⟨U,hU,ho,hp⟩ := _root_.mem_nhds_iff.mp (P.intrinsic_norm.and
    (eventually_all.mpr P.X_smooth))
  choose b h₁ h₂ using fun y (hy : y ∈ U) =>
    intrinsic_basis hd hJ hw hg (fun i => P.X i y) (hU hy).1
  obtain ⟨_,_,_,a,_⟩ := local_isometry (I:=I₀) p
  let d : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) := (a p).trans (b p hp).repr
  let e : AtlasFrame I₀ M := fun y => if hy : y ∈ U then d.trans (b y hy).repr.symm else a y
  let X : (Fin n ⊕ Fin n) → Fld := Sum.elim P.X (fun i z => J z (P.X i z))
  have hX (y : M) (hy : y ∈ U) (i : Fin n ⊕ Fin n) : b y hy i = X i y := by
    cases i with
    | inl i => exact h₁ y hy i
    | inr i => exact h₂ y hy i
  refine ⟨U,e,ho,hp,?_,?_⟩
  · intro y hy v
    have hf : ContMDiffAt ((I₀).prod 𝓘(ℝ,W)) I₀ ∞ Prod.fst (y,v) := contMDiffAt_fst
    have hF : ContMDiffAt ((I₀).prod 𝓘(ℝ,W)) (I₀).tangent ∞
        (fun z : M × W => (⟨z.1,∑ i, d z.2 i • X i z.1⟩ : TangentBundle I₀ M)) (y,v) := by
      refine ContMDiffAt.sum_sectionAlong (V:=TangentSpace I₀) Finset.univ
        (fun i (z : M × W) => d z.2 i • X i z.1) hf ?_
      intro i _
      have hu : ContMDiffAt I₀ (I₀).tangent ∞
          (fun z => (⟨z,X i z⟩ : TangentBundle I₀ M)) y := by
        cases i with
        | inl i => exact (hU hy).2 i
        | inr i => exact complex_section hJ ((hU hy).2 i)
      have ha : ContMDiffAt ((I₀).prod 𝓘(ℝ,W)) 𝓘(ℝ) ∞
          (fun z : M × W => d z.2 i) (y,v) :=
        (((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp
          d.toContinuousLinearEquiv.contDiff).contDiffAt.contMDiffAt).comp (y,v) contMDiffAt_snd
      exact ha.smul_totalSpace (hu.comp (y,v) hf)
    apply hF.congr_of_eventuallyEq
    have hn : ∀ᶠ z : M × W in 𝓝 (y,v), z.1 ∈ U :=
      continuousAt_fst.preimage_mem_nhds (ho.mem_nhds hy)
    filter_upwards [hn] with z hz
    simp only [e,dite_eq_left hz,LinearIsometryEquiv.trans_apply,← OrthonormalBasis.sum_repr_symm,
      hX z.1 hz]
  intro y hy z hz v
  let T := (e y).symm.trans (e z)
  have hb (i : Fin n ⊕ Fin n) : T (b y hy i) = b z hz i := by
    simp [T,e,hy,hz,OrthonormalBasis.repr_self]
  have hj (i : Fin n ⊕ Fin n) : T (J y (b y hy i)) = J z (T (b y hy i)) := by
    rw [hb]
    cases i with
    | inl i => rw [h₁ y hy,h₁ z hz,← h₂ y hy,← h₂ z hz,hb]
    | inr i => rw [h₂ y hy,h₂ z hz,hJ.2,hJ.2,map_neg,← h₁ y hy,← h₁ z hz,hb]
  change T (J y v) = J z (T v)
  rw [← (b y hy).sum_repr v]
  simp only [map_sum,map_smul,hj]

end MAKH.AB
