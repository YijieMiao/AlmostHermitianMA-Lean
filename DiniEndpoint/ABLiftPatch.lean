module

public import DiniEndpoint.ABLiftFamily

/-! Uniform charts for the horizontal and mixed forms. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB.Lift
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


local notation "Fld" => FrameField E M
variable {x : M} {U : Set M}



open Profile Paired OrbitCenter
local notation "Ix" => Fin n ⊕ Fin n
local notation "W" => FrameSpace E

variable {e : AtlasFrame 𝓘(ℝ,E) M}

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {r R C : ℝ}

def transported (J : EndField E M) (e : AtlasFrame I₀ M) (y : M) (z : W) :=
  driftIn J e (out e y z)

structure Patch (J : EndField E M) (R r C : ℝ) (x : M) (e : AtlasFrame I₀ M) : Prop where
  radius : 2*r ≤ R
  normal : ∀ y : M, IsNormalDomain I₀ M y (ball 0 R)
  smooth : SmoothFrame r (based e x)
  complex : ∀ z : TangentSpace I₀ x, ‖z‖ < r →
    ∀ X : TangentSpace I₀ x, based e x z (J x X) =
      J (riemannianExp I₀ M x z) (based e x z X)
  change : Controlled (transition e R x) (transported J e x) r C

omit [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold I₀ M] in
theorem Patch.mono (h : Patch J R r C x e) {r' C' : ℝ} (hr : r' ≤ r) (hc : C ≤ C') :
    Patch J R r' C' x e :=
  ⟨by linarith [h.radius],h.normal,⟨h.smooth.1,fun z hz => h.smooth.2 z (hz.trans_le hr)⟩,
    fun z hz => h.complex z (hz.trans_le hr),h.change.mono hr hc⟩

theorem patch_at (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hv : Auxiliary.LogVolume n hw u F) (hR : 0 < R)
    (hn : ∀ x : M, IsNormalDomain I₀ M x (ball 0 R)) (x : M) :
    ∃ (e : AtlasFrame I₀ M) (r C : ℝ), 0 < r ∧ 1 ≤ C ∧
      ∀ y ∈ ball x r, Patch J R r C y e := by
  obtain ⟨S,e,ho,hx,hs,hc⟩ := unitary_patch hd hJ hg hv x
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let d := min (a/2) (R/2)
  have h₁ : 0 < d := by unfold d; positivity
  have h₂ : 2*d ≤ a := by unfold d; linarith [min_le_left (a/2) (R/2)]
  have h₃ : 2*d ≤ R := by unfold d; linarith [min_le_right (a/2) (R/2)]
  have hsmall (y : M) (hy : y ∈ ball x d) : ball y d ⊆ S := by
    refine fun z hz => ha' (mem_ball.mpr ?_)
    exact (dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hz,mem_ball.mp hy])
  have hm (y : M) (hy : y ∈ ball x d) (v : W) (hv : ‖v‖ < d) : out e y v ∈ S := by
    apply hsmall y hy
    rw [mem_ball,dist_comm]
    exact (dist_riemannianExp_le (I:=I₀) y (e y v)).trans_lt (by simpa using hv)
  have hdiff : ∀ᶠ p : M × (W × W) in 𝓝 (x,0),
      ContMDiffAt ((I₀).prod 𝓘(ℝ,W × W)) 𝓘(ℝ,W) ∞
        (Function.uncurry (transition e R)) p := by
    filter_upwards [ball_mem_nhds (x,(0:W × W)) h₁] with p hp
    rw [mem_ball,Prod.dist_eq,dist_zero_right] at hp
    obtain ⟨hy,hz⟩ := max_lt_iff.mp hp
    exact transition_smooth hs hn (hsmall p.1 hy (mem_ball_self h₁))
      (hm p.1 hy p.2.1 ((norm_fst_le p.2).trans_lt hz))
      ((doubleExp_dist e p.1 p.2).trans_lt (by linarith))
  have hb : ∀ᶠ p : M × W in 𝓝 (x,0),
      ContMDiffAt ((I₀).prod 𝓘(ℝ,W)) 𝓘(ℝ,W →L[ℝ] W →L[ℝ] W) ∞
        (Function.uncurry (transported J e)) p := by
    filter_upwards [ball_mem_nhds (x,(0:W)) h₁] with p hp
    rw [mem_ball,Prod.dist_eq,dist_zero_right] at hp
    obtain ⟨hy,hz⟩ := max_lt_iff.mp hp
    exact (driftIn_smooth hJ hs (hm p.1 hy p.2 hz)).comp p
      (out_smooth hs (hsmall p.1 hy (mem_ball_self h₁)) p.2)
  have he (y : M) (_hy : y ∈ ball x d) (v : W) (hv : ‖v‖ < d) :
      transition e R y (0,v) = v ∧ transition e R y (v,0) = v := by
    have h0 (z : M) : out e z 0 = z := by simp [out]
    have hv' : e y v ∈ ball 0 R := by simpa using hv.trans (by linarith : d < R)
    simp only [transition,doubleExp,back,h0,and_self]
    rw [out,(hn y).riemannianLog_riemannianExp hv',LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨r,C,hr,hC,hr',h⟩ := local_family hdiff hb h₁ he
  refine ⟨e,r,C,hr,hC,?_⟩
  intro y hy
  have hy' := ball_subset_ball hr' hy
  refine ⟨by linarith,hn,based_smooth (fun z hz =>
    hs z (hsmall y hy' (ball_subset_ball hr' hz))),?_,h y hy⟩
  intro z hz X
  exact hc y (hsmall y hy' (mem_ball_self h₁)) _
    (hsmall y hy' (by rw [mem_ball,dist_comm]; exact (dist_riemannianExp_le y z).trans_lt (hz.trans_le hr'))) X

theorem uniform_patch (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hv : Auxiliary.LogVolume n hw u F) :
    ∃ R r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ x : M, ∃ e, Patch J R r C x e := by
  obtain ⟨R,hR,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  choose e d k hd' _ hc using patch_at hd hJ hg hv hR hn
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => ball y (d y))
    (fun _ => isOpen_ball) (fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (hd' y)⟩)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ s, t < d i :=
    (eventually_all_finset s).mpr fun i _ => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hd' i))
  obtain ⟨δ,hδ',hδ⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨K,hK⟩ := (s.finite_toSet.image k).bddAbove
  refine ⟨R,δ,max 1 K,hδ,le_max_left _ _,?_⟩
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨e i,(hc i x hx).mono (hδ' i hi).le
    ((hK (mem_image_of_mem k hi)).trans (le_max_right _ _))⟩

end MAKH.AB.Lift
