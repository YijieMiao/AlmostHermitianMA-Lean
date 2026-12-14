module

public import MAKH.PerronSmooth

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V} {g : V → ℝ}

namespace Smooth

variable (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hconc : ConcaveOn ℝ univ G)

include hl hell hconc

omit [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d] in
theorem Candidate.blend {δ : ℝ} (hδ : 0 < δ)
    (hu : Candidate e G g u) (hv : Candidate e G g v) :
    Candidate e G g (Perron.blend δ u v) := by
  have hc := hu.1.1.add ((ramp_smooth δ).continuous.comp_continuousOn (hv.1.1.sub hu.1.1))
  have hreg := fun y hy ↦ blend_smooth δ (hu.2 y hy) (hv.2 y hy)
  refine ⟨⟨hc,fun y hy ↦ (blend_bounds hδ u v y).2.2.trans
    (max_le (hu.1.2.1 y hy) (hv.1.2.1 y hy)),?_⟩,hreg⟩
  intro y hy q hq hm
  exact classical_upper e hl hell (hreg y hy)
    (blend_subsolution e hl hell hconc hδ (hu.2 y hy) (hv.2 y hy)
      (hu.inequality hy) (hv.inequality hy)) hq hm

variable (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1))

include hz hg in
omit [DecidableEq d] [Nonempty d] in
/-- A single C² candidate dominates an arbitrary continuous strict
minorant of the envelope on a compact subset of the closed ball. -/
theorem dominate (e : OrthonormalBasis d ℝ V) {K : Set V} {w : V → ℝ}
    (hK : IsCompact K) (hin : K ⊆ closedBall 0 1) (hc : ContinuousOn w K)
    (hb : ∀ y ∈ K, w y < envelope e G g y) :
    ∃ f, Candidate e G g f ∧ ∀ y ∈ K, w y < f y := by
  let P := fun S : Set V ↦ ∃ (δ : ℝ) (f : V → ℝ), 0 < δ ∧ Candidate e G g f ∧
    ∀ y ∈ S, w y + δ < f y
  suffices hp : P K by
    obtain ⟨δ,f,hδ,hf,h⟩ := hp
    exact ⟨f,hf,fun y hy ↦ (lt_add_of_pos_right _ hδ).trans (h y hy)⟩
  apply hK.induction_on (p := P)
  · obtain ⟨_,f,hf,_⟩ := candidates_nonempty hl hell hz hg e 0
    exact ⟨1,f,one_pos,hf,by simp⟩
  · rintro S T hst ⟨δ,f,hδ,hf,h⟩
    exact ⟨δ,f,hδ,hf,fun y hy ↦ h y (hst hy)⟩
  · rintro S T ⟨a,u,ha,hu,hs⟩ ⟨b,v,hb',hv,ht⟩
    refine ⟨min a (b/2),blend (b/2) u v, lt_min ha (half_pos hb'),
      Candidate.blend hl hell hconc (half_pos hb') hu hv,?_⟩
    intro y hy
    have h := blend_bounds (half_pos hb') u v y
    rcases hy with hy|hy
    · exact ((add_le_add_right (min_le_left _ _) _).trans_lt (hs y hy)).trans_le h.1
    · linarith only [ht y hy, min_le_right a (b/2), h.2.1]
  · intro z hz'
    let δ := (envelope e G g z - w z)/3
    have hδ : 0 < δ := div_pos (sub_pos.mpr (hb z hz')) (by norm_num)
    obtain ⟨f,hf,hnear⟩ := candidate_near hl hell hz hg e z hδ
    have hpt : w z + δ < f z := by unfold δ at *; linarith only [hδ,hnear]
    have hn : ∀ᶠ y in 𝓝[K] z, w y + δ < f y :=
      Filter.Tendsto.eventually_lt ((hc z hz').add continuousWithinAt_const)
        (hf.1.1.mono hin z hz') hpt
    exact ⟨{y | w y + δ < f y},hn,δ,f,hδ,hf,fun _ hy ↦ hy⟩

/-- Insert a local bump by a smooth maximum. -/
def patch (δ : ℝ) (u w : V → ℝ) (x : V) (r : ℝ) (z : V) :=
  if dist z x < r then blend δ u w z else u z

omit [FiniteDimensional ℝ V] [Nonempty d] [DecidableEq d] in
theorem Candidate.patch {δ : ℝ} (hδ : 0 < δ) {w : V → ℝ} {r : ℝ}
    (hu : Candidate e G g u) (hin : closedBall x r ⊆ ball (0:V) 1)
    (hw : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 w y ∧ 0 < G (hessian e w y))
    (hb : ∀ y, dist y x = r → w y < u y) :
    Candidate e G g (Smooth.patch δ u w x r) := by
  let f := Smooth.patch δ u w x r
  have hout {z : V} (hz : r ≤ dist z x) : f =ᶠ[𝓝 z] u := by
    rcases hz.eq_or_lt with h | h
    · have hx' := mem_closedBall.mpr h.ge
      have hc' := (hu.2 z (hin hx')).continuousAt
      filter_upwards [(hw z hx').1.continuousAt.eventually_lt hc' (hb z h.symm)] with y hy
      simp only [f, Smooth.patch,blend_dom hδ hy.le,ite_self]
    · have hd : ContinuousAt (fun y ↦ dist y x) z := by fun_prop
      filter_upwards [continuousAt_const.eventually_lt hd h] with y hy
      exact ite_eq_right hy.not_gt
  have hIn (y) (hy : dist y x < r) : f =ᶠ[𝓝 y] Perron.blend δ u w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hy)] with z hz'
    exact ite_eq_left (mem_ball.mp hz')
  have hreg (y) (hy : y ∈ ball (0:V) 1) : ContDiffAt ℝ 2 f y := by
    rcases lt_or_ge (dist y x) r with hi|ho
    · exact (blend_smooth δ (hu.2 y hy) (hw y (mem_closedBall.mpr hi.le)).1).congr_of_eventuallyEq
        (hIn y hi)
    · exact (hu.2 y hy).congr_of_eventuallyEq (hout ho)
  refine ⟨⟨?_,?_,?_⟩,hreg⟩
  · intro y hy
    rcases lt_or_ge (dist y x) r with hi|ho
    · exact (hreg y (hin (mem_closedBall.mpr hi.le))).continuousAt.continuousWithinAt
    · exact (hu.1.1 y hy).congr_of_eventuallyEq
        ((hout ho).filter_mono nhdsWithin_le_nhds) (hout ho).eq_of_nhds
  · intro y hy
    have hnot : r ≤ dist y x := by
      by_contra! h
      have hiy : ‖y‖ < 1 := by simpa using hin (mem_closedBall.mpr h.le)
      exact hiy.ne hy
    exact (hout hnot).eq_of_nhds.le.trans (hu.1.2.1 y hy)
  · intro y hy q hq hm
    rcases lt_or_ge (dist y x) r with hi|ho
    · have hp := hw y (mem_closedBall.mpr hi.le)
      exact classical_upper e hl hell (blend_smooth δ (hu.2 y hy) hp.1)
        (blend_subsolution e hl hell hconc hδ (hu.2 y hy) hp.1
          (hu.inequality hy) hp.2.le) hq
        (hm.congr ((hIn y hi).sub (EventuallyEq.rfl (f := q))))
    · exact hu.1.2.2 y hy q hq (hm.congr ((hout ho).sub (EventuallyEq.rfl (f := q))))

include hz hg

theorem envelope_supersolution (e : OrthonormalBasis d ℝ V) (hG : Continuous G) :
    IsSupersolution e G (envelope e G g) := by
  intro x hx q hq hm
  by_contra! hpos
  obtain ⟨r,w,hr,hin,hw,hb,hit⟩ := lower_bump e hG hx hq hm hpos
  have hs : sphere x r ⊆ closedBall x r := sphere_subset_closedBall
  have hc : ContinuousOn w (sphere x r) :=
    fun y hy ↦ (hw y (hs hy)).1.continuousAt.continuousWithinAt
  obtain ⟨u,hu,h⟩ := dominate hl hell hconc hz hg e (isCompact_sphere x r)
    (hs.trans (hin.trans ball_subset_closedBall)) hc (fun y hy ↦ hb y (mem_sphere.mp hy))
  let δ := (w x - envelope e G g x)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hit)
  have hpatch := Candidate.patch hl hell hconc hδ hu hin hw (fun y hy ↦ h y (mem_sphere.mpr hy))
  have hle := le_envelope hl hell hz hg hpatch (ball_subset_closedBall hx)
  rw [patch,ite_eq_left (by simpa using hr : dist x x < r)] at hle
  have hlow := (blend_bounds hδ u w x).2.1
  unfold δ at hlow hle
  linarith only [hit,hlow,hle]

/-- The envelope of C² candidates also solves the viscosity Dirichlet
problem. This construction provides the additional uniform approximation
by C² subsolutions on every compact subset of the open ball. -/
theorem dirichlet (e : OrthonormalBasis d ℝ V) (hG : Continuous G) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → g y = v y) ∧ IsSubsolution e G v ∧ IsSupersolution e G v ∧
      SmoothApprox e G v := by
  have hc := envelope_continuous hl hell hz hg hconc e
  refine ⟨envelope e G g, hc, envelope_boundary hl hell hz hg e, ?_,
    envelope_supersolution hl hell hconc hz hg e hG,?_⟩
  · apply subsolution_sup e hG
    intro x _ δ hδ
    obtain ⟨f,hf,h⟩ := candidate_near hl hell hz hg e x hδ
    exact ⟨f,hf.1.1.mono ball_subset_closedBall,hf.1.2.2,
      fun _ hy ↦ le_envelope hl hell hz hg hf (ball_subset_closedBall hy),h⟩
  · intro K hin hK ε hε
    have hsub := hin.trans ball_subset_closedBall
    obtain ⟨f,hf,h⟩ := dominate hl hell hconc hz hg e hK hsub
      ((hc.mono hsub).sub (continuousOn_const (c := ε))) (fun y _ ↦ sub_lt_self _ hε)
    refine ⟨f,fun y hy ↦ ⟨hf.2 y (hin hy),hf.inequality (hin hy),?_⟩⟩
    have hle := le_envelope hl hell hz hg hf (hsub hy)
    have hlt : envelope e G g y - ε < f y := h y hy
    exact abs_lt.mpr (by constructor <;> linarith only [hε, hle, hlt])

end Smooth

end MAKH.Perron
