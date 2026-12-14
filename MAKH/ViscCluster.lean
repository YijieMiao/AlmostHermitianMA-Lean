module
public import MAKH.ViscZoom
public import MAKH.ViscAE
public import MAKH.ViscCommon
public import MAKH.ViscCauchy

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix TauCeti.PDE
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] {l L k R S M : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {x : EuclideanSpace ℝ d} {f : EuclideanSpace ℝ d → ℝ}

variable [Nonempty d] {N : ℕ} {v : Fin N → EuclideanSpace ℝ d}
  {G : Matrix d d ℝ → ℝ} {u : EuclideanSpace ℝ d → ℝ} {A K ε : ℝ}
  {U : ℕ → EuclideanSpace ℝ d → ℝ}

local notation "Hess" => E →L[ℝ] E →L[ℝ] ℝ


/-- A single Hessian on the zero level controls the entire tail of
the mollifications on a neighbourhood. The direction caps for the
original function need not be attained at the same centre or step. -/
theorem cluster (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    (hk : 0 < K) (h : Semi u K)
    (hU : ∀ n, ContDiff ℝ 2 (U n))
    (hpos : ∀ n, ∀ y ∈ ball (0:E) (1/8), 0 ≤ G (hessian e (U n) y))
    (hx : x ∈ ball (0:E) (1/8)) (hlift : Transfers x u U) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ n₀ : ℕ, ∀ y ∈ ball x r,
      ∀ m ≥ n₀, ∀ n ≥ n₀, ‖Jet.d2 (U m) y - Jet.d2 (U n) y‖ ≤ ε := by
  obtain ⟨N,v,A,hN,hA,hv,hdir⟩ := higher_directions e hl hL
  have hD : DirectionBound G v A := hdir hG
  have lower (i) := caps_lower hG hv hD hx hk h hlift hU (fun n => hpos n x hx) (hv i)
  obtain ⟨p,C,hp,hC,H⟩ := sample hl hL hG hc hs ht
  obtain ⟨D,hD',hcommon⟩ := common_limit (d:=d) hN hp hC
  refine cauchy_of_centres hA hD' ?_
  intro ε hε
  obtain ⟨R,m,s,hR,hR',hi,hm,hs',hc',hw⟩ := H x hx v hv
    (fun i => ⟨_,cap_K hx h (hv i)⟩) lower ε hε
  let w := fun i n z => m i - diff u (v i) (s i n) z
  let P := fun (_ : E) (a : Fin N → ℝ) => ∃ B : Hess, (∀ z w, B z w = B w z) ∧
    G (coeff e B) = 0 ∧ ∀ i, a i = m i - B (v i) (v i)
  have Hae : ∀ᵐ z ∂volume, z ∈ ball x R → ∃ a : Fin N → ℝ, P z a ∧
      ∀ i, Tendsto (fun n => w i n z) atTop (𝓝 (a i)) := by
    filter_upwards [ae_level hG hc hs ht h] with z hz
    intro hzi
    obtain ⟨B,hsym,hzero,he⟩ := hz (hi hzi)
    refine ⟨fun i => m i - B (v i) (v i),⟨B,hsym,hzero,fun _ => rfl⟩,?_⟩
    exact fun i => tendsto_const_nhds.sub ((he _ (hv i)).comp (hs' i))
  obtain ⟨_,_,a,⟨B,hsym,hzero,he⟩,hb⟩ := hcommon x R ε hR hε w P hw hc' Hae
  exact ⟨B,near_jet hU hlift hpos hx hv hD hsym hzero (by positivity) hR'
    (mul_pos hD' hε).le hm (fun i => (he i).symm.trans_le (hb i))⟩

end MAKH.Regularize
