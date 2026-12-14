module

public import MAKH.GeoPathBase
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}

/-- Logarithm in a uniform normal ball, interpreted as a point of TM. -/
def lift (I : ModelWithCorners ℝ E H) [I.Boundaryless] {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (r : ℝ) (z : M × M) : TangentBundle I M :=
  ⟨z.1, riemannianLog I M z.1 (ball 0 r) z.2⟩

/-- Segment on its full maximal open time interval. -/
def segment (I : ModelWithCorners ℝ E H) [I.Boundaryless] {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (r : ℝ) (x y : M) : ℝ → M :=
  maximalGeodesic I M x (riemannianLog I M x (ball 0 r) y)

variable (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {x y : M}

include hn

theorem log_mem (hxy : dist x y < r) :
    riemannianLog I M x (ball 0 r) y ∈ ball 0 r :=
  riemannianLog_mem ((hn x).mem_image_riemannianExp_ball subset_rfl hxy)

theorem log_dist (hxy : dist x y < r) :
    ‖riemannianLog I M x (ball 0 r) y‖ = dist x y :=
  ((hn x).dist_eq_norm_riemannianLog_of_mem_ball subset_rfl
    (by rwa [mem_ball, dist_comm])).symm

/-- Joint smoothness of the initial data, including points of the diagonal. -/
theorem lift_smooth (hxy : dist x y < r) :
    ContMDiffAt (I.prod I) I.tangent ∞ (lift I r) (x,y) := by
  have ha := contMDiffOn_totalSpaceMk_riemannianLog isOpen_univ (fun q _ => hn q)
  apply ha.contMDiffAt
  have ho : IsOpen {z : M × M | dist z.1 z.2 < r} :=
    isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  exact mem_of_superset (ho.mem_nhds (show (x,y) ∈ _ from hxy))
    (fun z hz => ⟨mem_univ _,(hn z.1).mem_image_riemannianExp_ball subset_rfl hz⟩)

theorem short_interval (hxy : dist x y < r) :
    Icc (0:ℝ) 1 ⊆ geodesicInterval I M x (riemannianLog I M x (ball 0 r) y) :=
  fun _ ht => (hn x).mem_geodesicInterval (log_mem hn hxy) ht.1 ht.2

theorem starts_ends (hxy : dist x y < r) :
    segment I r x y 0 = x ∧ segment I r x y 1 = y := by
  refine ⟨maximalGeodesic_zero _ _, ?_⟩
  rw [segment, ← riemannianExp_def]
  exact riemannianExp_riemannianLog ((hn x).mem_image_riemannianExp_ball subset_rfl hxy)

theorem segment_minimizes (hxy : dist x y < r) :
    pathELength I (segment I r x y) 0 1 = edist x y := by
  have h := (hn x).pathELength_riemannianExp_smul_eq_edist_of_mem_ball subset_rfl
      (log_mem hn hxy)
  simp only [riemannianExp_smul] at h
  rw [riemannianExp_riemannianLog ((hn x).mem_image_riemannianExp_ball subset_rfl hxy)] at h
  exact h

theorem segment_speed (hxy : dist x y < r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖curveVelocity I (segment I r x y) t‖ = dist x y :=
  (norm_curveVelocity_maximalGeodesic (short_interval hn hxy ht)).trans (log_dist hn hxy)

theorem segment_energy (hxy : dist x y < r) :
    energy I (segment I r x y) 0 1 = dist x y ^ 2 / 2 := by
  unfold segment
  rw [energy_maximalGeodesic zero_mem_geodesicInterval
    (short_interval hn hxy (right_mem_Icc.mpr zero_le_one)), log_dist hn hxy, sub_zero,one_mul]

theorem segment_geodesic (hxy : dist x y < r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    acceleration (leviCivitaConnection I M) (segment I r x y) t = 0 :=
  acceleration_maximalGeodesic_eq_zero (short_interval hn hxy ht)

end MAKH.GeoPath
