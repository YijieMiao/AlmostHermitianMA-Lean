module

public import MAKH.FlatMetric
public import MAKH.WedgePower

@[expose] public section

/-! Actual exterior powers of the two-form computed by differentiating the
potential on the flat product. The trace uses the complex normalization. -/

noncomputable section
open ExteriorAlgebra Set
open scoped Manifold ContDiff

namespace MAKH.Flat

variable {n : ℕ}

def eX (i : Fin n) : Cover n := Pi.single i axisX
def eY (i : Fin n) : Cover n := Pi.single i axisY

def omega (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) : ℝ :=
  background X Y + Chart.complexHessian (fun _ => complexJ n) (inChart u p) 0 X Y

def exterior (A : Cover n → Cover n → ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (Cover n)) :=
  ∑ i, ∑ j, (A (eX i) (eY j) • (ι ℝ (torusDx i) * ι ℝ (torusDy j)) +
    (A (eX i) (eX j) / 2) • (ι ℝ (torusDx i) * ι ℝ (torusDx j)) +
    (A (eY i) (eY j) / 2) • (ι ℝ (torusDy i) * ι ℝ (torusDy j)))

def trace (A : Cover n → Cover n → ℝ) : ℝ := ∑ i, A (eX i) (eY i) / 2

theorem pair_xy (a : Fin n → ℝ) (i j : Fin n) :
    torusPair a (eX i) (eY j) = if i = j then 2 * a i else 0 := by
  rw [torusPair,Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [eX,eY,Pi.single_apply,h,axisX,axisY]
  · intro k _ hk
    simp [eX, hk]
  · simp

theorem pair_xx (a : Fin n → ℝ) (i j : Fin n) : torusPair a (eX i) (eX j) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = i <;> by_cases g : k = j <;> simp [eX,Pi.single_apply,h,g,axisX] <;>
    subst_vars <;> simp_all

theorem pair_yy (a : Fin n → ℝ) (i j : Fin n) : torusPair a (eY i) (eY j) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = i <;> by_cases g : k = j <;> simp [eY,Pi.single_apply,h,g,axisY] <;>
    subst_vars <;> simp_all

theorem exterior_pair (a : Fin n → ℝ) :
    exterior (torusPair a) = torusForm a := by
  simp [exterior,pair_xy,pair_xx,pair_yy,torusForm,frameForm,ite_smul]

theorem trace_rank (i : Fin n) (B : ℝ) :
    trace (torusPair (relativeEntries i B)) = (n : ℝ) + B := by
  have h (j : Fin n) : relativeEntries i B j = 1 + if j = i then B else 0 := by
    split <;> simp_all [relativeEntries]
  simp only [trace, pair_xy,ite_true, h]
  simp [mul_div_cancel_left₀,Finset.sum_add_distrib]

theorem rank_bounds (i : Fin n) {B : ℝ} (hB : |B| ≤ 1/2) (X : Cover n) :
    (1/2:ℝ) * background X (complexJ n X) ≤ torusPair (relativeEntries i B) X (complexJ n X) ∧
    torusPair (relativeEntries i B) X (complexJ n X) ≤ (3/2:ℝ) * background X (complexJ n X) := by
  have h (j : Fin n) : 1/2 ≤ relativeEntries i B j ∧ relativeEntries i B j ≤ 3/2 := by
    unfold relativeEntries
    split <;> constructor <;> linarith [abs_le.mp hB]
  have w (j : Fin n) : 0 ≤ (X j).1 * (complexJ n X j).2 - (X j).2 * (complexJ n X j).1 := by
    rw [complexJ_apply]; nlinarith [sq_nonneg (X j).1, sq_nonneg (X j).2]
  unfold background torusPair
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro j _ <;> rw [← mul_assoc] <;>
    exact mul_le_mul_of_nonneg_right (by linarith [h j]) (w j)

def singleLift (i : Fin n) (u : Two → ℝ) (p : Torus n) := u (p i)

theorem single_smooth {u : Two → ℝ} (hu : ContDiff ℝ ∞ (lift2 u)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (singleLift i u) :=
  (smooth_cover _).mpr (hu.comp (component i).contDiff)

theorem single_range (i : Fin n) (u : Two → ℝ) :
    range (singleLift i u) = range u := by
  ext a
  exact ⟨fun ⟨p,hp⟩ => ⟨p i,hp⟩,fun ⟨z,hz⟩ => ⟨fun _ => z,hz⟩⟩

theorem single_chart (i : Fin n) (u : Two → ℝ) (p : Torus n) {z : Plane}
    (hz : wrap z = p i) :
    inChart (singleLift i u) p = fun v => lift2 u (z + component i v) := by
  funext v
  simp only [inChart,singleLift,Pi.add_apply,project,lift2,Function.comp_apply,wrap_add,hz]
  rfl

theorem omega_single {u : Two → ℝ} (hu : ContDiff ℝ ∞ (lift2 u)) (i : Fin n)
    (p : Torus n) {z : Plane} (hz : wrap z = p i) :
    omega (singleLift i u) p = torusPair (relativeEntries i (planeB (lift2 u) z)) := by
  funext X Y
  rw [omega,single_chart i u p hz]
  exact form_single (hu.of_le (by simp)) i z X Y

def density (i : Fin n) (u : Two → ℝ) (p : Torus n) :=
  Real.log (1 + planeB (lift2 u) (rep2 (p i)))

theorem density_at {u : Two → ℝ} (hu : ContDiff ℝ ∞ (lift2 u)) (i : Fin n)
    (p : Torus n) {z : Plane} (hz : wrap z = p i) :
    density i u p = Real.log (1 + planeB (lift2 u) z) := by
  have h := congrArg trace ((omega_single hu i p (wrap_rep2 _)).symm.trans
    (omega_single hu i p hz))
  rw [trace_rank,trace_rank] at h
  rw [density, add_left_cancel h]

theorem density_smooth {u : Two → ℝ} (hu : ContDiff ℝ ∞ (lift2 u))
    (hb : ∀ z, |planeB (lift2 u) z| ≤ 1/2) (i : Fin n) :
    ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (density i u) := by
  rw [smooth_cover]
  have he : density i u ∘ project =
      fun v => Real.log (1 + planeB (lift2 u) (component i v)) :=
    funext fun v => density_at hu i _ (z := v i) rfl
  rw [he]
  exact (contDiff_const.add ((planeB_smooth hu).comp (component i).contDiff)).log
    (fun v => by dsimp; linarith [(abs_le.mp (hb (component i v))).1])

end MAKH.Flat
