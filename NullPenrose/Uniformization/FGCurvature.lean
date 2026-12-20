module

public import NullPenrose.Uniformization.FGLeviCivita

/-!
# Curvature, divergence and norm on the physical cut

The Ricci tensor is the trace of the commutator of the covariant
derivatives, including the bracket of the noncoordinate projected fields.
The curvature estimate follows by comparison of these derivatives
with the unit round derivatives. The divergence and norm contract the
connection form of the same normalized physical null pair.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix

/-- Round connection acting on a projected coordinate multiplied by a
linear coefficient. -/
lemma round_twice (i j k : J) (z : ℝ) (x : Sph) :
    round i (fun p => -(p.2 k) • dir j p) (cut z x) =
      -(dir i (cut z x) k) • dir j (cut z x) +
        (pt x k * pt x j) • dir i (cut z x) := by
  let p := cut z x
  have hd (l : J) : DifferentiableAt ℝ (fun q => dir j q l) p := by
    change DifferentiableAt ℝ (fun q : X => project q.2 (axis j) l) p
    simp only [project_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    simp [axis]
    fun_prop
  have hc : DifferentiableAt ℝ (fun q : X => q.2 k) p := by fun_prop
  have he : dv i (fun q => -(q.2 k) • dir j q) p =
      -(dir i p k) • dir j p + (-(p.2 k)) • dv i (dir j) p := by
    ext l
    have hf : da i (-(fun q : X => q.2 k)) p = -dir i p k := by
      rw [← da_coord i k p]
      exact congrArg (fun L : X →L[ℝ] ℝ => L (direction i p)) hc.hasFDerivAt.neg.fderiv
    exact (da_mul hc.neg (hd l) i).trans (by rw [hf]; rfl)
  change P p *ᵥ dv i (fun q => -(q.2 k) • dir j q) p = _
  rw [he,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,P_dir,
    show P p *ᵥ dv i (dir j) p = _ from round_dir i j z x,smul_smul]
  simp [p,cut]

namespace Data
variable {A : Data}

/-- Comparison with a round derivative applied to an approximating field. -/
lemma cov_agree (hn : A.IsNull) {v w : Vector}
    (h : ∀ k, Agree 3 (fun p => v p k) (fun p => w p k)) (i j : J) :
    Agree 3 (fun p => A.cov i v p j) (fun p => round i w p j) := by
  have he : Agree 3 (fun p => round i v p j) (fun p => round i w p j) :=
    Agree.sum fun k => (Agree.refl _ (smooth_P j k)).mul ((h k).da i)
  have hc : Flat 3 (fun p => (A.correction i p *ᵥ v p) j) :=
    Flat.sum fun k => (correction_order hn i j k).mul_right (h k).left
  exact (Agree.of_add he.left hc).trans he

lemma cov_dir (hn : A.IsNull) (i j k : J) :
    Agree 3 (fun p => A.cov i (dir j) p k) (fun p => -(p.2 j) * dir i p k) := by
  have h := cov_agree hn (v := dir j) (w := dir j)
    (fun l => Agree.refl _ (smooth_dir j l)) i k
  refine h.trans (Agree.of_eq h.right ((Regular.coord j).neg.mul (smooth_dir i k))
    (forall_sky fun z x => ?_))
  rw [round_dir]
  rfl

lemma cov_twice (hn : A.IsNull) (i j k l : J) :
    Agree 3 (fun p => A.cov i (A.cov j (dir k)) p l)
      (fun p => -(dir i p k) * dir j p l + p.2 k * p.2 j * dir i p l) := by
  have h := cov_agree hn (v := A.cov j (dir k)) (w := fun p => -(p.2 k) • dir j p)
    (cov_dir hn j k) i l
  refine h.trans (Agree.of_eq h.right
    (((smooth_dir i k).neg.mul (smooth_dir j l)).add
      (((Regular.coord k).mul (Regular.coord j)).mul (smooth_dir i l)))
    (forall_sky fun z x => ?_))
  rw [round_twice]
  rfl

/-- Riemann curvature R(eᵢ,eⱼ)eₖ. The last two terms subtract the
derivative along the Lie bracket computed by `frame_bracket`. -/
def curvature (A : Data) (i j k : J) (p : X) : V3 :=
  A.cov i (A.cov j (dir k)) p - A.cov j (A.cov i (dir k)) p -
    (p.2 i • A.cov j (dir k) p - p.2 j • A.cov i (dir k) p)

theorem curvature_order (hn : A.IsNull) (i j k l : J) :
    Agree 3 (fun p => A.curvature i j k p l)
      (fun p => dir j p k * dir i p l - dir i p k * dir j p l) := by
  have h := ((cov_twice hn i j k l).sub (cov_twice hn j i k l)).sub
    (((Agree.refl 3 (Regular.coord i)).mul (cov_dir hn j k l)).sub
      ((Agree.refl 3 (Regular.coord j)).mul (cov_dir hn i k l)))
  exact h.trans (Agree.of_eq h.right
    (((smooth_dir j k).mul (smooth_dir i l)).sub ((smooth_dir i k).mul (smooth_dir j l)))
    (Eventually.of_forall fun p => by ring))

/-- Angular Ricci tensor. -/
def Ric (A : Data) (p : X) : Mat := Matrix.of fun i j =>
  ∑ k, A.curvature k j i p k

lemma ric_order (hn : A.IsNull) (i j : J) :
    Agree 3 (fun p => A.Ric p i j) (fun p => P p i j) := by
  have h := Agree.sum (fun k => curvature_order hn k j i k)
  refine h.trans (Agree.of_eq h.right (smooth_P i j) (forall_sky fun z x => ?_))
  simp only [dir,← P_apply,Finset.sum_sub_distrib,← Finset.mul_sum]
  change P (cut z x) i j * Matrix.trace (P (cut z x)) -
    (P (cut z x) * P (cut z x)) i j = _
  rw [P_trace,P_idem]
  ring

/-- Dimensionless Gaussian curvature L²K_q. -/
def gauss (A : Data) (p : X) : ℝ := p.1 ^ 2 * (contract A.inverse A.Ric p / 2)

/-- The scaling in `gauss` is the physical scalar curvature divided by two. -/
lemma gauss_eq (A : Data) (p : X) : A.gauss p = A.L ^ 2 * (contract A.qInv A.Ric p / 2) := by
  have hL := A.length
  rw [gauss,contract,contract,qInv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  field_simp

theorem gauss_order (hn : A.IsNull) : Agree 4 A.gauss (fun p => p.1 ^ 2) := by
  have h : Agree 2 (contract A.inverse A.Ric) (fun p => Matrix.trace (P p)) :=
    contract_estimate (Q := A.inverse) (B := A.Ric) (B₀ := P) (j := 0)
      (inverse_round hn) (fun i j => Flat.of_regular (ric_order hn i j).left)
      (fun i j => (ric_order hn i j).lower (by decide))
  have ht := h.trans (Agree.of_eq h.right (Regular.const 2) (forall_sky P_trace))
  have hr := (Regular.z.pow 2).mul (h.left.div_const 2)
  exact ⟨hr,Regular.z.pow 2,((Flat.zpow 2).mul (ht.err.div_const 2)).congr
    (hr.sub (Regular.z.pow 2)) (Eventually.of_forall fun p => by unfold gauss; ring)⟩

/-- Compact angular dual of the connection one-form. -/
def dualZ (A : Data) (p : X) : V3 := A.inverse p *ᵥ A.Z p

lemma dualZ_order (hn : A.IsNull) (i : J) : Flat 2 (fun p => A.dualZ p i) :=
  Flat.sum fun j => (Z_order hn j).mul_left (A.smooth_inverse i j)

lemma dualZ_eq (A : Data) : ∀ᶠ p in collar, A.Q p *ᵥ A.dualZ p = A.Z p := by
  filter_upwards [A.Q_unit] with p hp
  rw [dualZ,inverse,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hp,Matrix.one_mulVec]

lemma dualZ_tangent (hn : A.IsNull) : ∀ᶠ p in collar, p.2 ⬝ᵥ A.dualZ p = 0 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.Q_radial,eventually_collar.mp A.dualZ_eq,
    eventually_collar.mp (Z_tangent hn),eventually_collar.mp
      (regular_minus.ne fun x => by rw [minus_at_wall]; norm_num)] with z hr he ht hg
  intro x
  have h := A.Q_move z x (cut z x).2 (A.dualZ (cut z x))
  rw [he x,ht x,hr x,smul_dotProduct,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (hg x))

/-- Dimensionless squared norm L² |Z|²_q. -/
def normSq (A : Data) (p : X) : ℝ := p.1 ^ 2 * (A.Z p ⬝ᵥ A.dualZ p)

theorem normSq_order (hn : A.IsNull) : Flat 6 A.normSq :=
  (Flat.zpow 2).mul (Flat.sum fun i => (Z_order hn i).mul (dualZ_order hn i))

lemma normSq_ge (A : Data) : ∀ᶠ p in collar, 0 ≤ A.normSq p := by
  filter_upwards [A.inverse_positive] with p hp
  unfold normSq dualZ
  refine mul_nonneg (sq_nonneg _) ?_
  by_cases h : A.Z p = 0
  · simp [h]
  exact (hp (A.Z p) h).le

lemma normSq_eq (A : Data) (p : X) :
    A.normSq p = A.L ^ 2 * (A.Z p ⬝ᵥ A.qInv p *ᵥ A.Z p) := by
  have hL := A.length
  rw [normSq,qInv,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,dualZ]
  field_simp

/-- Divergence computed as the angular trace of the covariant derivative. -/
def divergence (A : Data) (Y : Vector) (p : X) : ℝ := ∑ i, A.cov i Y p i

/-- Dimensionless divergence L² div_q Z. -/
def divZ (A : Data) (p : X) : ℝ := p.1 ^ 2 * A.divergence A.dualZ p

theorem divZ_order (hn : A.IsNull) : Flat 4 A.divZ := by
  have h (i : J) : Flat 2 (fun p => A.cov i A.dualZ p i) :=
    (Flat.sum fun j => ((dualZ_order hn j).da i).mul_left (smooth_P i j)).add
      (Flat.sum fun j => (dualZ_order hn j).mul_left (correction_smooth hn i i j))
  exact (Flat.zpow 2).mul (Flat.sum h)

lemma divZ_eq (hn : A.IsNull) :
    ∀ᶠ p in collar, A.divZ p =
      A.L ^ 2 * A.divergence (fun q => A.qInv q *ᵥ A.Z q) p := by
  have hd : ∀ᶠ p in collar, ∀ j,
      DifferentiableAt ℝ (fun q => A.dualZ q j) p :=
    eventually_all.mpr fun j => (dualZ_order hn j).reg.differentiable
  filter_upwards [hd] with p hp
  let m (q : X) := q.1 ^ 2 / A.L ^ 2
  have hm : DifferentiableAt ℝ m p := by unfold m; fun_prop
  have he : (fun q => A.qInv q *ᵥ A.Z q) = fun q => m q • A.dualZ q :=
    funext fun q => Matrix.smul_mulVec _ _ _
  have hL := A.length
  have hg (i : J) : da i m p = 0 := by
    have h : HasDerivAt (fun t : ℝ => m (p + t • direction i p)) 0 0 := by
      simpa [m,direction] using hasDerivAt_const (0:ℝ) (m p)
    exact HasDerivAt.unique (hm.hasFDerivAt.hasLineDerivAt _) h
  have hv (i : J) : dv i (fun q => m q • A.dualZ q) p = m p • dv i A.dualZ p := by
    ext j
    change da i (fun q => m q * A.dualZ q j) p = _
    rw [da_mul hm (hp j),hg,zero_mul,zero_add]
    rfl
  rw [he,divZ,divergence,divergence,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [cov,cov,round,round,hv,Matrix.mulVec_smul,Matrix.mulVec_smul,← smul_add,
      Pi.smul_apply,smul_eq_mul]
    unfold m
    field_simp

end Data

end NullPenrose.Uniformization.FG
end
