module

public import NullPenrose.Uniformization.BondiRNGeodesic

/-!
# The induced metric of the reconstructed null sheet

At fixed areal radius the connecting fields are orthogonal to the
generator. Their pairings are the Gram entries of the explicit
Jacobi coframe. Restoring affine coordinates adds multiples of
the null generator and does not change these pairings.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

variable {p : V3 → ℝ} (hp : Generates Z p)

def fixedJet (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (r : ℝ) (v : V3) :=
  fderiv ℝ (graph Z p r) (sky ω) v

def screenJet (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) (v : V3) :=
  fderiv ℝ (sheet Z p s) (sky ω) v

def drift (Z : Test θ) (ω : Angle) (s : ℝ) (v : V3) :=
  fderiv ℝ (Z.radius s) (sky ω) v / D θ Z.a (Z.d ω ^ 2) (Z.radius s (sky ω))

include hp

lemma fixedJet_eq (ω : Angle) (hr : Z.a ≤ r) (v : V3) :
    fixedJet Z p ω r v = (fderiv ℝ (retarded Z p r) (sky ω) v, 0,
      fderiv ℝ (direction Z r) (sky ω) v) := by
  have hx : sky ω ⬝ᵥ sky ω = 1 := nVec_dot_self _ _
  have hm : ContDiffAt ℝ 2 (fun y : V3 => (r,y)) (sky ω) := by fun_prop
  have hu : DifferentiableAt ℝ (retarded Z p r) (sky ω) :=
    ((retarded_smooth hx hr hp).comp (sky ω) hm).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ (direction Z r) (sky ω) :=
    ((direction_smooth hx hr).comp (sky ω) hm).differentiableAt (by norm_num)
  have hj := hu.hasFDerivAt.prodMk ((hasFDerivAt_const r (sky ω) (𝕜 := ℝ)).prodMk hv.hasFDerivAt)
  unfold fixedJet graph
  erw [hj.fderiv]
  rfl

lemma screenJet_eq (ω : Angle) (hs : 0 ≤ s) (v : V3) :
    let r := Z.radius s (sky ω)
    screenJet Z p ω s v = fixedJet Z p ω r v + drift Z ω s v • generator Z ω r := by
  let x := sky ω
  let r := Z.radius s x
  let L := fderiv ℝ (Function.uncurry (graph Z p)) (r,x)
  have hx : x ⬝ᵥ x = 1 := nVec_dot_self _ _
  have h := Z.domain ω
  have hg : HasFDerivAt (Function.uncurry (graph Z p)) L (r,x) :=
    ((graph_smooth hp hx (h.ge hs)).differentiableAt (by norm_num)).hasFDerivAt
  have hR : DifferentiableAt ℝ (Z.radius s) x :=
    ((radial_smooth Z hx hs).comp x (show ContDiffAt ℝ 2
      (fun y : V3 => (s,y)) x by fun_prop)).differentiableAt (by norm_num)
  have h₁ : fixedJet Z p ω r v = L (0,v) := by
    have hd := hg.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
    exact DFunLike.congr_fun hd.fderiv v
  have h₂ : screenJet Z p ω s v = L (fderiv ℝ (Z.radius s) x v,v) := by
    have hd := hg.comp (f := fun y => (Z.radius s y,y)) x (hR.hasFDerivAt.prodMk (hasFDerivAt_id x))
    exact DFunLike.congr_fun hd.fderiv v
  have h₃ : generator Z ω r = L (D θ Z.a (Z.y x) r,0) := by
    have hd := hg.comp_hasDerivAt (f := fun t => (Z.radius t x,x)) s ((h.diff_R hs).prodMk (hasDerivAt_const s x))
    exact (generator_eq Z p ω hs).unique hd
  have h₄ : (fderiv ℝ (Z.radius s) x v,v) =
      ((0:ℝ),v) + drift Z ω s v • (D θ Z.a (Z.y x) r,(0:V3)) := by
    have hD : D θ Z.a (Z.y x) r ≠ 0 := (h.D_pos hs).ne'
    simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,smul_eq_mul,zero_add,add_zero,
      drift,Z.d_sq]
    exact Prod.ext (div_mul_cancel₀ _ hD).symm rfl
  dsimp only
  exact h₂.trans (by rw [h₁,h₃,h₄,map_add,map_smul])

omit hp in
lemma drift_eq (Z : Test θ) (ω : Angle) (hs : 0 ≤ s) (j : Fin 2) :
    drift Z ω s (Z.basis ω j) = -lY θ Z.a (Z.d ω ^ 2) s * Z.d ω * Z.H ω 0 j := by
  have h := Z.domain ω
  have hy := ((y_smooth Z).differentiable (by norm_num) (sky ω)).hasFDerivAt
  have hd := (h.diff_y hs).comp_hasFDerivAt (sky ω) hy
  rw [drift,Z.d_sq,H_entry]
  erw [hd.fderiv]
  rw [smul_apply,smul_eq_mul,y_fderiv,adapted,dotProduct_smul,smul_eq_mul]
  unfold lY Test.radius
  field_simp [(h.D_pos hs).ne']

omit hp in
lemma metric_symm (θ : Voltage) (a r : ℝ) (u v : Coordinates) :
    metric θ a r u v = metric θ a r v u := by
  rw [metric,metric,dotProduct_comm]
  ring

omit hp in
lemma metric_shift (θ : Voltage) (a r : ℝ) (u v w : Coordinates) (c : ℝ) :
    metric θ a r u (v + c • w) = metric θ a r u v + c * metric θ a r u w := by
  simp only [metric,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

lemma orthogonal_fixed (ω : Angle) (hr : Z.a ≤ r) {v : V3} (hv : v ⬝ᵥ sky ω = 0) :
    metric θ Z.a r (generator Z ω r) (fixedJet Z p ω r v) = 0 := by
  have h := subcritical Z ω
  have hn := (Z.ha.trans_le hr).ne'
  rw [fixedJet_eq hp ω hr,metric,retarded_parallel hp ω hr hv]
  simp only [generator,mul_zero,sub_zero,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (parallel Z ω r)]
  rw [show r^2 * (Z.d ω / r^2 *
    (fderiv ℝ (direction Z r) (sky ω) v ⬝ᵥ parallel Z ω r)) =
      Z.d ω * (fderiv ℝ (direction Z r) (sky ω) v ⬝ᵥ parallel Z ω r) by field_simp]
  linear_combination -(Z.d ω * (fderiv ℝ (direction Z r) (sky ω) v ⬝ᵥ parallel Z ω r)) *
    conservation h hr

theorem orthogonal (ω : Angle) (hs : 0 ≤ s) {v : V3} (hv : v ⬝ᵥ sky ω = 0) :
    let r := Z.radius s (sky ω)
    metric θ Z.a r (generator Z ω r) (screenJet Z p ω s v) = 0 := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  dsimp only
  rw [screenJet_eq hp ω hs,metric_shift,orthogonal_fixed hp ω hr hv,null Z ω hr]
  ring

omit hp in
lemma g_square {a y : ℝ} (h : Sub θ a y) (hr : a ≤ r) :
    g θ a y r ^ 2 = r^2 - y * f θ a r := by
  rw [g,mul_pow,D_sq h.range (h.range.left.le.trans hr),Q]
  field_simp [(h.ha.trans_le hr).ne']

theorem induced_fixed (ω : Angle) (hr : Z.a ≤ r) (i j : Fin 2) :
    metric θ Z.a r (fixedJet Z p ω r (Z.basis ω i)) (fixedJet Z p ω r (Z.basis ω j)) =
      ((coframe Z ω r)ᵀ * coframe Z ω r) i j := by
  have hx : sky ω ⬝ᵥ sky ω = 1 := nVec_dot_self _ _
  have hi := basis_tangent Z ω i
  have hj := basis_tangent Z ω j
  have hi' := direction_tangent Z hr hx hi
  have hd := (parallel_frame Z ω r).dot_eq
    (fderiv ℝ (direction Z r) (sky ω) (Z.basis ω i))
    (fderiv ℝ (direction Z r) (sky ω) (Z.basis ω j))
  rw [hi',zero_mul,add_zero] at hd
  rw [fixedJet_eq hp ω hr,fixedJet_eq hp ω hr,metric,retarded_parallel hp ω hr hi,
    retarded_parallel hp ω hr hj,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.transpose_apply,Matrix.transpose_apply,
    first_eq Z ω hr,first_eq Z ω hr,second_eq Z ω hr,second_eq Z ω hr]
  dsimp only
  rw [hd]
  linear_combination -(fderiv ℝ (direction Z r) (sky ω) (Z.basis ω i) ⬝ᵥ parallel Z ω r) *
    (fderiv ℝ (direction Z r) (sky ω) (Z.basis ω j) ⬝ᵥ parallel Z ω r) *
    g_square (subcritical Z ω) hr

theorem induced_affine (ω : Angle) (hs : 0 ≤ s) (i j : Fin 2) :
    let r := Z.radius s (sky ω)
    metric θ Z.a r (screenJet Z p ω s (Z.basis ω i)) (screenJet Z p ω s (Z.basis ω j)) =
      ((coframe Z ω r)ᵀ * coframe Z ω r) i j := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  dsimp only
  rw [screenJet_eq hp ω hs (Z.basis ω j),metric_shift,
    metric_symm _ _ _ _ (generator _ _ _),orthogonal hp ω hs (basis_tangent Z ω i),
    mul_zero,add_zero,metric_symm,screenJet_eq hp ω hs (Z.basis ω i),metric_shift,
    metric_symm _ _ _ _ (generator _ _ _),orthogonal_fixed hp ω hr (basis_tangent Z ω j),
    mul_zero,add_zero,metric_symm,induced_fixed hp ω hr]

/-- Identification with the optical null metric on every affine
level of the given complete data. -/
theorem induced (h : Realized S Z) (ω : Angle) (hs : 0 ≤ s) (i j : Fin 2) :
    let F := ((S.X ω).rotated (Z.angle ω)).M s
    metric θ Z.a (Z.radius s (sky ω)) (screenJet Z p ω s (Z.basis ω i))
      (screenJet Z p ω s (Z.basis ω j)) = (Fᵀ * F) i j := by
  rw [h ω s hs]
  exact induced_affine hp ω hs i j

end Exterior

end NullPenrose.ShearedFit.RN
