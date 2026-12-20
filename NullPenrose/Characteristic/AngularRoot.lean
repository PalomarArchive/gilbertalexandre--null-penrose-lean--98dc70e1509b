module

public import NullPenrose.Characteristic.AngularPencil

/-!
# Lifting a positive angular metric to a finite sheet

The polynomial interpolation agrees with the supplied metric at the
initial level even away from the sphere. Positivity and symmetry are
only required on the tangent planes.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Surface

def localBlock (q : V3 → Endo) (ω : ℝ × ℝ) := block (axes ω) (q (nVec ω.1 ω.2))

structure Root (q : V3 → Endo) where
  regular : ContDiff ℝ 4 q
  E : V3 → Endo
  smooth : ContDiff ℝ 4 E
  symmetric : ∀ ω, (localBlock E ω)ᵀ = localBlock E ω
  det_pos : ∀ ω, 0 < (localBlock E ω).det
  tr_pos : ∀ ω, 0 < Matrix.trace (localBlock E ω)
  gram : ∀ ω, (localBlock E ω)ᵀ * localBlock E ω = localBlock q ω

variable {q : V3 → Endo}

theorem Positive.root (h : Positive q) : Nonempty (Root q) := by
  obtain ⟨r,hr,hrp,hrd⟩ := h.exists_volume
  obtain ⟨k,hk,hkp,hkd⟩ := h.exists_scale hr hrp
  let E (x : V3) := (1/k x) • tangentPart x (q x + r x • ContinuousLinearMap.id ℝ V3)
  have he : ContDiff ℝ 4 E := (contDiff_const.div hk (fun x => (hkp x).ne')).smul
    (smooth_tangentPart contDiff_id (h.smooth.add (hr.smul contDiff_const)))
  have hb (ω : ℝ × ℝ) :
      localBlock E ω = rootMatrix (localBlock q ω) (r (nVec ω.1 ω.2)) (k (nVec ω.1 ω.2)) := by
    dsimp only [localBlock,E]
    rw [block_smul, block_tangentPart (axes_frame ω), block_add,
      block_smul, block_identity (axes_frame ω)]
    rfl
  have hd (ω : ℝ × ℝ) : r (nVec ω.1 ω.2)^2 = (localBlock q ω).det :=
    (hrd _ (nVec_dot_self _ _)).trans (det_block (axes_frame ω) _)
  have hs (ω : ℝ × ℝ) : k (nVec ω.1 ω.2)^2 =
      Matrix.trace (localBlock q ω) + 2 * r (nVec ω.1 ω.2) := by
    rw [hkd _ (nVec_dot_self _ _), tr_block (axes_frame ω)]
    rfl
  have hsym (ω : ℝ × ℝ) : (localBlock q ω)ᵀ = localBlock q ω := h.symmetric ω
  refine ⟨h.smooth,E,he,?_,?_,?_,?_⟩
  · intro ω
    simp [hb,rootMatrix,hsym]
  · intro ω
    rw [hb,root_det (hd ω) (hs ω) (hkp _)]
    exact hrp _
  · intro ω
    have ht : 0 < Matrix.trace (localBlock q ω) := h.tr_pos ω
    rw [hb,rootMatrix,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul]
    simp only [smul_eq_mul,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
    have h₁ := hkp (nVec ω.1 ω.2)
    have h₂ := hrp (nVec ω.1 ω.2)
    positivity
  · intro ω
    rw [hb]
    exact root_square (hsym ω) (hd ω) (hs ω) (hkp _)

namespace Root

variable (A : Root q)

def radius (x : V3) := 1 + Screen.tr x (A.E x) / 2

def path (z : Base) :=
  (1 - z.1)^2 • q z.2 + (2*z.1*(1-z.1)*A.radius z.2) • A.E z.2 +
    (z.1*A.radius z.2)^2 • ContinuousLinearMap.id ℝ V3

lemma radius_C4 : ContDiff ℝ 4 A.radius :=
  contDiff_const.add ((Screen.tr_smooth contDiff_id A.smooth).div_const 2)

lemma path_C4 : ContDiff ℝ 4 A.path := by
  have hr := A.radius_C4.comp (contDiff_snd (E := ℝ))
  exact ((((contDiff_const.sub contDiff_fst).pow 2).smul (A.regular.comp contDiff_snd)).add
    ((((contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)).mul hr).smul
      (A.smooth.comp contDiff_snd))).add (((contDiff_fst.mul hr).pow 2).smul contDiff_const)

lemma initial (x : V3) : A.path (0,x) = q x := by simp [path]

variable (ω : ℝ × ℝ)

lemma radius_eq :
    A.radius (nVec ω.1 ω.2) = 1 + Matrix.trace (localBlock A.E ω) / 2 := by
  rw [radius, tr_block (axes_frame ω)]
  rfl

lemma radius_pos : 0 < A.radius (nVec ω.1 ω.2) := by
  rw [A.radius_eq ω]
  have ht := A.tr_pos ω
  positivity

def M (s : ℝ) := Segment.frame (localBlock A.E ω) (A.radius (nVec ω.1 ω.2)) s
def V := Segment.velocity (localBlock A.E ω) (A.radius (nVec ω.1 ω.2))

lemma orientation {s : ℝ} (hs : s ∈ Icc 0 1) : 0 < (A.M ω s).det :=
  Segment.det_pos (A.det_pos ω) (A.tr_pos ω) (A.radius_pos ω) hs

lemma block_path (s : ℝ) :
    skyBlock A.path ω s = (A.M ω s)ᵀ * A.M ω s := by
  rw [M, Segment.metric _ _ _ (A.symmetric ω), A.gram ω, skyBlock, path, block_add,
    block_add, block_smul, block_smul, block_smul, block_identity (axes_frame ω)]
  rfl

lemma block_rate (s : ℝ) :
    skyBlock (radial A.path) ω s = metricRate (A.M ω s) (A.V ω) :=
  (skyBlock_deriv (A.path_C4.of_le (by norm_num)) ω s).unique
    ((Segment.rate _ _ s).congr (fun t => (A.block_path ω t).symm))

lemma block_acceleration (s : ℝ) :
    skyBlock (radial (radial A.path)) ω s = metricAcceleration (A.M ω s) (A.V ω) 0 :=
  (skyBlock_deriv ((radial_smooth (k := 3) A.path_C4).of_le (by norm_num)) ω s).unique
    ((Segment.acceleration _ _ s).congr (fun t => (A.block_rate ω t).symm))

def screen : ScreenMetric where
  T := fun _ => 1
  R := A.radius
  q := A.path
  time := contDiff_const
  size := A.radius_C4.of_le (by norm_num)
  smooth := A.path_C4
  hT := fun _ _ => zero_lt_one
  hR x hx := by
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact A.radius_pos (θ,φ)
  symmetric ω s _ := by rw [A.block_path, Matrix.transpose_mul,Matrix.transpose_transpose]
  det_pos ω s hs := by
    rw [A.block_path, Matrix.det_mul, Matrix.det_transpose]
    exact mul_pos (A.orientation ω hs) (A.orientation ω hs)
  tr_pos ω s hs := by
    rw [A.block_path]
    exact Segment.trace_pos (A.orientation ω hs)
  graph ω := by
    rw [A.block_path, M, Segment.terminal, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul,smul_smul,pow_two]
  normalized ω := by
    rw [A.block_rate]
    exact Segment.normalized (A.radius_eq ω)

lemma convergence : A.screen.NullConvergence := by
  intro ω s hs
  change 0 ≤ metricFocus (skyBlock A.path ω s) (skyBlock (radial A.path) ω s)
    (skyBlock (radial (radial A.path)) ω s)
  rw [A.block_path, A.block_rate, A.block_acceleration]
  exact (Segment.null (A.symmetric ω) (A.orientation ω hs)).symm.le

end Root

/-- The angular Cartan formula equals the usual Brioschi curvature of
every C⁴ positive two-metric, computed in any orthonormal chart basis.
There is no hypothesis about an ambient cone or a radial derivative. -/
theorem Positive.brioschi (h : Positive q) {θ φ : ℝ} {a b : V3}
    (F : Pair q (nVec θ φ) a b) : K q θ φ = gauss q (nVec θ φ) a b := by
  obtain ⟨A⟩ := h.root
  have he : (fun x => A.screen.q (0,x)) = q := funext A.initial
  have hs : (0:ℝ) ∈ Icc 0 (A.screen.T (nVec θ φ)) := ⟨le_rfl,zero_le_one⟩
  have hf : Pair (fun y => A.screen.q (0,y)) (nVec θ φ) a b := he.symm ▸ F
  have hh := (cartan A.screen hs).trans (level A.screen A.convergence hs hf).symm
  rwa [he] at hh

theorem Positive.exists_pair (h : Positive q) (θ φ : ℝ) :
    ∃ a b, Pair q (nVec θ φ) a b ∧ K q θ φ = gauss q (nVec θ φ) a b := by
  obtain ⟨A⟩ := h.root
  let C := productChart A.screen
  let z := ((0:ℝ),nVec θ φ)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,le_rfl,zero_le_one⟩
  let U := C.I z
  have ht := (C.I_plane (z := z) hz.1).tangent
  have he (u v : V3) (hu : u ⬝ᵥ z.2 = 0) (hv : v ⬝ᵥ z.2 = 0) :
      q z.2 (U v) ⬝ᵥ U u = u ⬝ᵥ v := by
    have hh := C.orthogonal hz hu hv
    rw [C.origin _ hz] at hh
    change -(0 * (0:ℝ) + 0 * 0) + tangentPart z.2 (A.path (0,z.2)) (U v) ⬝ᵥ U u = _ at hh
    rw [A.initial, tangentPart_apply, Screen.proj_eq (ht _), tproj_dot_tan (ht _)] at hh
    simpa only [zero_mul,zero_add,neg_zero] using hh
  have F := frameS θ φ
  have hp : Pair q (nVec θ φ) (U (eθ θ φ)) (U (eφ θ φ)) :=
    ⟨ht _,ht _,(he _ _ F.hux F.hux).trans F.hu,
      (he _ _ F.hvx F.hvx).trans F.hv,(he _ _ F.hux F.hvx).trans F.huv⟩
  exact ⟨_,_,hp,h.brioschi hp⟩

end Surface

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
