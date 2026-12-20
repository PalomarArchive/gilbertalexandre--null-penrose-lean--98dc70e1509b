module

public import NullPenrose.Uniformization.BondiMixedFrame
public import NullPenrose.Uniformization.BondiTiltedLapse

/-!
# Metric jets on a moving affine section

We pull back the physical screen metric and its first radial derivative
at the tilted radius. The radial derivative carries the inverse lapse.
The angular derivative therefore has an extra lapse-gradient term.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian

namespace Mixed

def cut (M : Base3 → End3) (r : ℝ) (x : V3) := M (r,x)

def graphAt (M : Base3 → End3) (r : V3 → ℝ) (x : V3) := M (r x,x)

def values (U : Fin 2 → V3) (M : Base3 → End3) (r : ℝ) (x : V3) := block U (M (r,x))

def gradient (U : Fin 2 → V3) (M : Base3 → End3) (r : ℝ) (x : V3) :=
  rawJet U (cut M r) x

def diff (U : Fin 2 → V3) (f : V3 → ℝ) (x : V3) : Plane := fun i => fderiv ℝ f x (U i)

variable {M : Base3 → End3} {r n : V3 → ℝ} {x : V3}

lemma section_diff (hM : ContDiff ℝ 1 M) (hr : DifferentiableAt ℝ r x) :
    DifferentiableAt ℝ (graphAt M r) x :=
  (hM.differentiable one_ne_zero _).comp x (f := fun y => (r y,y))
    (hr.prodMk differentiableAt_id)

lemma section_deriv (hM : ContDiff ℝ 1 M) (hr : DifferentiableAt ℝ r x) (v : V3) :
    fderiv ℝ (graphAt M r) x v =
      fderiv ℝ (cut M (r x)) x v + fderiv ℝ r x v • rate M (r x,x) := by
  have hd := hM.differentiable one_ne_zero (r x,x)
  have he := hd.hasFDerivAt.comp x (f := fun y => (r y,y)) (hr.hasFDerivAt.prodMk (hasFDerivAt_id _))
  change fderiv ℝ (M ∘ fun y => (r y,y)) x v =
    fderiv ℝ (fun y => M (r x,y)) x v + _
  rw [he.fderiv, fderiv_slice hd]
  change fderiv ℝ M (r x,x) (fderiv ℝ r x v,v) = _
  rw [show (fderiv ℝ r x v,v) =
    ((0,v) : Base3) + fderiv ℝ r x v • ((1,0) : Base3) by ext <;> simp]
  rw [map_add,map_smul]
  rfl

lemma graph_gradient (hM : ContDiff ℝ 1 M) (hr : DifferentiableAt ℝ r x)
    (U : Fin 2 → V3) (C : Momentum.Jet) (i : Fin 2) :
    rawJet U (graphAt M r) x i + (C i)ᵀ * block U (graphAt M r x) +
      block U (graphAt M r x) * C i =
    metricGradient (values U M (r x) x) (values U (rate M) (r x) x)
      (gradient U M (r x) x) C (diff U r x) i := by
  rw [rawJet,section_deriv hM hr,block_add,block_smul]
  rfl

lemma log_derivative (hn : DifferentiableAt ℝ n x) (hp : n x ≠ 0) (v : V3) :
    fderiv ℝ n x v = n x * fderiv ℝ (fun y => log (n y)) x v := by
  rw [(hn.hasFDerivAt.log hp).fderiv,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hp]

lemma scaled_gradient (hM : ContDiff ℝ 1 M) (hr : DifferentiableAt ℝ r x)
    (hn : DifferentiableAt ℝ n x) (hp : n x ≠ 0)
    (U : Fin 2 → V3) (C : Momentum.Jet) (i : Fin 2) :
    rawJet U (n • graphAt M r) x i + (C i)ᵀ * block U ((n • graphAt M r) x) +
      block U ((n • graphAt M r) x) * C i =
    n x • velocityGradient (values U M (r x) x) (values U (rate M) (r x) x)
      (gradient U M (r x) x) C (diff U r x) (diff U (fun v => log (n v)) x) i := by
  rw [velocityGradient,← graph_gradient hM hr]
  rw [show (n • graphAt M r) x = n x • graphAt M r x from rfl]
  simp only [rawJet,fderiv_smul hn (section_diff hM hr),add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,block_add,block_smul,
    Matrix.mul_smul,Matrix.smul_mul,values,diff]
  rw [log_derivative hn hp]
  unfold graphAt
  module

def screen (S : Expansion) (z : Base3) := z.1^2 • angular z.2 (S.A z)

variable {S : Expansion} {p : Sph} {t : ℝ}

lemma screen_smooth (ha : ScaledOrder 1 5 S.A) : ContDiff ℝ 2 (screen S) :=
  (contDiff_fst.pow 2).smul (((projection (k := 2)).comp contDiff_snd).add
    (ha.order.smooth.of_le (by norm_num)))

lemma screen_rate (ha : ScaledOrder 1 5 S.A) (t : ℝ) (v : V3) :
    rate (screen S) (t,v) =
      (2*t) • angular v (S.A (t,v)) + t^2 • rate S.A (t,v) := by
  have hr := radial_deriv ((screen_smooth ha).differentiable (by norm_num) (t,v))
  have hd := ((hasDerivAt_id' t).pow 2).smul
    ((radial_deriv (ha.diff (t,v))).const_add (CK.project v))
  have he := hr.unique hd
  simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,angular,
    add_comm,ShearedFit.radial,rate] using he

lemma split_screen (h : Riemannian p (S.A (t,pt p))) :
    Angular.Split (pt p) (screen S (t,pt p)) := by
  constructor
  · intro v _
    rw [screen,smul_apply,smul_dotProduct,h.symmetric,h.tangent,smul_zero]
  · intro v _
    rw [screen,smul_apply,smul_dotProduct,h.tangent,smul_zero]

lemma split_velocity (ha : ScaledOrder 1 5 S.A)
    (h : ∀ᶠ u in 𝓝 t, Riemannian p (S.A (u,pt p))) (c : ℝ) :
    Angular.Split (pt p) (c • rate (screen S) (t,pt p)) := by
  have hh := h.self_of_nhds
  rw [screen_rate ha]
  constructor
  · intro v _
    simp only [smul_apply,add_apply,smul_dotProduct,
      hh.symmetric (pt p),hh.tangent,rate_normal ha h,smul_zero,add_zero]
  · intro v _
    simp only [smul_apply,add_apply,add_dotProduct,smul_dotProduct,hh.tangent,
      rate_tangent ha h,smul_zero,add_zero]

variable (O : Observer) (D : Gauge) (S : Expansion) {s : ℝ}

def speed (s : ℝ) (v : V3) := (D.scale O s v)⁻¹

lemma screen_pairing (hs : 0 ≤ s) :
    Pairing O (cut (intrinsic O D S) s) (graphAt (screen S) (D.tilted O s)) := by
  intro x v w
  rw [cut,intrinsic_eq O D S hs,O.xy (pt_dot_self x),smul_apply,smul_dotProduct,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    O.dual_action (pt_dot_self x),O.orthogonal (pt_dot_self x),smul_eq_mul]
  rfl

variable {O D S} {T : Radiation} (h : Rays O D S T)
include h

lemma velocity_pairing (hs : 0 < s) :
    Pairing O (cut (intrinsicRate O D S) s)
      (speed O D s • graphAt (rate (screen S)) (D.tilted O s)) := by
  intro x v w
  have h₁ := radial_deriv (h.intrinsic_smooth.differentiable (by norm_num) (s,O.y (pt x)))
  have ha := hasDerivAt_dot (h₁.clm_apply (hasDerivAt_const s (O.U (pt x) v)))
    (hasDerivAt_const s (O.U (pt x) w))
  have h₂ := (D.affine_speed O s (pt x)).prodMk (hasDerivAt_const s (pt x))
  have h₃ := ((screen_smooth h.order).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    s h₂
  have hb := (hasDerivAt_dot (h₃.clm_apply (hasDerivAt_const s v))
    (hasDerivAt_const s w)).const_mul (O.f (pt x) ^ 2)
  have he := ha.unique (hb.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact screen_pairing O D S ht.le x v w))
  have hu : ((D.scale O s (pt x))⁻¹,(0 : V3)) =
      speed O D s (pt x) • ((1,0) : Base3) := by
    ext <;> simp [speed]
  simp only [Function.comp_apply,map_zero,dotProduct_zero,add_zero,hu,map_smul,
    smul_apply] at he
  exact he

omit h in
lemma speed_diff (O : Observer) (D : Gauge) (hs : 0 ≤ s) (v : V3) :
    DifferentiableAt ℝ (speed O D s) v :=
  (((D.scale_section O hs v).slice hs).differentiableAt (by norm_num)).inv
    (D.scale_pos O s v).ne'

omit h in
lemma tilted_diff (O : Observer) (D : Gauge) (hs : 0 ≤ s) (v : V3) :
    DifferentiableAt ℝ (D.tilted O s) v :=
  ((D.tilted_section O hs v).slice hs).differentiableAt (by norm_num)

variable (ω : RN.Angle)

omit h in
lemma metric_value (O : Observer) (D : Gauge) (S : Expansion) (hs : 0 ≤ s) :
    skyBlock (intrinsic O D S) ω s =
      (factor O (sourceAt O ω)) ^ 2 •
        values (frameAt O ω) (screen S) (radius O D ω s) (pt (sourceAt O ω)) :=
  Pairing.sky_block ω (M := intrinsic O D S) (screen_pairing O D S hs)

lemma velocity_value (hs : 0 < s) :
    let x := pt (sourceAt O ω)
    skyBlock (intrinsicRate O D S) ω s =
      (factor O (sourceAt O ω) ^ 2 * speed O D s x) •
        values (frameAt O ω) (rate (screen S)) (radius O D ω s) x := by
  dsimp only
  rw [Pairing.sky_block ω (M := intrinsicRate O D S) (velocity_pairing h hs),← smul_smul]
  exact congrArg ((factor O (sourceAt O ω))^2 • ·) (block_smul _ _ _)

lemma metric_gradient (hs : 0 ≤ s) :
    let x := pt (sourceAt O ω)
    let U := frameAt O ω
    let t := radius O D ω s
    angularJet (intrinsic O D S) ω s = fun i =>
      (factor O (sourceAt O ω)) ^ 3 • metricGradient (values U (screen S) t x)
        (values U (rate (screen S)) t x) (gradient U (screen S) t x)
          (change O U x) (diff U (D.tilted O s) x) i := by
  have ht := tilted_diff O D hs (pt (sourceAt O ω))
  have hM := (screen_smooth h.order).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have he := Pairing.sky_jet ω (M := intrinsic O D S) (s := s)
    (screen_pairing O D S hs) (h.intrinsic_smooth.of_le (by norm_num))
    (section_diff hM ht) (split_screen (h.normalized hs _))
  dsimp only at he ⊢
  simp_rw [he,graph_gradient hM ht]
  rfl

lemma velocity_gradient (hs : 0 < s) :
    let x := pt (sourceAt O ω)
    let U := frameAt O ω
    let t := radius O D ω s
    angularJet (intrinsicRate O D S) ω s = fun i =>
      (factor O (sourceAt O ω) ^ 3 * speed O D s x) •
        velocityGradient (values U (rate (screen S)) t x)
          (values U (rate (rate (screen S))) t x) (gradient U (rate (screen S)) t x)
          (change O U x) (diff U (D.tilted O s) x)
            (diff U (fun v => log (speed O D s v)) x) i := by
  have ht := tilted_diff O D hs.le (pt (sourceAt O ω))
  have hn := speed_diff O D hs.le (pt (sourceAt O ω))
  have hM : ContDiff ℝ 1 (rate (screen S)) := radial_C1 (screen_smooth h.order)
  have he := Pairing.sky_jet ω (M := intrinsicRate O D S) (s := s)
    (velocity_pairing h hs) (radial_C1 h.intrinsic_smooth)
    (hn.smul (section_diff hM ht)) (split_velocity h.order (h.metric s hs.le _) _)
  have hp : speed O D s (pt (sourceAt O ω)) ≠ 0 := inv_ne_zero (D.scale_pos O s _).ne'
  dsimp only at he ⊢
  simp_rw [he,scaled_gradient hM ht hn hp,smul_smul]
  rfl

omit h in
lemma screen_det {U : Fin 2 → V3} (F : Frame (U 0) (U 1) (pt p))
    (hm : Riemannian p (S.A (t,pt p))) (ht : 0 < t) :
    (values U (screen S) t (pt p)).det ≠ 0 := by
  rw [values,screen,block_smul,Matrix.det_smul,hm.block_det F]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht.ne')) one_ne_zero

omit h in
lemma screen_symm (U : Fin 2 → V3) (hm : Riemannian p (S.A (t,pt p))) :
    (values U (screen S) t (pt p))ᵀ = values U (screen S) t (pt p) := by
  ext i j
  simp only [values,screen,Matrix.transpose_apply,smul_apply,smul_dotProduct,block,
    Matrix.of_apply]
  rw [hm.symmetric]

omit h in
lemma velocity_symm (U : Fin 2 → V3) (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ u in 𝓝 t, Riemannian p (S.A (u,pt p))) :
    (values U (rate (screen S)) t (pt p))ᵀ = values U (rate (screen S)) t (pt p) := by
  have ht := Angular.deriv_block
    (radial_deriv ((screen_smooth ha).differentiable (by norm_num) (t,pt p))) U
  ext i j
  apply (ht j i).unique
  refine (ht i j).congr_of_eventuallyEq ?_
  filter_upwards [hm] with u hu
  exact congrArg (fun M : M2 => M i j) (screen_symm U hu)

def sourceShape (U : Fin 2 → V3) (S : Expansion) (t : ℝ) (x : V3) :=
  metricShape (values U (screen S) t x) (values U (rate (screen S)) t x)

def sourceRate (U : Fin 2 → V3) (S : Expansion) (t : ℝ) (x : V3) :=
  radialShape (values U (screen S) t x) (values U (rate (screen S)) t x)
    (values U (rate (rate (screen S))) t x)

def sourceGradient (U : Fin 2 → V3) (S : Expansion) (t : ℝ) (x : V3) :=
  shapeJet (values U (screen S) t x) (values U (rate (screen S)) t x)
    (gradient U (screen S) t x) (gradient U (rate (screen S)) t x)

def christoffel (U : Fin 2 → V3) (S : Expansion) (t : ℝ) (x : V3) :=
  leviCivita (values U (screen S) t x) (gradient U (screen S) t x)

def sourceCodazzi (U : Fin 2 → V3) (S : Expansion) (t : ℝ) (x : V3) :=
  codazzi (sourceShape U S t x) (sourceGradient U S t x) (christoffel U S t x)

lemma pull_shape (hs : 0 < s) :
    let x := pt (sourceAt O ω)
    shape O D S ω s = speed O D s x • sourceShape (frameAt O ω) S (radius O D ω s) x := by
  dsimp only
  rw [shape,metric_value ω O D S hs.le,velocity_value h ω hs]
  exact shape_transform (screen_det (frameAt_frame O ω) (h.normalized hs.le _)
    (radius_pos O D ω hs.le)) (factor_positive O _).ne' _ _

theorem pull_codazzi (hs : 0 < s) (j : Fin 2) :
    let x := pt (sourceAt O ω)
    let U := frameAt O ω
    let t := radius O D ω s
    let a := diff U (D.tilted O s) x
    let l := diff U (fun v => log (speed O D s v)) x
    let B := sourceShape U S t x
    let Br := sourceRate U S t x
    divergenceShape O D S ω s j =
      factor O (sourceAt O ω) * speed O D s x * (sourceCodazzi U S t x j +
        (a ᵥ* Br) j - Br.trace * a j + (l ᵥ* B) j - B.trace * l j +
        B.trace * (a ᵥ* B) j - (B*B).trace * a j) := by
  dsimp only [divergenceShape]
  rw [metric_value ω O D S hs.le,velocity_value h ω hs,
    metric_gradient h ω hs.le,velocity_gradient h ω hs]
  have hg := screen_det (frameAt_frame O ω) (h.normalized hs.le _) (radius_pos O D ω hs.le)
  exact transformation hg (screen_symm _ (h.normalized hs.le _))
    (velocity_symm _ h.order (h.metric s hs.le _)) (factor_positive O _).ne' _ _ _ _
    (change_symm _ _ _) _ _ _

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
