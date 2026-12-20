module

public import NullPenrose.Uniformization.BondiMixedDivergence

/-!
# The normal connection on affine levels

For the inverse lapse n and tilted radius r the spatial gradients
satisfy ∂ₛ dr = n d log n. Commutation with the nonaffinity equation
gives ∂ₛ d log n. Applying these formulas to the full affine connection
eliminates derivatives of the nonaffinity in the mixed null equation.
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

variable (O : Observer) (D : Gauge) {s : ℝ} {x : Sph} {u : V3}

def height (U : Fin 2 → V3) (v : V3) (s : ℝ) :=
  diff U (D.tilted O s) v

def drift (U : Fin 2 → V3) (v : V3) (s : ℝ) :=
  diff U (fun y => log (speed O D s y)) v

lemma gradient_height (hs : 0 ≤ s) (hu : u ⬝ᵥ pt x = 0) :
    (D.tilted O s (pt x) • logSlope O D.R s (pt x)) ⬝ᵥ u =
      fderiv ℝ (D.tilted O s) (pt x) u := by
  have ht := tilted_diff O D hs (pt x)
  have hp := (D.tilted_positive O hs (pt x)).ne'
  have hr := ((D.radius_section hs (pt x)).slice hs).differentiableAt (by norm_num)
  have he : logSlope O D.R s (pt x) =
      tgrad (fun y => log (D.tilted O s y)) (pt x) :=
    logSlope_eq O hr (D.radius_positive hs _) (pt_dot_self x)
  rw [smul_dotProduct,he,tgrad_dot_tan hu,(ht.hasFDerivAt.log hp).fderiv,
    smul_apply,smul_eq_mul,smul_eq_mul,mul_inv_cancel_left₀ hp]

lemma gradient_drift (hs : 0 ≤ s) (hu : u ⬝ᵥ pt x = 0) :
    fderiv ℝ (fun v => log (speed O D s v)) (pt x) u =
      -(O.b (pt x) ⬝ᵥ u) - fderiv ℝ (D.logLapse s) (pt x) u := by
  have he : (fun v => log (speed O D s v)) =
      (-(fun v => log (O.f v))) - D.logLapse s := by
    funext y
    rw [speed,Real.log_inv,Gauge.scale,Real.log_mul (O.fpos _).ne'
      ((D.rays y).lapse_positive _).ne',Pi.sub_apply,Pi.neg_apply,Gauge.logLapse]
    ring
  have hf := ((O.f_C1.differentiable one_ne_zero _).hasFDerivAt.log (O.fpos (pt x)).ne')
  have hl := ((D.logLapse_section hs (pt x)).slice hs).differentiableAt (by norm_num)
  rw [he,(hf.neg.sub hl.hasFDerivAt).fderiv]
  simp only [sub_apply,neg_apply,smul_apply,smul_eq_mul,O.df (pt_dot_self x) hu,
    inv_mul_cancel_left₀ (O.fpos _).ne']

variable {U : Fin 2 → V3}

lemma height_derivative (hs : 0 < s) (U : Fin 2 → V3) (y : V3) (j : Fin 2) :
    HasDerivAt (fun r => height O D U y r j)
      (speed O D s y * drift O D U y s j) s := by
  rw [drift,diff,← log_derivative (speed_diff O D hs.le y)
    (inv_ne_zero (D.scale_pos O s y).ne')]
  exact D.tilted_gradient_deriv O hs y (U j)

lemma lapse_piece {S : Expansion} (hs : 0 < s)
    (hcal : D.Calibrated O S) (hκ : ContDiff ℝ 1 S.κ)
    (F : Frame (U 0) (U 1) (pt x)) (j : Fin 2) :
    HasDerivAt (fun t => S.κ (D.tilted O t (pt x),pt x) * height O D U (pt x) t j +
      drift O D U (pt x) t j)
      (-speed O D s (pt x) * fderiv ℝ (fun v => S.κ (D.tilted O s (pt x),v)) (pt x) (U j)) s := by
  let y := pt x
  let r := D.tilted O s y
  have hn := speed_diff O D hs.le y
  have hp : speed O D s y ≠ 0 := inv_ne_zero (D.scale_pos O s y).ne'
  have ht := tilted_diff O D hs.le y
  have hd := hκ.differentiable one_ne_zero (r,y)
  have hb : DifferentiableAt ℝ (fun v => S.κ (D.tilted O s v,v)) y :=
    hd.comp y (f := fun v => (D.tilted O s v,v)) (ht.prodMk differentiableAt_id)
  have hi := D.log_gradient_deriv O S hcal hs (pt_dot_self x) (axis_tangent F j) hκ.contDiffAt
  have hk := (radial_deriv hd).scomp s (D.affine_speed O s y)
  refine ((hk.mul (height_derivative O D hs U y j)).add hi).congr_deriv ?_
  have he := (hn.hasFDerivAt.neg.mul hb.hasFDerivAt).fderiv
  change speed O D s y * rate S.κ (r,y) * height O D U y s j +
      S.κ (r,y) * (speed O D s y * drift O D U y s j) +
      fderiv ℝ ((-speed O D s) * (fun v => S.κ (D.tilted O s v,v))) y (U j) =
    -speed O D s y * fderiv ℝ (fun v => S.κ (r,v)) y (U j)
  rw [he,fderiv_slice hd]
  simp only [Pi.neg_apply,add_apply,smul_apply,smul_eq_mul,neg_apply,fderiv_graph hd ht,gx_dot]
  rw [log_derivative hn hp]
  change speed O D s y * rate S.κ (r,y) * height O D U y s j +
      S.κ (r,y) * (speed O D s y * drift O D U y s j) +
      (-speed O D s y * (rate S.κ (r,y) * height O D U y s j + fderiv ℝ S.κ (r,y) (0,U j)) +
        S.κ (r,y) * -(speed O D s y * drift O D U y s j)) =
    -speed O D s y * fderiv ℝ S.κ (r,y) (0,U j)
  ring

lemma height_shape (S : Expansion) (hs : 0 ≤ s)
    (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 (D.tilted O s (pt x)), Riemannian x (S.A (r,pt x))) (j : Fin 2) :
    let r := D.tilted O s (pt x)
    let d := r • logSlope O D.R s (pt x)
    d ⬝ᵥ S.shape r (pt x) (U j) =
      (height O D U (pt x) s ᵥ* values U (opticalMap S) r (pt x)) j := by
  let r := D.tilted O s (pt x)
  let v := opticalMap S (r,pt x) (U j)
  have ht : v ⬝ᵥ pt x = 0 := opticalMap_tangent ha hm (axis_tangent F j)
  change (r • logSlope O D.R s (pt x)) ⬝ᵥ v = _
  rw [F.dot_eq _ v,ht,mul_zero,add_zero]
  dsimp only [r]
  rw [gradient_height O D hs (axis_tangent F 0),gradient_height O D hs (axis_tangent F 1)]
  conv_rhs => rw [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  rfl

lemma connection_pair (S : Expansion) (hs : 0 ≤ s)
    (F : Frame (U 0) (U 1) (pt x)) (ha : ScaledOrder 1 5 S.A)
    (hm : ∀ᶠ r in 𝓝 (D.tilted O s (pt x)), Riemannian x (S.A (r,pt x))) (j : Fin 2) :
    let r := D.tilted O s (pt x)
    D.connection O S s (pt x) ⬝ᵥ U j =
      S.w (r,pt x) ⬝ᵥ U j +
      (S.κ (r,pt x) * height O D U (pt x) s j + drift O D U (pt x) s j) -
      (height O D U (pt x) s ᵥ* values U (opticalMap S) r (pt x)) j := by
  rw [D.connection_pair O S s (axis_tangent F j)]
  dsimp only
  rw [height_shape O D S hs F ha hm,gradient_height O D hs (axis_tangent F j),
    drift,diff,gradient_drift O D hs (axis_tangent F j),height,diff]
  ring

lemma shape_piece (S : Expansion) (hs : 0 < s) (U : Fin 2 → V3) (x : Sph)
    (ha : ScaledOrder 1 5 S.A) (j : Fin 2) :
    let r := D.tilted O s (pt x)
    let B := values U (opticalMap S) r (pt x)
    let Br := values U (rate (opticalMap S)) r (pt x)
    HasDerivAt (fun t => (height O D U (pt x) t ᵥ*
        values U (opticalMap S) (D.tilted O t (pt x)) (pt x)) j)
      (speed O D s (pt x) *
        ((drift O D U (pt x) s ᵥ* B) j + (height O D U (pt x) s ᵥ* Br) j)) s := by
  have hd := Angular.deriv_block (radial_deriv (opticalMap_diff ha (x := pt x)
    (D.tilted_positive O hs.le (pt x)))) U
  have he (i : Fin 2) := (height_derivative O D hs U (pt x) i).mul
    ((hd i j).comp s (D.affine_speed O s (pt x)))
  dsimp only
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  refine ((he 0).add (he 1)).congr_deriv ?_
  simp only [Function.comp_apply,values,rate,speed,ShearedFit.radial]
  ring

variable {O D} {S : Expansion} {T : Radiation} (h : Rays O D S T)
include h

lemma connection_derivative (hr : RegularFields S T) (hs : 0 < s)
    (F : Frame (U 0) (U 1) (pt x)) (j : Fin 2) :
    let r := D.tilted O s (pt x)
    let B := sourceShape U S r (pt x)
    let Br := sourceRate U S r (pt x)
    HasDerivAt (fun t => D.connection O S t (pt x) ⬝ᵥ U j)
      (speed O D s (pt x) * (rate S.w (r,pt x) ⬝ᵥ U j -
        fderiv ℝ (fun v => S.κ (r,v)) (pt x) (U j) -
        (height O D U (pt x) s ᵥ* Br) j - (drift O D U (pt x) s ᵥ* B) j)) s := by
  have ht := D.tilted_positive O hs.le (pt x)
  have hm := h.metric s hs.le x
  have hd := (radial_deriv (hr.connection.differentiable one_ne_zero
    (D.tilted O s (pt x),pt x))).scomp s (D.affine_speed O s (pt x))
  have he := hasDerivAt_dot hd (hasDerivAt_const s (U j))
  have hl := lapse_piece O D hs h.calibrated hr.nonaffine F j
  dsimp only
  rw [source_shape F h.order ht hm,source_rate F h.order ht hm]
  refine (((he.add hl).sub (shape_piece O D S hs U x h.order j)).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hs] with t ht'
    exact connection_pair O D S ht'.le F h.order (h.metric t ht'.le x) j
  simp only [smul_dotProduct,smul_eq_mul,dotProduct_zero,add_zero,speed,rate,ShearedFit.radial]
  ring

lemma focus_identity (hs : 0 < s) (F : Frame (U 0) (U 1) (pt x)) :
    let r := D.tilted O s (pt x)
    let B := sourceShape U S r (pt x)
    let Br := sourceRate U S r (pt x)
    B.trace * S.κ (r,pt x) - Br.trace - (B*B).trace = 2*T.j (r,pt x) := by
  have ht := D.tilted_positive O hs.le (pt x)
  have hm := h.metric s hs.le x
  dsimp only
  rw [source_trace F h.order ht hm,radial_trace F h.order ht hm,
    source_square F h.order ht hm,h.radial s hs x]
  unfold Expansion.σ rate
  field_simp
  ring

omit h in
lemma mixed_flux (O : Observer) (D : Gauge) (T : Radiation) (hs : 0 ≤ s)
    (F : Frame (U 0) (U 1) (pt x)) (j : Fin 2) :
    let r := D.tilted O s (pt x)
    D.mixedFlux O T s (pt x) ⬝ᵥ U j = speed O D s (pt x) *
      (T.J (r,pt x) ⬝ᵥ U j + 2*T.j (r,pt x) * height O D U (pt x) s j) := by
  have he := gradient_height O D hs (axis_tangent F j)
  rw [smul_dotProduct,smul_eq_mul] at he
  simp only [Gauge.mixedFlux,Matter.mixed,smul_dotProduct,smul_eq_mul,add_dotProduct,
    speed,height,diff,← he]
  ring

omit h in
lemma components (O : Observer) (v : ℝ → V3 → V3) (ω : RN.Angle) (s : ℝ) (j : Fin 2) :
    componentsAt O v ω s j =
      factor O (sourceAt O ω) * (v s (pt (sourceAt O ω)) ⬝ᵥ frameAt O ω j) :=
  congrFun (pushOne_project O v ω s) j

omit h in
lemma mixed_algebra (c n m w wt k dk a l h dh z θ B₂ θ' β j J : ℝ)
    (hw : wt + θ*w = -β + dk + J) (hk : θ*k - θ' - B₂ = 2*j)
    (hm : m = w + (k*a + l) - h) :
    c * (n * (wt - dk - dh - z)) = c * (n * (J + 2*j*a)) -
      n*θ * (c*m) - c*n * (β + dh - θ'*a + z - θ*l + θ*h - B₂*a) := by
  rw [hm,← hk]
  linear_combination c * n * hw

theorem equation (hr : RegularFields S T)
    (hb : ∀ (ω : RN.Angle) (s : ℝ), 0 < s → ∀ i : Fin 2,
      SourceBalance S T (radius O D ω s) (sourceAt O ω) (frameAt O ω) i) :
    MixedEquation O D S T := by
  intro ω t ht i
  have F := frameAt_frame O ω
  have hm := h.metric t ht.le (sourceAt O ω)
  have hp := D.tilted_positive O ht.le (pt (sourceAt O ω))
  have he := connection_pair O D S ht.le F h.order hm i
  dsimp only at he
  rw [← source_shape F h.order hp hm] at he
  have hw := hb ω t ht i
  unfold SourceBalance radius at hw
  rw [← source_trace F h.order hp hm] at hw
  simp_rw [components]
  refine ((connection_derivative h hr ht F i).const_mul _).congr_deriv ?_
  rw [mixed_flux O D T ht.le F,pull_shape h ω ht,Matrix.trace_smul,
    smul_eq_mul,pull_codazzi h ω ht]
  exact mixed_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw (focus_identity h ht F) he

open Luminosity NullPenrose.Potential.Schauder

omit h in
theorem local_mixed {X : Luminosity.Fields} {e : Ex} {a : ℝ} (C : Cut) (O : Observer)
    (Y : Smooth.Orders X) (hs : X.Solves e a) (d : SkyFamily.Differentiated X)
    (ha : ∀ x : Sph, a < C.radius (pt x)) :
    LocalMixed C O Y hs d := by
  have H := rays_of_fields C O Y hs d ha
  apply equation H (SkyFamily.regular Y hs)
  intro ω t ht i
  exact source_balance Y hs (frameAt_frame O ω) H.order
    ((C.covers O (S := Y.expansion hs) d.toOrders.kappa ha).above ht.le _) i

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
