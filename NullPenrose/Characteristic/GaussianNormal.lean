module

public import NullPenrose.Characteristic.GaussianOptics

/-!
# Differentiating the lower Koszul symbols

Project all test vectors along the sphere. The derivative of the metric's
radial kernel supplies the normal correction. The product curvature then
accounts for both angular correction terms in the four-index formula.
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

namespace Raw

variable (M : Raw)

lemma d_normal {y : Event} (hx : y.2.2 ∈ S2) {b : Event} (hb : Tan y.2.2 b) (e : Event) :
    M.d y b (horizontal y.2.2) e = - M.g y (horizontal b.2.2) e := by
  obtain ⟨γ,hγ,hγ',hγx⟩ := Collar.sphere_curve hx hb
  let c (t : ℝ) : Event := (y.1 + t*b.1,y.2.1 + t*b.2.1,γ t)
  have h0 : c 0 = y := by simp [c,hγ]
  have hh (s t : ℝ) : HasDerivAt (fun u => s + u*t) t 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const t).const_add s).congr_deriv (one_mul _)
  have hc : HasDerivAt c b 0 := (hh _ _).prodMk ((hh _ _).prodMk hγ')
  have hg := (M.smooth.differentiable (by norm_num) y).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hc h0.symm
  have hn : HasDerivAt (fun t => horizontal (γ t)) (horizontal b.2.2) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hγ')
  have hd := (hg.clm_apply hn).clm_apply (hasDerivAt_const (0:ℝ) e)
  have h := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => M.normal (c t) (hγx t) e))
  rw [Function.comp_apply, h0, hγ, add_apply, map_zero, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

def projected (b c e : Event) (z : Base) :=
  M.d (atH z) (field b z) (field c z) (field e z)

def symbol (b c e : Event) (z : Base) :=
  M.K (atH z) (field b z) (field c z) (field e z)

lemma projected_C1 (b c e : Event) : ContDiff ℝ 1 (M.projected b c e) :=
  (((M.smooth_d.comp atH_smooth).clm_apply (field_C1 b)).clm_apply (field_C1 c)).clm_apply
    (field_C1 e)

lemma symbol_C1 (b c e : Event) : ContDiff ℝ 1 (M.symbol b c e) :=
  (((M.projected_C1 b c e).add (M.projected_C1 c b e)).sub (M.projected_C1 e b c)).div_const 2

lemma projected_diff (z : Base) (a : Event) {b c e : Event}
    (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e) (ha₀ : a.2.1 = 0) :
    fderiv ℝ (M.projected b c e) z (foot a) =
      M.G (atH z) a b c e - inner a c * M.d (atH z) b (horizontal z.2) e -
        inner a e * M.d (atH z) b c (horizontal z.2) := by
  have hd := along (M.smooth_d.comp atH_smooth) z (foot a)
  rw [horizon_diff M.smooth_d, atH_foot ha₀] at hd
  have hh := ((hd.clm_apply (along (field_C1 b) z (foot a))).clm_apply
    (along (field_C1 c) z (foot a))).clm_apply (along (field_C1 e) z (foot a))
  apply along_unique (M.projected_C1 b c e)
  refine hh.congr_deriv ?_
  simp only [axis_zero, field_eq hb, field_eq hc, field_eq he, field_normal hb, field_normal hc,
    field_normal he, Function.comp_apply, foot, dotProduct_comm b.2.2 a.2.2,
    dotProduct_comm c.2.2 a.2.2, dotProduct_comm e.2.2 a.2.2, map_smul, add_apply, smul_apply,
    smul_eq_mul, G, inner, dd, d, atH]
  ring

lemma symbol_diff (z : Base) (a b c e : Event) :
    fderiv ℝ (M.symbol b c e) z (foot a) =
      (fderiv ℝ (M.projected b c e) z (foot a) + fderiv ℝ (M.projected c b e) z (foot a) -
        fderiv ℝ (M.projected e b c) z (foot a)) / 2 :=
  along_unique (M.symbol_C1 b c e)
    ((((along (M.projected_C1 b c e) z (foot a)).add
      (along (M.projected_C1 c b e) z (foot a))).sub
        (along (M.projected_C1 e b c) z (foot a))).div_const 2)

end Raw

namespace Chart

variable (C : Chart)

lemma angular_metric {z : Base} (hz : z ∈ tube C.S.T) (a b : Event) :
    C.M.g (atH z) (horizontal a.2.2) b = C.M.Q (atH z) a b := by
  simp [Raw.Q, C.metric hz, horizontal]

lemma projected {z : Base} (hz : z ∈ tube C.S.T) {a b c e : Event}
    (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e) (ha₀ : a.2.1 = 0) :
    fderiv ℝ (C.M.projected b c e) z (foot a) =
      C.M.G (atH z) a b c e + inner a c * C.M.Q (atH z) b e +
        inner a e * C.M.Q (atH z) b c := by
  have hn (v : Event) : C.M.d (atH z) b (horizontal z.2) v = - C.M.Q (atH z) b v :=
    (C.M.d_normal (y := atH z) hz.1 hb v).trans (congrArg Neg.neg (C.angular_metric hz b v))
  rw [C.M.projected_diff _ _ hb hc he ha₀, C.M.d_symm _ b c (horizontal z.2), hn, hn]
  ring

lemma symbol {z : Base} (hz : z ∈ tube C.S.T) {a b c e : Event}
    (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e) (ha₀ : a.2.1 = 0) :
    fderiv ℝ (C.M.symbol b c e) z (foot a) =
      (C.M.G (atH z) a b c e + C.M.G (atH z) a c b e - C.M.G (atH z) a e b c) / 2 +
      inner a e * C.M.Q (atH z) b c := by
  rw [C.M.symbol_diff, C.projected hz hb hc he ha₀, C.projected hz hc hb he ha₀,
    C.projected hz he hb hc ha₀, C.M.Q_symm _ c e, C.M.Q_symm _ b e, C.M.Q_symm _ c b]
  ring

lemma R_diff {z : Base} (hz : z ∈ tube C.S.T) (u v : Event) {a b c e : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e)
    (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) :
    C.M.R (atH z) u v a b c e =
      (inner b c * C.M.Q (atH z) a e - inner a c * C.M.Q (atH z) b e) +
      fderiv ℝ (C.M.symbol b c e) z (foot a) - fderiv ℝ (C.M.symbol a c e) z (foot b) +
      C.M.contraction (atH z) u v a c b e - C.M.contraction (atH z) u v b c a e := by
  rw [C.M.R_formula, C.symbol hz hb hc he ha₀, C.symbol hz ha hc he hb₀, C.M.G_symm _ a b]
  ring

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
