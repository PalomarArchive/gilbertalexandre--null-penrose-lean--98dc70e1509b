module

public import NullPenrose.Uniformization.SachsGraphFrame

/-!
# Round covariant first and second derivatives

The angular metric is a symmetric field on the ambient space whose
restriction to the sphere annihilates the radial line. The first
derivative below differentiates the projected axes. A further
tangential derivative of its components gives the second jet at
a point where the three test vectors are tangent.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

open NullPenrose.ShearedFit.Horizon
open Collar (foot atH horizontal Tan proj)

structure Angular (q : V3 → End3) : Prop where
  smooth : ContDiff ℝ 2 q
  normal : ∀ x : Sph, q (pt x) (pt x) = 0
  symm : ∀ (x : Sph) (b c : V3), q (pt x) b ⬝ᵥ c = q (pt x) c ⬝ᵥ b

def dQ (q : V3 → End3) (a b c y : V3) :=
  fderiv ℝ q y (project y a) b ⬝ᵥ c +
    (y ⬝ᵥ b) * (q y a ⬝ᵥ c) + (y ⬝ᵥ c) * (q y b ⬝ᵥ a)

def ddQ (q : V3 → End3) (y a b c e : V3) :=
  fderiv ℝ (dQ q b c e) y a

def koszul (q : V3 → End3) (a b c y : V3) :=
  (dQ q a b c y + dQ q b a c y - dQ q c a b y) / 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma dot_diff {f g : E → V3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    fderiv ℝ (fun y => f y ⬝ᵥ g y) x a =
      fderiv ℝ f x a ⬝ᵥ g x + f x ⬝ᵥ fderiv ℝ g x a := by
  have hd : DifferentiableAt ℝ (fun y => f y ⬝ᵥ g y) x := by
    unfold dotProduct
    fun_prop
  have ha : HasDerivAt (fun t : ℝ => x + t • a) a 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x).congr_deriv (one_smul ℝ a)
  have he : x = x + (0:ℝ) • a := by simp
  have h := hasDerivAt_dot (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha he)
    (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha he)
  simp only [Function.comp_apply,zero_smul,add_zero] at h
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha he).unique h

lemma dot_const_diff {f : E → V3} {x : E} (hf : DifferentiableAt ℝ f x)
    (a : E) (b : V3) :
    fderiv ℝ (fun y => f y ⬝ᵥ b) x a = fderiv ℝ f x a ⬝ᵥ b := by
  rw [dot_diff hf (differentiableAt_const b),fderiv_const_apply,zero_apply,dotProduct_zero,
    add_zero]

lemma applied_diff {f : E → End3} {x : E} (hf : DifferentiableAt ℝ f x)
    (a : E) (b : V3) :
    fderiv ℝ (fun y => f y b) x a = fderiv ℝ f x a b := by
  rw [fderiv_clm_apply hf (differentiableAt_const b)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,fderiv_const_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply]

lemma dQ_smooth {q : V3 → End3} (h : ContDiff ℝ 2 q) (a b c : V3) :
    ContDiff ℝ 1 (dQ q a b c) := by
  have hq := h.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hd := h.fderiv_right (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)
  exact ((contDiff_dot ((hd.clm_apply (projection.clm_apply contDiff_const)).clm_apply
    contDiff_const) contDiff_const).add ((contDiff_dot contDiff_id contDiff_const).mul
      (contDiff_dot (hq.clm_apply contDiff_const) contDiff_const))).add
    ((contDiff_dot contDiff_id contDiff_const).mul
      (contDiff_dot (hq.clm_apply contDiff_const) contDiff_const))

lemma dQ_tan (q : V3 → End3) {x : Sph} {a b c : V3} (ha : a ⬝ᵥ pt x = 0)
    (hb : b ⬝ᵥ pt x = 0) (hc : c ⬝ᵥ pt x = 0) :
    dQ q a b c (pt x) = fderiv ℝ q (pt x) a b ⬝ᵥ c := by
  rw [dQ,project_eq (dot_flip ha),dot_flip hb,dot_flip hc,zero_mul,zero_mul,add_zero,add_zero]

lemma koszul_smooth {q : V3 → End3} (h : ContDiff ℝ 2 q) (a b c : V3) :
    ContDiff ℝ 1 (koszul q a b c) :=
  (((dQ_smooth h a b c).add (dQ_smooth h b a c)).sub (dQ_smooth h c a b)).div_const 2

lemma koszul_diff {q : V3 → End3} (h : ContDiff ℝ 2 q) (x a b c e : V3) :
    fderiv ℝ (koszul q b c e) x a =
      (ddQ q x a b c e + ddQ q x a c b e - ddQ q x a e b c) / 2 := by
  have hd (b c e : V3) := ((dQ_smooth h b c e).differentiable one_ne_zero x).hasFDerivAt
  have h₁ := ((hd b c e).add (hd c b e)).sub (hd e b c)
  have hh : koszul q b c e = (2:ℝ)⁻¹ • (dQ q b c e + dQ q c b e - dQ q e b c) := by
    funext y
    simp only [koszul,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,div_eq_inv_mul]
  rw [hh,fderiv_const_smul h₁.differentiableAt,h₁.fderiv]
  simp only [ddQ,sub_apply,add_apply,smul_apply,smul_eq_mul,div_eq_inv_mul]

namespace Angular

variable {q : V3 → End3} (H : Angular q)

def raw (H : Angular q) : Gaussian.Raw where
  g := productForm (fun z => q z.2)
  smooth := product_C2 (H.smooth.comp contDiff_snd)
  symm := fun y => product_symm y.2.2 _
  normal y hx b := by
    have ht := plane_project hx (q y.2.2)
    change productMetric y.2.2 (q y.2.2) (horizontal y.2.2) b = _
    simp [productMetric,horizontal,ht.normal,ht.tangent]

lemma raw_metric (x : Sph) (b c : V3) :
    H.raw.g (horizontal (pt x)) (horizontal b) (horizontal c) = q (pt x) b ⬝ᵥ c := by
  have he (b : V3) : ShearedFit.Tensor.tangentPart (pt x) (q (pt x)) b = q (pt x) b := by
    rw [ShearedFit.Tensor.tangentPart_apply]
    have hb : q (pt x) b ⬝ᵥ pt x = 0 := by rw [H.symm,H.normal,zero_dotProduct]
    simp [tproj,H.normal,hb]
  change productMetric (pt x) (q (pt x)) (horizontal b) (horizontal c) = _
  simp only [productMetric,horizontal,he,H.symm x c b]
  ring

lemma raw_first (x : Sph) {a : V3} (ha : a ⬝ᵥ pt x = 0) (b c : V3) :
    H.raw.d (horizontal (pt x)) (horizontal a) (horizontal b) (horizontal c) =
      fderiv ℝ q (pt x) a b ⬝ᵥ c := by
  have hhs : ContDiff ℝ 1 horizontal :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 1 (fun y => H.raw.g (horizontal y) (horizontal b) (horizontal c)) :=
    (((H.raw.smooth.of_le (by norm_num)).comp hhs).clm_apply contDiff_const).clm_apply contDiff_const
  have hq := H.smooth.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hg : ContDiff ℝ 1 (fun y => q y b ⬝ᵥ c) :=
    contDiff_dot (hq.clm_apply contDiff_const) contDiff_const
  have he := tangent_congr (F := fun y => H.raw.g (horizontal y) (horizontal b) (horizontal c))
    (G := fun y => q y b ⬝ᵥ c) (fun z => H.raw_metric z b c)
    (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _) ha
  rw [dot_const_diff ((hq.differentiable one_ne_zero _).clm_apply (differentiableAt_const b)),
    applied_diff (hq.differentiable one_ne_zero _)] at he
  rw [← he]
  let c₀ := fun t : ℝ => pt x + t • a
  have hc₀ : HasDerivAt c₀ a 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add (pt x)).congr_deriv (one_smul ℝ a)
  have h₁ := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc₀
    (show pt x = c₀ 0 by simp [c₀])
  apply (H.raw.first (horizontal (pt x)) (horizontal a) (horizontal b) (horizontal c)).unique
  exact h₁.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [affineLine,c₀,horizontal])

end Angular

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
