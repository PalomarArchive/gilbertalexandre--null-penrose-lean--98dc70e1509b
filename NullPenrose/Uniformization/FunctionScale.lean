module

public import NullPenrose.Uniformization.ScalarPower
public import NullPenrose.Uniformization.SchauderPower

/-!
# Scalar function spaces for the spherical uniformization problem

The proof uses a Banach algebra of continuous real functions with
coordinate functions and a Hölder embedding. The analytic input is
that the value and first derivative of the scalar Green potential have
components in the same space. This interface permits increasing the
differentiability order while keeping the geometric argument unchanged.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder

/-- A Banach algebra of scalar functions on the sphere, closed under the
Green potential and its first ambient derivative. -/
class FunctionScale (exp : outParam Exponent) where
  Base : Type
  [ring : NormedCommRing Base]
  [algebra : NormedAlgebra ℝ Base]
  [complete : CompleteSpace Base]
  embed : Base →A[ℝ] SF
  inj : Injective embed
  bounded : ∀ f, ‖embed f‖ ≤ ‖f‖
  power : ∀ f, HasPower exp (embed f)
  coord : ∀ L : Fit.E3 →L[ℝ] ℝ, ∃ f, ∀ x : Sph, embed f x = L x
  value : ∀ f, ∀ L : Fit.E3 →L[ℝ] ℝ, ∃ g, ∀ x : Sph, embed g x = L (greenOp (embed f) x)
  derivative : ∀ f, ∀ L : Fit.E3 →L[ℝ] ℝ, ∀ u : Fit.E3,
    ∃ g, ∀ x : Sph, embed g x = L (fderiv ℝ (greenE (embed f)) x u)

attribute [instance_reducible] FunctionScale.ring FunctionScale.algebra
attribute [instance] FunctionScale.ring FunctionScale.algebra FunctionScale.complete

namespace HolderSpace

variable {a : Exponent}

def embed : HolderSpace a →A[ℝ] SF where
  toFun := sf
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := forget.continuous

@[simp] lemma embed_apply (f : HolderSpace a) : embed f = f.sf := rfl

/-- The base choice `C^{0,a}`, for every `0<a<1`. -/
@[instance_reducible] def scale (a : Exponent) : FunctionScale a where
  Base := HolderSpace a
  embed := embed
  inj := fun _ _ h => ext fun x => DFunLike.congr_fun h x
  bounded := sf_le_norm
  power := holder
  coord L := ⟨ofHolder _ ((HasPower.coe a).clm L), fun _ => rfl⟩
  value f L := by
    obtain ⟨H, hH, hf⟩ := f.holder
    exact ⟨ofHolder _ ((Power.value (f := f.sf) hf hH).clm L), fun _ => rfl⟩
  derivative f L u := by
    obtain ⟨H, hH, hf⟩ := f.holder
    have hg := ((Power.gradient (f := f.sf) hf hH).apply (HasPower.const a u)).clm L
    refine ⟨ofHolder _ hg, fun x => ?_⟩
    rw [embed_apply, embed_apply, ((Power.derivative (f := f.sf) hf hH).1 _ (sph_ne_zero x)).fderiv]
    rfl

end HolderSpace

variable {e : Exponent} [s : FunctionScale e]

/-- Membership of an unbundled function. -/
def Regular (f : Sph → ℝ) : Prop := ∃ g : s.Base, ∀ x, s.embed g x = f x

lemma Regular.continuous {f : Sph → ℝ} (hf : Regular f) : Continuous f := by
  obtain ⟨g, hg⟩ := hf
  rw [← funext hg]
  exact (s.embed g).continuous

/-- Realization as an actual scalar function with the stronger norm of
the given space. -/
def Scalar := ↥s.embed.toAlgHom.range

namespace Scalar

instance : CommRing Scalar := inferInstanceAs (CommRing ↥s.embed.toAlgHom.range)
instance : Algebra ℝ Scalar := inferInstanceAs (Algebra ℝ ↥s.embed.toAlgHom.range)

def toBase : Scalar ≃ₐ[ℝ] s.Base := (AlgEquiv.ofInjective s.embed.toAlgHom s.inj).symm

instance : NormedCommRing Scalar :=
  NormedCommRing.induced Scalar s.Base toBase toBase.injective

instance : NormedAlgebra ℝ Scalar :=
  NormedAlgebra.induced ℝ Scalar s.Base toBase

def iso : Scalar ≃ₗᵢ[ℝ] s.Base where
  toLinearEquiv := toBase.toLinearEquiv
  norm_map' _ := rfl

instance : CompleteSpace Scalar := by
  let equiv : Scalar ≃ᵤ s.Base :=
    ⟨iso.toEquiv, iso.isometry.uniformContinuous, iso.symm.isometry.uniformContinuous⟩
  exact equiv.completeSpace_iff.mpr inferInstance

def sf (f : Scalar) : SF := (show ↥s.embed.toAlgHom.range from f).val

instance : CoeFun Scalar (fun _ => Sph → ℝ) := ⟨fun f => f.sf⟩

lemma embed_base (f : Scalar) : s.embed (toBase f) = f.sf :=
  congrArg Subtype.val (toBase.symm_apply_apply f)

lemma regular (f : Scalar) : Regular f := ⟨toBase f, fun x => DFunLike.congr_fun (embed_base f) x⟩

def ofRegular (f : Sph → ℝ) (h : Regular f) : Scalar :=
  (⟨⟨f, h.continuous⟩, h.choose, ContinuousMap.ext h.choose_spec⟩ : ↥s.embed.toAlgHom.range)

@[simp] lemma ofRegular_apply (f : Sph → ℝ) (h : Regular f) (x : Sph) :
    ofRegular f h x = f x := rfl

@[ext] theorem ext {f g : Scalar} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

@[simp] lemma zero_apply (x : Sph) : (0:Scalar) x = 0 := rfl
@[simp] lemma one_apply (x : Sph) : (1:Scalar) x = 1 := rfl
@[simp] lemma add_apply (f g : Scalar) (x : Sph) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply (f g : Scalar) (x : Sph) : (f - g) x = f x - g x := rfl
@[simp] lemma mul_apply (f g : Scalar) (x : Sph) : (f * g) x = f x * g x := rfl
@[simp] lemma smul_apply (r : ℝ) (f : Scalar) (x : Sph) : (r • f) x = r * f x := rfl

lemma sf_le_norm (f : Scalar) : ‖f.sf‖ ≤ ‖f‖ := by
  rw [← embed_base]
  exact s.bounded _

lemma norm_value (f : Scalar) (x : Sph) : ‖f x‖ ≤ ‖f‖ :=
  (f.sf.norm_coe_le_norm x).trans f.sf_le_norm

def forget : Scalar →L[ℝ] SF :=
  LinearMap.mkContinuous
    ({ toFun := sf, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : Scalar →ₗ[ℝ] SF)
    1 (fun f => by rw [one_mul]; exact f.sf_le_norm)

@[simp] lemma forget_apply (f : Scalar) : forget f = f.sf := rfl

def atSky (x : Sph) : Scalar →A[ℝ] ℝ where
  toFun f := f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := (ContinuousMap.evalCLM ℝ x).continuous.comp forget.continuous

@[simp] lemma atSky_apply (x : Sph) (f : Scalar) : atSky x f = f x := rfl

end Scalar

namespace Regular

variable {f g : Sph → ℝ}

lemma const (c : ℝ) : Regular (fun _ => c) :=
  by simpa using (show Regular (fun x => (c • (1 : Scalar)) x) from (c • (1 : Scalar)).regular)

lemma add (hf : Regular f) (hg : Regular g) : Regular (fun x => f x + g x) :=
  (Scalar.ofRegular f hf + Scalar.ofRegular g hg).regular

lemma sub (hf : Regular f) (hg : Regular g) : Regular (fun x => f x - g x) :=
  (Scalar.ofRegular f hf - Scalar.ofRegular g hg).regular

lemma mul (hf : Regular f) (hg : Regular g) : Regular (fun x => f x * g x) :=
  (Scalar.ofRegular f hf * Scalar.ofRegular g hg).regular

lemma power (hf : Regular f) : HasPower e f := by
  obtain ⟨b, h⟩ := hf
  rw [← funext h]
  exact s.power b

lemma coord (L : Fit.E3 →L[ℝ] ℝ) : Regular (fun x => L x) := s.coord L

lemma value {f : SF} (hf : Regular f) (L : Fit.E3 →L[ℝ] ℝ) :
    Regular (fun x => L (greenOp f x)) := by
  obtain ⟨b, h⟩ := hf
  rw [← ContinuousMap.ext h]
  exact s.value b L

lemma derivative {f : SF} (hf : Regular f) (L : Fit.E3 →L[ℝ] ℝ) (u : Fit.E3) :
    Regular (fun x => L (fderiv ℝ (greenE f) x u)) := by
  obtain ⟨b, h⟩ := hf
  rw [← ContinuousMap.ext h]
  exact s.derivative b L u

end Regular

end

end NullPenrose.Uniformization
