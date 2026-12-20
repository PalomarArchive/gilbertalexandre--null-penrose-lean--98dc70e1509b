module

public import NullPenrose.Uniformization.SachsSegmentLimit

/-!
# Classical integral hypotheses for the Bondi limit

Use three rotation derivatives on the round sphere. The finite product
norm takes the maximum of their Lᵖ norms.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Integral

def axis (i : Fin 3) (v : V3) : V3 :=
  ![![0,-v 2,v 1],![v 2,0,-v 0],![-v 1,v 0,0]] i

lemma axis_eq (i : Fin 3) (v : V3) : axis i v = Calderon.axis i v := by
  fin_cases i <;> rfl

def lp (p : ℝ) (f : V3 → ℝ) :=
  (∫ x : Sph, |f (pt x)| ^ p ∂skyMeasure) ^ (1/p)

def size (p : ℝ) (f : ℝ × V3 → ℝ) (r : ℝ) :=
  lp p (fun x => f (r,x)) +
    ‖fun i : Fin 3 => lp p (fun x => fderiv ℝ f (r,x) (0,axis i x))‖

lemma size_eq (A : Coeff) (p : Ex) (r : ℝ) : A.size p r = size p.val A.val r := by
  rw [Coeff.size,Sobolev.size,size,Sobolev.norm_includeC_real]
  congr 1
  let f := fun i : Fin 3 => lp p.val (fun x => fderiv ℝ A.val (r,x) (0,axis i x))
  let g := Sobolev.gradient p (Sobolev.Smooth.atRadius A.smooth r).c1
  have he (i : Fin 3) : ‖g i‖ = f i := by
    rw [show g i = Sobolev.includeC p (Sobolev.angular
      (Sobolev.Smooth.atRadius A.smooth r).c1 i) from rfl,Sobolev.norm_includeC_real]
    unfold f lp
    congr 1
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change |Calderon.rotD i (Sobolev.slice A.val r) (pt x)| ^ p.val =
      |fderiv ℝ A.val (r,pt x) (0,axis i (pt x))| ^ p.val
    rw [axis_eq,Sobolev.slice_rotation A.smooth]
  change ‖g‖ = ‖f‖
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr fun i => ?_)
  · rw [he]
    exact (le_abs_self _).trans (norm_le_pi_norm f i)
  rw [← he,norm_norm]
  exact norm_le_pi_norm g i

lemma tensor_size_eq (T : Luminosity.Tensor) (p : Ex) (r : ℝ) :
    T.size p r = ∑ i, ∑ j, size p.val (T i j).val r := by
  simp only [Luminosity.Tensor.size,size_eq]

lemma lp_integrable (p : Ex) (f : V3 → ℝ) (hf : Continuous f) :
    Integrable (fun x => |f (pt x)| ^ p.val) skyMeasure :=
  integrable_of_cont ((hf.comp continuous_pt).abs.rpow_const fun _ => Or.inr (Sobolev.pos p).le)

end Integral

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
