module

public import NullPenrose.Uniformization.BondiLeading
public import NullPenrose.Uniformization.BondiScaledEnergy
public import NullPenrose.Uniformization.BondiTerminalPressure

/-!
# Finite differentiated asymptotic data in luminosity gauge

We specify a leading angular metric and decay orders for the other
fields. No coefficient of the connection or the pressure is supplied.
The angular matrix and both derivatives of its first term follow from
the metric expansion alone.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

structure Falloff (X : Fields) where
  front : Two
  metric : ∀ i j, Leading 1 5 (SkyFamily.perturb X i j) (front i j)
  outgoing : ScaledOrder 4 4 X.j.val
  incoming : Uniform 4 X.e.val
  connection : ∀ i, ScaledOrder 1 2 (X.w i).val
  pressure : ScaledOrder 0 1 X.z.val

namespace Falloff

variable {X : Fields} (P : Falloff X)

include P

lemma differentiated : SkyFamily.Differentiated X :=
  ⟨⟨fun i j => (P.metric i j).order,P.outgoing⟩,fun i => (P.connection i).lower,P.pressure⟩

lemma energy (p : Ex) (a : ℝ) : Sachs.Metric.FiniteEnergy X p a :=
  P.differentiated.toOrders.finiteEnergy P.incoming p a

lemma solves {M : Sachs.Metric} {a : ℝ} (p : Ex) (h : M.Restriction X a)
    (hd : M.Dominant a) : X.Solves p a := h.solves hd (P.energy p a)

def leading (x : V3) := Smooth.matrix (fun i j => P.front i j x)

lemma regular : ContDiff ℝ 5 P.leading :=
  Smooth.matrix.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (P.metric i j).regular)

lemma remainder : ScaledOrder 1 5 (fun z => z.1 • Smooth.deviation X z - P.leading z.2) := by
  have hm : ScaledOrder 1 5
      (fun z => fun i j => z.1 ^ 1 * SkyFamily.perturb X i j z - P.front i j z.2) :=
    ScaledOrder.pi fun i => ScaledOrder.pi fun j => (P.metric i j).error
  convert hm.linear Smooth.matrix using 1
  funext z
  change z.1 • Smooth.matrix _ - Smooth.matrix _ =
    Smooth.matrix (z.1 ^ 1 • (fun i j => SkyFamily.perturb X i j z) - (fun i j => P.front i j z.2))
  rw [map_sub,map_smul,pow_one]
  rfl

lemma metric_limit (x : Sph) : Tendsto (fun r : ℝ => r • Smooth.deviation X (r,pt x))
    atTop (𝓝 (P.leading (pt x))) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [norm_zero] using! (P.remainder.value.along (pt x)).tends.norm)

lemma angular (x : Sph) (u : V3) : Tendsto
    (fun r : ℝ => r • fderiv ℝ (Smooth.deviation X) (r,pt x) (0,u)) atTop
      (𝓝 (fderiv ℝ P.leading (pt x) u)) := by
  let L := ContinuousLinearMap.apply ℝ End3 ((0:ℝ),u)
  have he := P.remainder.ambient.linear L
  apply tendsto_sub_nhds_zero_iff.mp
  refine (he.value.along (pt x)).tends.congr fun r => ?_
  let z : Base3 := (r,pt x)
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).smul
    ((Smooth.deviation_smooth X).differentiable (by simp) z).hasFDerivAt).sub
      ((P.regular.differentiable (by norm_num) z.2).hasFDerivAt.comp z
        (hasFDerivAt_snd (𝕜 := ℝ)))
  change fderiv ℝ (fun y : Base3 => y.1 • Smooth.deviation X y - P.leading y.2) z (0,u) = _
  erw [hd.fderiv]
  simp [z]

lemma radial (x : Sph) : Tendsto
    (fun r : ℝ => r^2 • fderiv ℝ (Smooth.deviation X) (r,pt x) (1,0))
      atTop (𝓝 (-P.leading (pt x))) := by
  apply tendsto_sub_nhds_zero_iff.mp
  refine ((P.remainder.dilation.sub P.remainder.lower).value.along (pt x)).tends.congr
    fun r => ?_
  let z : Base3 := (r,pt x)
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).smul
    ((Smooth.deviation_smooth X).differentiable (by simp) z).hasFDerivAt).sub
      ((P.regular.differentiable (by norm_num) z.2).hasFDerivAt.comp z
        (hasFDerivAt_snd (𝕜 := ℝ)))
  dsimp only [along,Affine.radial]
  erw [hd.fderiv]
  simp [z,smul_add,smul_smul,sq]
  abel

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
