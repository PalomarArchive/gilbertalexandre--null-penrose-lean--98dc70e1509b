module

public import NullPenrose.Characteristic.SachsOptical

/-!
# The luminosity dyad is an orthonormal null tetrad

Only the point value of the metric enters algebraic contractions. Freezing
that value and projecting to the sphere lets the general null-frame lemmas
apply even though the schematic luminosity expression uses inverse radii.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

open SachsGraph

variable {M : Sachs.Metric} {y : Event}

def value (m : M.Valid y) : Gaussian.Form :=
  Gaussian.form (M.g y) m.symm (M.g_add y) (M.g_smul y)

def freeze (m : M.Valid y) : Raw where
  g z := Gaussian.form (fun a b => value m (projectAt z a) (projectAt z b))
    (fun _ _ => m.symm ..) (by intros; simp) (by intros; simp)
  smooth := by
    refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
    exact (((value m).contDiff.comp (project_C4 a)).clm_apply (project_C4 b)).of_le (by norm_num)
  symm _ _ _ := m.symm ..
  normal z hz b := by
    have he : projectAt z (horizontal z.2.2) = 0 := by
      change Collar.proj z.2.2 (horizontal z.2.2) = 0
      simp [Collar.proj,horizontal,tproj,show z.2.2 ⬝ᵥ z.2.2 = 1 from hz]
    change value m (projectAt z (horizontal z.2.2)) (projectAt z b) = 0
    rw [he,map_zero]
    rfl

lemma freeze_eq (m : M.Valid y) {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (freeze m).g y a b = M.g y a b := by
  change value m (projectAt y a) (projectAt y b) = _
  rw [Gaussian.project_eq ha,Gaussian.project_eq hb]
  rfl

variable {a r : ℝ} {x : Sph} {u v : V3} {X : Luminosity.Fields}

lemma valid (H : M.Restriction X a) (hr : a < r)
    (F : Dyad x (SachsGraph.metric X r (pt x)) u v) :
    (dyadFrame M r x u v).Valid (freeze (H.regular.cut hr x)) (Sachs.point r x) := by
  let t := Sachs.point r x
  have hm := H.regular.cut hr x
  have hl : Tan t.2.2 ell := ell_tan _
  have hn : Tan t.2.2 (M.n t) := by
    change (M.Q.val t)⁻¹ • M.shift t ⬝ᵥ pt x = 0
    rw [smul_dotProduct,dotProduct_comm,show pt x ⬝ᵥ M.shift t = 0 from hm.tangent,smul_zero]
  have hu : Tan t.2.2 (horizontal (r⁻¹ • u)) := by
    change (r⁻¹ • u) ⬝ᵥ pt x = 0
    rw [smul_dotProduct,F.hu,smul_zero]
  have hv : Tan t.2.2 (horizontal (r⁻¹ • v)) := by
    change (r⁻¹ • v) ⬝ᵥ pt x = 0
    rw [smul_dotProduct,F.hv,smul_zero]
  obtain ⟨ll,nn,ln,ht⟩ := hm.null
  refine ⟨pt_dot_self _,hl,hn,hu,hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (freeze_eq hm hl hl).trans ll
  · exact (freeze_eq hm hl hn).trans ln
  · exact (freeze_eq hm hl hu).trans (ht _).2
  · exact (freeze_eq hm hl hv).trans (ht _).2
  · exact (freeze_eq hm hn hn).trans nn
  · exact (freeze_eq hm hn hu).trans (ht _).1
  · exact (freeze_eq hm hn hv).trans (ht _).1
  · exact (freeze_eq hm hu hu).trans ((pair_eq H hr x u u).trans F.huu)
  · exact (freeze_eq hm hu hv).trans ((pair_eq H hr x u v).trans F.huv)
  · exact (freeze_eq hm hv hv).trans ((pair_eq H hr x v v).trans F.hvv)

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
