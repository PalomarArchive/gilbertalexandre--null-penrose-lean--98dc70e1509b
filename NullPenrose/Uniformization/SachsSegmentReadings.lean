module

public import NullPenrose.Uniformization.SachsSegmentEquations

/-!
# Reading the mixed stress from a standard null frame

Only the Einstein current contracted with the outgoing generator is
needed to evaluate the matter on luminosity sections.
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

namespace Cylinder.Foliation

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

namespace Represents

lemma matter_from_screen (L : D.Foliation a)
    (he : ∀ r > a, ∀ x : Sph, ∀ u v : V3, D.M.ScreenPair (L.point r (pt x)) u v →
      L.speed r (pt x) * D.M.einstein 0 (L.point r (pt x)) (horizontal u) (horizontal v)
        ell (L.N r (pt x)) = X.e.atPoint r x) : L.Matter X := by
  intro r hr x T ht
  have hy := pt_mem_S2 x
  have hs := (L.height r hr _ hy).le
  obtain ⟨u,v,hp⟩ := (D.spacelike _ hs _ hy).pair hy
  have hv := hp.valid (D.split _ hs _ hy)
  have hl := T.einstein_first D.M (L.point r (pt x)) 0 (L.N r (pt x))
  have hm : T.einstein D.M 0 (L.point r (pt x)) (L.speed r (pt x) • ell) (L.N r (pt x)) =
      L.speed r (pt x) • T.einstein D.M 0 (L.point r (pt x)) ell (L.N r (pt x)) :=
    hl.map_smul _ ell
  rw [hm,← ht.einstein_eq hv,Tetrad.einstein_standard]
  exact he r hr x u v hp

include H h

lemma simple_bound {P : ℝ × Fit.E3} (hP : Tendsto X.normalized atTop (𝓝 P))
    (hd : D.Dominant) :
    ‖P.2‖ < P.1 ∧ Real.sqrt (‖P.2‖ ^ 2 + (D.areaRadius / 2) ^ 2) ≤ P.1 := by
  obtain ⟨Q,hb,hQ,_⟩ := H.bondi_penrose h hd
  obtain rfl := tendsto_nhds_unique hQ hP
  have hp := div_pos (H.area_positive h) (by norm_num : (0:ℝ) < 2)
  refine ⟨lt_of_lt_of_le ?_ hb,hb⟩
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg Q.2)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hp))

lemma charged_bound {P : ℝ × Fit.E3} (hP : Tendsto X.normalized atTop (𝓝 P))
    {W V : EM.TwoForm} (hc : D.Charged W V) (hm : L.Matter X) :
    Real.sqrt (‖P.2‖ ^ 2 + mCharged 0 (EM.initialCharge D.M W) D.areaRadius ^ 2) ≤ P.1 := by
  obtain ⟨Q,hb,hQ,_⟩ := H.maxwell_bondi h hc hm
  exact (tendsto_nhds_unique hQ hP) ▸ hb

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
