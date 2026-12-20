module

public import NullPenrose.ShearedComplete.AtomFree

/-!
# Uniform majorization of the kinetic cost in the presence of graph crossings
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Atom


namespace Sheet

variable (S : Sheet)

def kinetic (z : Base) :=
  Layered.tangentLen z.2 (Screen.trans (S.C z) (S.W z)) / Screen.det z.2 (S.C z)

lemma area_formula (ω : Angle) (s : ℝ) :
    Screen.det (sky ω) (S.C (s,sky ω)) = (S.M ω s).det :=
  Screen.det_eq (axes_frame ω) (S.C_rep ω s)

lemma volume_pos (z : Base) (hz : z ∈ Ici (0:ℝ) ×ˢ S2) : 0 < Screen.det z.2 (S.C z) := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq (show x ∈ S2 from hz.2)
  exact (S.area_formula (θ,φ) s).symm ▸ S.orientation (θ,φ) s hz.1

lemma kinetic_eq (ω : Angle) (s : ℝ) :
    S.kinetic (s,sky ω) = sq (P (S.M ω s) (S.v ω s)) / (S.M ω s).det := by
  have hf := axes_frame ω
  rw [kinetic,S.area_formula,Layered.tangentLen,hf.dot_eq]
  simp only [sq,Raw.v,(S.C_rep ω s).P_apply hf,Screen.trans_dot,sky]
  ring

lemma kinetic_cont : ContinuousOn S.kinetic (Ici 0 ×ˢ S2) := by
  have hc : Continuous (fun p : Endo × V3 => Screen.trans p.1 p.2) :=
    (Screen.trans_smooth (k := 2) contDiff_fst contDiff_snd).continuous
  have hL : Continuous (fun p : V3 × V3 => Layered.tangentLen p.1 p.2) :=
    (continuous_snd.dotProduct continuous_snd).sub ((continuous_snd.dotProduct continuous_fst).pow 2)
  have ht := hc.comp_continuousOn (S.C_smooth.continuous.continuousOn.prodMk S.torsion)
  have hn := hL.comp_continuousOn (continuousOn_snd.prodMk ht)
  have hd := det_continuous.comp (continuous_snd.prodMk S.C_smooth.continuous)
  exact hn.div hd.continuousOn (fun z hz => (S.volume_pos z hz).ne')


lemma kinetic_tail :
    ∃ C : ℝ, ∀ᶠ s in atTop, ∀ ω, S.kinetic (s,sky ω) ≤ C/s^2 := by
  obtain ⟨B⟩ := S.exterior_exists
  obtain ⟨M,hM,hm⟩ := B.atlas.growth S.delay
  obtain ⟨D,hD⟩ := S.decay
  refine ⟨2*(6*M*D)^2,?_⟩
  filter_upwards [hD,eventually_ge_atTop 1] with s hw hs ω
  have ha : 0 < s := one_pos.trans_le hs
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have hc (i) : |P (S.M ω s) (S.v ω s) i| ≤ 6*M*D := by
    rw [Raw.v,(S.C_rep ω s).P_apply (axes_frame ω),← B.atlas_eq]
    exact D2.dot_scaled hM hs (hm s ha.le _ hx) (hw _ hx) (unit_basis (axes_frame ω) i)
  rw [S.kinetic_eq,← S.X_ρ]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (D2.radius_lb (S.X ω) ha.le)
  rw [sq,two_mul]
  exact add_le_add (sq_le_sq.mpr ((hc 0).trans (le_abs_self _)))
    (sq_le_sq.mpr ((hc 1).trans (le_abs_self _)))

lemma kinetic_bound :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧ ∀ s > 0, ∀ ω, S.kinetic (s,sky ω) ≤ b s := by
  obtain ⟨C,hC⟩ := S.kinetic_tail
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and hC)
  have hr := (hR R le_rfl).1
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := 0) (b := R) |>.prod isCompact_S2
    ).exists_bound_of_continuousOn (S.kinetic_cont.mono
      (prod_mono_left Icc_subset_Ici_self))
  refine ⟨fun s => if s ≤ R then A else C/s^2,?_,fun s hs ω => ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hr.le,integrableOn_union]
    constructor
    · exact (integrableOn_const (C := A) measure_Ioc_lt_top.ne).congr_fun
        (fun t ht => (ite_eq_left ht.2).symm) measurableSet_Ioc
    have hv := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hr
    refine IntegrableOn.congr_fun (hv.const_mul C) ?_ measurableSet_Ioi
    intro t ht
    have ha : 0 < t := hr.trans ht
    dsimp only
    rw [ite_eq_right (not_le_of_gt ht),Real.rpow_neg ha.le,div_eq_mul_inv]
    norm_num
  dsimp only
  split
  · rename_i ht
    exact (Real.le_norm_self _).trans (hA (s,sky ω) ⟨⟨hs.le,ht⟩,nVec_dot_self _ _⟩)
  · rename_i ht
    exact (hR s (le_of_not_ge ht)).2 ω

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
