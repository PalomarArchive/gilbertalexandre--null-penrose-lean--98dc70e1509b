module

public import NullPenrose.ShearedComplete.AtomTerm

/-!
# Quantitative estimates on a finite C¹,¹ slab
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


namespace Term

variable (P : Term) {a s C M l : ℝ} {p q : Arg}

lemma point_bound (h : Sub uncharged a (impact p)) (hx : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hv : ‖q.2‖ ≤ Real.sqrt (impact p))
    (hs : s ∈ Icc 0 (P.R)) (hA : BoundedAmplitude (fun _ => P.R) P.A C)
    (hm : 0 ≤ M) (hw : |P.W a (impact p) s| * (Real.sqrt (impact p))^P.n ≤ M) :
    |P.dens a p s| ≤ M*C ∧ |fderiv ℝ (fun z => P.dens a z s) p q| ≤ M*C := by
  let d := Real.sqrt (impact p)
  obtain ⟨r,t,hr,ht,hrp,htq⟩ := unit_dilate hx hq hv
  have hsr : s ∈ Icc 0 P.R := hs
  obtain ⟨ha,hb⟩ := hA r hr s hsr
  have he := dilate_slice_diff P.smooth (P.degree d) r t s
  have hd := P.degree d r s
  change dilate d r = p at hrp
  change dilate d t = q at htq
  rw [hrp,htq] at he
  rw [hrp] at hd
  have hh : 0 ≤ d := Real.sqrt_nonneg _
  have hh' (z : ℝ) (hz : |z| ≤ C) : |P.W a (impact p) s * (d^P.n*z)| ≤ M*C := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hh _), ← mul_assoc]
    exact mul_le_mul hw hz (abs_nonneg _) hm
  change _ ∧ |Tail.angular (P.dens a) p s q| ≤ _
  rw [P.diff_dens h hs.1 ho, dens, hd, Tail.angular, he]
  exact ⟨hh' _ ha,hh' _ (hb t ht)⟩


lemma segment {F : ℝ → ℝ} (hM : 0 ≤ M) (hf : ∀ s ∈ Icc 0 P.R, |F s| ≤ M) :
    |∫ s in Ioc (0:ℝ) P.R, F s| ≤ M*P.R := by
  simpa only [max_eq_right P.hR,intervalIntegral.integral_of_le P.hR] using
    RN.Term.segment_bound (abs_of_nonneg P.hR).le hM hf

theorem kernel (hl : 0 < l) : Probe.Admits l P.corr := by
  obtain ⟨M,hm,hw⟩ := P.bounded l hl
  obtain ⟨C,hc,hA⟩ := Atom.bounded P.smooth P.R
  have hmc := mul_nonneg hm hc
  refine ⟨M*C*P.R,mul_nonneg hmc P.hR,
    ⟨P.corr,fun _ _ h => (P.smooth_corr h).continuousAt,?_,?_,?_⟩,rfl⟩
  · intro a p h
    exact (P.smooth_corr h).comp p (show ContDiffAt ℝ 2 (fun r => (a,r)) p by fun_prop)
  · intro a p ha h hx
    exact P.segment hmc fun s hs => (P.point_bound h hx (q := 0) (by simp) (by simp)
      (by simp) hs hA hm (hw ha h hs.1)).1
  intro a p ha h hx q ho hq hv
  rw [P.derivative h q]
  exact P.segment hmc fun s hs => (P.point_bound h hx ho hq hv hs hA hm (hw ha h hs.1)).2

end Term

end Atom

end RN


end

end NullPenrose.ShearedFit
