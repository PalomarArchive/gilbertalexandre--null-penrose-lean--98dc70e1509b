module

public import NullPenrose.ShearedComplete.D3Probe
public import NullPenrose.Restart.Matching

/-!
# Linear identification of the infinite and clipped moments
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


def Layers.perturbation (A : Layers) (s : ℝ) (x : V3) :=
  A.B.D (s,x) + ∑ i, Layers.step (A.P i) s x

namespace Probe

variable (P : Probe) {a : ℝ} {p : Arg}

lemma center_int (B : Residual) (h : Sub uncharged a (impact p)) :
    IntegrableOn (fun s => P.weight a p s (B.D (s,p.1))) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), P.weight a p s (B.D (s,p.1))) =
      2 * Lker uncharged a (impact p) * P.center B a p := by
  have he : (fun s => P.weight a p s (B.D (s,p.1))) =
      fun s => 2 * Lker uncharged a (impact p) *
        ((P.baseI B).dens a p s + (P.baseJ B).dens a p s) := by
    funext s
    have hp := h.L_pos
    simp only [weight_apply,InfiniteTerm.dens,baseI,baseJ,InfiniteTerm.first,
      InfiniteTerm.second,isotropic,anisotropic]
    field_simp
  have hi := (P.baseI B).integrable h
  have hj := (P.baseJ B).integrable h
  rw [he]
  refine ⟨Integrable.const_mul (hi.fun_add hj) _,?_⟩
  rw [integral_const_mul,integral_add hi hj]
  rfl

lemma clipped {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 t)
    (hf : ∀ s ∈ Ioc 0 t, f s = g s) (hz : ∀ s, t < s → f s = 0) :
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), f s) = ∫ s in (0:ℝ)..t, g s := by
  have he : EqOn f ((Iic t).indicator g) (Ioi 0) := by
    intro s hs
    by_cases ht : s ≤ t
    · exact (hf s ⟨hs,ht⟩).trans (indicator_of_mem ht g).symm
    exact (hz s (lt_of_not_ge ht)).trans (indicator_of_notMem ht g).symm
  refine ⟨IntegrableOn.congr_fun ?_ he.symm measurableSet_Ioi,?_⟩
  · rw [IntegrableOn,integrable_indicator_iff measurableSet_Iic,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic,intervalIntegral.integral_of_le ht]


lemma correction_int (Q : Shape) (h : Sub uncharged a (impact p)) (hx : p.1 ∈ S2) :
    IntegrableOn (fun s => P.weight a p s (Layers.step Q s p.1)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), P.weight a p s (Layers.step Q s p.1)) =
      2 * Lker uncharged a (impact p) * P.correction Q a p := by
  have ht := (Q.positive _ hx).le
  have hi := (P.layerI Q).dens_integrable h ht
  have hj := (P.layerJ Q).dens_integrable h ht
  have he (s) (hs : s ∈ Ioc 0 (Q.T p.1)) :
      P.weight a p s (Layers.step Q s p.1) =
      2 * Lker uncharged a (impact p) *
        ((P.layerI Q).dens a p s + (P.layerJ Q).dens a p s) := by
    have hp := h.L_pos
    rw [Layers.step,max_eq_right (sub_nonneg.mpr hs.2),map_smul,smul_eq_mul,weight_apply]
    simp only [Term.dens,layerI,layerJ,Term.first,Term.second,profile,
      zero_add,Q.τ_eq hx,isotropic,anisotropic]
    field_simp
  obtain ⟨hk,hK⟩ := clipped ht ((hi.add hj).const_mul _) he (fun s hs => by
    rw [Layers.step,max_eq_left (sub_nonpos.mpr hs.le),zero_smul,map_zero])
  refine ⟨hk,hK.trans ?_⟩
  have hi' : (P.layerI Q).endTime p = Q.T p.1 := by
    simp [Term.endTime,layerI,Term.first,Term.shift,profile,Q.τ_eq hx]
  have hj' : (P.layerJ Q).endTime p = Q.T p.1 := by
    simp [Term.endTime,layerJ,Term.second,Term.shift,profile,Q.τ_eq hx]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj,
    correction,Term.corr,Term.corr,hi',hj',max_eq_right ht]


lemma total_int (A : Layers) (h : Sub uncharged a (impact p)) (hx : p.1 ∈ S2) :
    IntegrableOn (fun s => P.weight a p s (A.perturbation s p.1)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), P.weight a p s (A.perturbation s p.1)) =
      2 * Lker uncharged a (impact p) * P.total A a p := by
  have hf (i : Fin A.n) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun s => P.weight a p s (Layers.step (A.P i) s p.1)) (Ioi 0) :=
    (P.correction_int (A.P i) h hx).1
  have hi := integrable_finsetSum _ hf
  obtain ⟨hc,he⟩ := P.center_int A.B h
  simp only [Layers.perturbation,map_add,map_sum]
  refine ⟨hc.fun_add hi,?_⟩
  rw [integral_add hc hi,he,integral_finsetSum _ hf,total,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (P.correction_int (A.P i) h hx).2

end Probe

end RN


end

end NullPenrose.ShearedFit
