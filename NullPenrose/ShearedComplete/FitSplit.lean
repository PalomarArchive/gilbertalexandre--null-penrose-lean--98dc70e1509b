module

public import NullPenrose.ShearedComplete.FitAtom
public import NullPenrose.ShearedComplete.D3SmoothParameters

/-!
# # Fitted moments across a moving break

A finite moving part and a translated fixed tail suffice to recover
the literal nonlinear moment. The auxiliary extensions used to solve
the C² degree problem need agree with the data only on the unit sky.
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

namespace AngularRegularity

lemma partition {T R : ℝ} {F : ℝ → ℝ} (h : T ≤ R) (hi : IntegrableOn F (Ioi T)) :
    (∫ s in Ioi T, F s) = (∫ s in T..R, F s) + ∫ s in Ioi R, F s := by
  have hd : Disjoint (Ioc T R) (Ioi R) := disjoint_left.mpr
    fun _ hs ht => (not_lt.mpr hs.2) ht
  rw [intervalIntegral.integral_of_le h,
    ← setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi h)),Ioc_union_Ioi_eq_Ioi h]


lemma translate (R : ℝ) (F : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), F (t+R)) = ∫ s in Ioi R, F s := by
  have h : MeasurePreserving (fun t => t+R) (MeasureTheory.volume.restrict (Ioi 0))
      (MeasureTheory.volume.restrict (Ioi R)) := by
    simpa only [show (fun t => t+R) ⁻¹' Ioi R = Ioi 0 by ext; simp] using
      (measurePreserving_add_right MeasureTheory.volume R).restrict_preimage
        (measurableSet_Ioi (a := R))
  exact h.integral_comp (MeasurableEquiv.addRight R).measurableEmbedding F

lemma split {T R d c : ℝ} {F f g : ℝ → ℝ} (ht : 0 ≤ T) (hr : T ≤ R)
    (hi : IntegrableOn F (Ioi 0)) (he : (∫ s in Ioi (0:ℝ), F s) = d * c) (hd : 0 < d)
    (hf : ∀ s ∈ Ioc 0 T, F s = d * f s) (hg : ∀ s ∈ Ioi T, F s = d * g s) :
    c = (∫ s in (0:ℝ)..T, f s) + (∫ s in T..R, g s) + ∫ t in Ioi (0:ℝ), g (t+R) := by
  apply mul_left_cancel₀ hd.ne'
  rw [← he,partition ht hi,partition hr (hi.mono_set (Ioi_subset_Ioi ht)),translate R g,
    intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hr,
    mul_add,mul_add,← integral_const_mul,← integral_const_mul,← integral_const_mul,add_assoc]
  exact congrArg₂ (·+·) (setIntegral_congr_fun measurableSet_Ioc hf)
    (congrArg₂ (·+·) (setIntegral_congr_fun measurableSet_Ioc (fun s hs => hg s hs.1))
      (setIntegral_congr_fun measurableSet_Ioi (fun s hs => hg s (hr.trans_lt hs))))

end AngularRegularity


namespace Probe

structure Smooth (P : Probe) : Prop where
  iso : ContDiff ℝ (⊤ : ℕ∞) (fun z : Arg × Endo => P.I z.1 z.2)
  aniso : ContDiff ℝ (⊤ : ℕ∞) (fun z : Arg × Endo => P.J z.1 z.2)

theorem trace_all : trace.Smooth where
  iso := Screen.tr_smooth (contDiff_fst.comp contDiff_fst) contDiff_snd
  aniso := contDiff_dot (contDiff_snd.clm_apply (contDiff_snd.comp contDiff_fst))
    (contDiff_snd.comp contDiff_fst)

lemma curl_all : ContDiff ℝ (⊤ : ℕ∞) curlVec := by
  have h (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun M : Endo => M (Pi.single i 1) j) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp (contDiff_id.clm_apply contDiff_const)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

theorem twist_all : twist.Smooth where
  iso := (contDiff_dot (curl_all.comp contDiff_snd) (contDiff_fst.comp contDiff_fst)).neg
  aniso := (contDiff_dot (contDiff_snd.clm_apply (contDiff_snd.comp contDiff_fst))
    (crossBL.isBoundedBilinearMap.contDiff.comp contDiff_fst)).neg


open _root_.NullPenrose.ShearedFit.RN.Compact

def contraction (P : Probe) (z : (ℝ × ℝ) × Arg × Endo) : ℝ :=
  z.1.1 * P.I z.2.1 z.2.2 + z.1.2 * P.J z.2.1 z.2.2

lemma Smooth.contraction {P : Probe} (h : P.Smooth) :
    ContDiff ℝ (⊤ : ℕ∞) P.contraction :=
  (contDiff_fst.fst.mul (h.iso.comp contDiff_snd)).add
    (contDiff_fst.snd.mul (h.aniso.comp contDiff_snd))

def coefficients (a : ℝ) (s : ℝ) (p : Arg) : ℝ × ℝ :=
  (first uncharged (params uncharged a s p),second uncharged (params uncharged a s p))

lemma smooth_coefficients {a s : ℝ} {p : Arg}
    (h : Sub uncharged a (impact p)) (ht : 0 ≤ s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Arg × ℝ => coefficients a z.2 z.1) (p,s) := by
  have hp := params_smooth h ht
  have hm : params uncharged a s p ∈ Compact.domain uncharged := ⟨h,h.reciprocal_mem ht⟩
  exact ((first_smooth_all hm).comp (p,s) hp).prodMk ((second_smooth_all hm).comp (p,s) hp)

def atRay (P : Probe) (a : ℝ) (D : Base → Endo) (s : ℝ) (p : Arg) :=
  P.contraction (coefficients a s p,p,D (s,nrm p.1))

def density (P : Probe) (a : ℝ) (D : Base → Endo) (p : Arg) (s : ℝ) :=
  (1/(1+s)^3) • P.atRay a D s p


variable {P : Probe} {a s : ℝ} {p : Arg} {D : Base → Endo}

lemma Smooth.atRay (hP : P.Smooth) (h : Sub uncharged a (impact p)) (hs : 0 ≤ s)
    (hx : p.1 ⬝ᵥ p.1 ≠ 0) (hd : ContDiffAt ℝ (⊤ : ℕ∞) D (s,nrm p.1)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Arg × ℝ => P.atRay a D z.2 z.1) (p,s) := by
  apply hP.contraction.contDiffAt.comp (p,s)
    (f := fun z : Arg × ℝ => (coefficients a z.2 z.1,z.1,D (z.2,nrm z.1.1)))
  exact (smooth_coefficients h hs).prodMk (contDiffAt_fst.prodMk
    (hd.comp (p,s) (contDiffAt_snd.prodMk ((contDiffAt_nrm hx).comp (p,s) contDiffAt_fst.fst))))

lemma Smooth.density (hP : P.Smooth) (h : Sub uncharged a (impact p)) (hs : 0 ≤ s)
    (hx : p.1 ⬝ᵥ p.1 ≠ 0) (hd : ContDiffAt ℝ (⊤ : ℕ∞) D (s,nrm p.1)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (P.density a D).uncurry (p,s) := by
  have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Arg × ℝ => 1/(1+z.2)^3) (p,s) := by
    fun_prop (disch := dsimp; positivity)
  exact hw.smul (hP.atRay h hs hx hd)


lemma weight_density (P : Probe) (h : Sub uncharged a (impact p)) (hs : 0 ≤ s)
    (hx : p.1 ∈ S2) (D : Base → Endo) :
    P.weight a p s (D (s,p.1)) = 2 * Lker uncharged a (impact p) * P.density a D p s := by
  have hi := h.reciprocal_iso hs
  have hj := h.reciprocal_aniso hs
  have hl := h.L_pos
  rw [isotropic,div_eq_iff (by positivity)] at hi
  rw [anisotropic,div_eq_iff (by positivity)] at hj
  simp only [weight_apply,hi,hj,density,atRay,contraction,coefficients,params,
    scale,nrm_of_unit hx,smul_eq_mul]
  ring

end Probe

end RN


end

end NullPenrose.ShearedFit
