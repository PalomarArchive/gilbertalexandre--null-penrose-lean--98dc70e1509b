module

public import NullPenrose.ShearedComplete.D3Kernel
public import NullPenrose.ShearedComplete.RNProfiles

/-!
# Intrinsic scalar and pseudoscalar projections of the complete coframe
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


/-- The two contractions of an adjugate perturbation against the
isotropic and anisotropic weights. Dependence on the trial impact
is polynomial, even where the unit direction is undefined. -/
structure Probe where
  I : Arg → Endo →ₗ[ℝ] ℝ
  J : Arg → Endo →ₗ[ℝ] ℝ
  hI : ContDiff ℝ 2 (fun z : Arg × Endo => I z.1 z.2)
  hJ : ContDiff ℝ 2 (fun z : Arg × Endo => J z.1 z.2)
  iD : ∀ d p M, I (dilate d p) M = I p M
  jD : ∀ d p M, J (dilate d p) M = d^2 * J p M

namespace Probe

def trace : Probe where
  I p := {
    toFun := Screen.tr p.1
    map_add' M N := by simp [Screen.tr,Finset.sum_add_distrib,add_dotProduct]; ring
    map_smul' c M := by simp [Screen.tr,smul_dotProduct,Fin.sum_univ_three]; ring }
  J p := {
    toFun M := M p.2 ⬝ᵥ p.2
    map_add' M N := by simp [add_dotProduct]
    map_smul' c M := by simp [smul_dotProduct] }
  hI := Screen.tr_smooth (contDiff_fst.comp contDiff_fst) contDiff_snd
  hJ := contDiff_dot (contDiff_snd.clm_apply (contDiff_snd.comp contDiff_fst))
    (contDiff_snd.comp contDiff_fst)
  iD _ _ _ := rfl
  jD d p M := by
    change M (d • p.2) ⬝ᵥ (d • p.2) = d^2 * (M p.2 ⬝ᵥ p.2)
    simp [smul_dotProduct,dotProduct_smul]
    ring

lemma smooth_curl : ContDiff ℝ 2 curlVec := by
  have h (i j : Fin 3) : ContDiff ℝ 2 (fun M : Endo => M (Pi.single i 1) j) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp (contDiff_id.clm_apply contDiff_const)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)


def twist : Probe where
  I p := {
    toFun M := -(curlVec M ⬝ᵥ p.1)
    map_add' M N := by simp [curlVec]; ring
    map_smul' c M := by simp [curlVec]; ring }
  J p := {
    toFun M := -(M p.2 ⬝ᵥ (p.1 ⨯₃ p.2))
    map_add' M N := by simp [add_dotProduct,add_comm]
    map_smul' c M := by simp [smul_dotProduct] }
  hI := (contDiff_dot (smooth_curl.comp contDiff_snd) (contDiff_fst.comp contDiff_fst)).neg
  hJ := (contDiff_dot (contDiff_snd.clm_apply (contDiff_snd.comp contDiff_fst))
    (crossBL.isBoundedBilinearMap.contDiff.comp contDiff_fst)).neg
  iD _ _ _ := rfl
  jD d p M := by
    change -(M (d • p.2) ⬝ᵥ (p.1 ⨯₃ (d • p.2))) = d^2 * -(M p.2 ⬝ᵥ (p.1 ⨯₃ p.2))
    simp [smul_dotProduct,dotProduct_smul]
    ring

variable (P : Probe)

def weight (a : ℝ) (p : Arg) (s : ℝ) : Endo →ₗ[ℝ] ℝ :=
  kY uncharged a (impact p) s • P.I p + hY uncharged a (impact p) s • P.J p

lemma weight_apply (a : ℝ) (p : Arg) (s : ℝ) (M : Endo) :
    P.weight a p s M = kY uncharged a (impact p) s * P.I p M +
      hY uncharged a (impact p) s * P.J p M := rfl


def profile (Q : Shape) : Profile where
  T := Q.τ
  hT := Q.smooth_τ
  pos := Q.τ_pos
  A p s := (Q.τ p.1 - s) * P.I p (Q.D s p.1)
  B p s := (Q.τ p.1 - s) * P.J p (Q.D s p.1)
  hA := Q.smooth_factor.mul (P.hI.comp (contDiff_fst.prodMk Q.smooth_tensor))
  hB := Q.smooth_factor.mul (P.hJ.comp (contDiff_fst.prodMk Q.smooth_tensor))
  A_deg d p s := congrArg ((Q.τ p.1 - s) * ·) (P.iD d p (Q.D s p.1))
  B_deg d p s := by
    change (Q.τ p.1 - s) * P.J (dilate d p) (Q.D s p.1) = _
    rw [P.jD]
    ring
  A_endpoint _ := by simp
  B_endpoint _ := by simp

def baseI (B : Residual) (θ : Voltage := uncharged) : InfiniteTerm θ :=
  InfiniteTerm.first (fun s p => P.I p (B.D (s,p.1)))
    ((Controlled.static P.hI).comp ((Controlled.static contDiff_id).prod
      (B.controlled.comp (Controlled.static contDiff_fst)))) (fun d p s => P.iD d p (B.D (s,p.1))) θ

def baseJ (B : Residual) (θ : Voltage := uncharged) : InfiniteTerm θ :=
  InfiniteTerm.second (fun s p => P.J p (B.D (s,p.1)))
    ((Controlled.static P.hJ).comp ((Controlled.static contDiff_id).prod
      (B.controlled.comp (Controlled.static contDiff_fst)))) (fun d p s => P.jD d p (B.D (s,p.1))) θ

def layerI (Q : Shape) : Term uncharged := Term.first (τ := 0) (.inl rfl) (P.profile Q)
def layerJ (Q : Shape) : Term uncharged := Term.second uncharged 0 (P.profile Q)


def center (B : Residual) (a : ℝ) (p : Arg) :=
  (P.baseI B).corr a p + (P.baseJ B).corr a p

def correction (Q : Shape) (a : ℝ) (p : Arg) :=
  (P.layerI Q).corr a p + (P.layerJ Q).corr a p

def total (A : Layers) (a : ℝ) (p : Arg) :=
  P.center A.B a p + ∑ i, P.correction (A.P i) a p

def Admits (l : ℝ) (q : ℝ → Arg → ℝ) :=
  ∃ m, 0 ≤ m ∧ ∃ K : Kernel uncharged l m, K.Q = q

lemma Admits.add {l : ℝ} {f g : ℝ → Arg → ℝ} (hf : Admits l f) (hg : Admits l g) :
    Admits l (fun a p => f a p + g a p) := by
  obtain ⟨m,hm,F,hF⟩ := hf
  obtain ⟨n,hn,G,hG⟩ := hg
  exact ⟨m+n, add_nonneg hm hn,F.add G,by simp only [Kernel.add,hF,hG]⟩

lemma Admits.sum {ι : Type*} {l : ℝ} {f : ι → ℝ → Arg → ℝ}
    (s : Finset ι) (hf : ∀ i, Admits l (f i)) :
    Admits l (fun a p => ∑ i ∈ s, f i a p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,le_rfl,⟨fun _ _ => 0,fun _ _ _ => continuousAt_const,
      fun _ _ _ => contDiffAt_const,by simp,by simp⟩,rfl⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih


lemma admits (A : Layers) {l : ℝ} (hl : 0 < l) : Admits l (P.total A) := by
  exact Admits.add
    (Admits.add ((P.baseI A.B).kernel l) ((P.baseJ A.B).kernel l))
    (Admits.sum (f := fun i => P.correction (A.P i)) Finset.univ fun i =>
      Admits.add ((P.layerI (A.P i)).kernel hl) ((P.layerJ (A.P i)).kernel hl))

lemma both_admit (A : Layers) {l : ℝ} (hl : 0 < l) :
    ∃ m, 0 ≤ m ∧ ∃ F G : Kernel uncharged l m,
      F.Q = trace.total A ∧ G.Q = twist.total A := by
  obtain ⟨r,hr,R,hR⟩ := trace.admits A hl
  obtain ⟨i,_,I,hI⟩ := twist.admits A hl
  exact ⟨max r i,hr.trans (le_max_left _ _),R.enlarge (le_max_left _ _),
    I.enlarge (le_max_right _ _),hR,hI⟩

end Probe

end RN


end

end NullPenrose.ShearedFit
