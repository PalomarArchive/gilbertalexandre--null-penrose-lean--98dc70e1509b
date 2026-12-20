module

public import NullPenrose.ShearedComplete.D3Probe
public import NullPenrose.ShearedComplete.RadiationData

/-!
# Electromagnetic insertion in the complete angular kernel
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


namespace Radiation

variable (A : Radiation) (h : A.Regular) (θ : Voltage)

def pairing (B : Arg → V3) (s : ℝ) (p : Arg) := A.weighted s p.1 ⬝ᵥ B p

lemma smooth_pairing {B : Arg → V3} (hB : ContDiff ℝ 2 B) (h : A.Regular) :
    Controlled (A.pairing B) :=
  (Controlled.static (contDiff_dot (contDiff_fst (F := V3)) contDiff_snd)).comp
    ((h.bound.comp (Controlled.static contDiff_fst)).prod (Controlled.static hB))

def insert (B : Arg → V3) (hB : ContDiff ℝ 2 B)
    (hd : ∀ d p, B (dilate d p) = d • B p) : InfiniteTerm θ where
  A := A.pairing B
  W a y s := chargeWeight θ a y s / (1+s)
  G := Compact.third θ
  n := 1
  hA := A.smooth_pairing hB h
  hW h hs := (h.normalize (F := wY θ) (h.smooth_wY hs)).div
    (contDiffAt_const.add contDiffAt_snd.snd) (add_pos_of_pos_of_nonneg one_pos hs).ne'
  hG _ ht := Compact.smooth_third ht
  degree d p s := by rw [pairing,hd,dotProduct_smul,pow_one]; rfl
  compact h hs := h.reciprocal_current hs
  bounded := by
    refine ⟨4*rise θ,mul_nonneg (by norm_num) (rise_pos θ).le,fun {_ _} h =>
      ⟨_,(h.inverse_integral _).1,(h.inverse_integral _).2.le,fun _ hs => ?_⟩⟩
    rw [pow_one]
    exact h.current_uniform hs


/-- Tangential and rotated projections for the imaginary and real moments. -/
structure Projection where
  vector : Arg → V3
  smooth : ContDiff ℝ 2 vector
  hom : ∀ d p, vector (dilate d p) = d • vector p
  probe : Probe

def re : Projection :=
  ⟨fun p => p.1 ⨯₃ p.2,crossBL.isBoundedBilinearMap.contDiff,
    by intro d p; simp [dilate],Probe.trace⟩

def im : Projection := ⟨Prod.snd,contDiff_snd,fun _ _ => rfl,Probe.twist⟩

variable (B : Residual) (P : Projection)

def load : InfiniteTerm θ := A.insert h θ P.vector P.smooth P.hom

def sum (a : ℝ) (p : Arg) :=
  (P.probe.baseI B θ).corr a p + (P.probe.baseJ B θ).corr a p + (A.load h θ P).corr a p

lemma sum_kernel (l : ℝ) : ∃ m, 0 ≤ m ∧ ∃ K : Kernel θ l m, K.Q = A.sum h θ B P := by
  obtain ⟨m,hm,I,he⟩ := (P.probe.baseI B θ).kernel l
  obtain ⟨n,hn,J,hf⟩ := (P.probe.baseJ B θ).kernel l
  obtain ⟨k,hk,K,hg⟩ := (A.load h θ P).kernel l
  refine ⟨m+n+k,add_nonneg (add_nonneg hm hn) hk,(I.add J).add K,?_⟩
  ext a p
  simp only [Kernel.add,he,hf,hg,sum]


lemma both (l : ℝ) : ∃ m, 0 ≤ m ∧ ∃ F G : Kernel θ l m,
    F.Q = A.sum h θ B re ∧ G.Q = A.sum h θ B im := by
  obtain ⟨r,hr,R,hR⟩ := A.sum_kernel h θ B re l
  obtain ⟨i,_,I,hI⟩ := A.sum_kernel h θ B im l
  exact ⟨max r i,hr.trans (le_max_left _ _),R.enlarge (le_max_left _ _),
    I.enlarge (le_max_right _ _),hR,hI⟩

def adjustment (a : ℝ) (p : Arg) (s : ℝ) :=
  kY θ a (impact p) s * P.probe.I p (B.D (s,p.1)) +
    hY θ a (impact p) s * P.probe.J p (B.D (s,p.1)) +
    wY θ a (impact p) s * (A.star (s,p.1) ⬝ᵥ P.vector p)


variable {θ} {a : ℝ} {p : Arg}

lemma adjustment_int (hp : Sub θ a (impact p)) :
    IntegrableOn (A.adjustment θ B P a p) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), A.adjustment θ B P a p s) =
        2 * Lker θ a (impact p) * A.sum h θ B P a p := by
  have hi := (P.probe.baseI B θ).integrable hp
  have hj := (P.probe.baseJ B θ).integrable hp
  have hk := (A.load h θ P).integrable hp
  have he : A.adjustment θ B P a p =ᵐ[MeasureTheory.volume.restrict (Ioi (0:ℝ))]
      fun s => 2 * Lker θ a (impact p) *
        ((P.probe.baseI B θ).dens a p s + (P.probe.baseJ B θ).dens a p s +
          (A.load h θ P).dens a p s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h₁ := add_pos one_pos (mem_Ioi.mp hs)
    have hL := hp.L_pos
    simp only [adjustment,InfiniteTerm.dens,Probe.baseI,Probe.baseJ,InfiniteTerm.first,
      InfiniteTerm.second,load,insert,pairing,weighted,smul_dotProduct,smul_eq_mul,
      chargeWeight,isotropic,anisotropic]
    field_simp
  refine ⟨Integrable.congr (Integrable.const_mul ((hi.fun_add hj).fun_add hk) _) he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_add (hi.fun_add hj) hk,
    integral_add hi hj]
  rfl


lemma shift_int (hp : Sub θ a (impact p)) (u : ℝ) :
    IntegrableOn (fun s => (kY θ a (impact p) s + KY θ a (impact p) s) * (s+u)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), (kY θ a (impact p) s + KY θ a (impact p) s) * (s+u)) =
      2 + 2*Lker θ a (impact p)*(u-c θ a (impact p)) := by
  simp only [add_mul (kY θ a (impact p) _)]
  have hk := hp.integrableK u
  have hy := hp.integrableY u
  refine ⟨hk.fun_add hy,?_⟩
  change (∫ s in Ioi (0:ℝ), shiftedK θ a (impact p) u s + shiftedY θ a (impact p) u s) = _
  rw [integral_add hk hy]
  exact tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi 0 hk tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi 0 hy tendsto_id)) (hp.tends_sum u)

end Radiation

end RN


end

end NullPenrose.ShearedFit
