module

public import NullPenrose.ShearedComplete.D3Superposition

/-!
# The unfrozen comparison kernels on the Banach space of sky fields

The affine argument map evaluates the scale and the three ambient components
of the impact.  Its derivative leaves the point on the sky fixed.  The
normalized integrals, delay and length are continuously differentiable
throughout the open subcritical domain, including fields with zeros.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff

open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open Function

noncomputable section

def variation : (ℝ × Fld) →L[ℝ] C(Sph,ℝ × Arg) where
  toFun z := ⟨fun x => (z.1,0,WithLp.ofLp (z.2 x)),continuous_const.prodMk
    (continuous_const.prodMk ((PiLp.continuous_ofLp 2 _).comp z.2.continuous))⟩
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.fst.prodMk (continuous_const.prodMk
      ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.snd.eval continuous_snd)))

def argument (z : ℝ × Fld) : C(Sph,ℝ × Arg) :=
  variation z + ⟨fun x => (0,pt x,0),continuous_const.prodMk
    (continuous_pt.prodMk continuous_const)⟩

theorem argument_apply (z : ℝ × Fld) (x : Sph) :
    argument z x = (z.1,pt x,WithLp.ofLp (z.2 x)) := by
  simp [argument,variation]

theorem argument_derivative (z : ℝ × Fld) : HasFDerivAt argument variation z :=
  variation.hasFDerivAt.add_const _

def admissible (θ : Voltage) : Set (ℝ × Fld) :=
  {z | ∀ x : Sph, Sub θ z.1 (impact (pt x,WithLp.ofLp (z.2 x)))}

variable {θ : Voltage} {z : ℝ × Fld}

def localDomain (θ : Voltage) : Set (ℝ × Arg) := {w | Sub θ w.1 (impact w.2)}

theorem local_open (θ : Voltage) : IsOpen (localDomain θ) :=
  isOpen_iff_mem_nhds.mpr fun _ hw => Term.subnear hw

theorem domain_iff :
    z ∈ admissible θ ↔ range (argument z) ⊆ localDomain θ := by
  constructor
  · rintro hz _ ⟨x,rfl⟩
    rw [argument_apply]
    exact hz x
  intro h x
  have H := h (mem_range_self x)
  rw [argument_apply] at H
  exact H

theorem admissible_open (θ : Voltage) : IsOpen (admissible θ) := by
  have hc : Continuous argument :=
    continuous_iff_continuousAt.mpr fun z => (argument_derivative z).continuousAt
  rw [show admissible θ = argument ⁻¹' {f : C(Sph,ℝ × Arg) | range f ⊆ localDomain θ}
    from Set.ext fun _ => domain_iff]
  exact (ContinuousMap.isOpen_setOfPred_range_subset (local_open θ)).preimage hc

/-- A single Banach-space representative on the whole subcritical domain,
with the pointwise formula for its values and its Fréchet differential. -/
def Regular (θ : Voltage) (Q : ℝ → Arg → ℝ) : Prop :=
  ∃ R : ℝ × Fld → SF, ContDiffOn ℝ 1 R (admissible θ) ∧
    ∀ z ∈ admissible θ,
      (∀ x, R z x = Q z.1 (pt x,WithLp.ofLp (z.2 x))) ∧
      ∀ v x, fderiv ℝ R z v x = fderiv ℝ Q.uncurry (argument z x) (variation v x)

theorem regular {Q : ℝ → Arg → ℝ}
    (h : ∀ a p, Sub θ a (impact p) → ContDiffAt ℝ 2 Q.uncurry (a,p)) :
    Regular θ Q := by
  obtain ⟨P,hP,he⟩ := Superposition.superpose (S := Sph) (g := Q.uncurry) (local_open θ)
    (fun _ hp => (h _ _ hp).of_le (by norm_num))
  have ha : ContDiff ℝ 1 argument := variation.contDiff.add contDiff_const
  refine ⟨P ∘ argument,hP.comp ha.contDiffOn (fun _ hz => domain_iff.mp hz),?_⟩
  intro z hz
  have hZ := domain_iff.mp hz
  obtain ⟨hv,hd⟩ := he (argument z) hZ
  constructor
  · intro x
    rw [comp_apply,hv,argument_apply]
    rfl
  intro v x
  have hdP := (hP.contDiffAt
    ((ContinuousMap.isOpen_setOfPred_range_subset (local_open θ)).mem_nhds hZ)).differentiableAt
      one_ne_zero
  rw [fderiv_comp z hdP (argument_derivative z).differentiableAt,(argument_derivative z).fderiv]
  exact hd (variation v) x

theorem delay (θ : Voltage) : Regular θ (fun a p => c θ a (impact p)) := by
  refine regular fun a p h => ?_
  exact h.smooth_c.comp (a,p) (contDiffAt_fst.prodMk
    (smooth_impact.contDiffAt.comp (a,p) contDiffAt_snd))

theorem length (θ : Voltage) : Regular θ (fun a p => Lker θ a (impact p)) := by
  refine regular fun a p h => ?_
  exact h.smooth_L.comp (a,p) (contDiffAt_fst.prodMk
    (smooth_impact.contDiffAt.comp (a,p) contDiffAt_snd))

theorem complete (P : InfiniteTerm θ) : Regular θ P.corr :=
  regular fun _ _ h => P.joint_corr h

theorem finite (P : Term θ) : Regular θ P.corr :=
  regular fun _ _ h => P.smooth_corr h

theorem normalized (P : Probe) (A : Layers) : Regular uncharged (P.total A) :=
  regular fun _ _ h => P.joint_total A h

theorem moments (A : Layers) :
    Regular uncharged (Probe.trace.total A) ∧ Regular uncharged (Probe.twist.total A) :=
  ⟨normalized _ A,normalized _ A⟩

end

end NullPenrose.ShearedFit.RN.BanachFit
