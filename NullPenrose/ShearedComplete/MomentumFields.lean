module

public import NullPenrose.ShearedComplete.MomentumTail

/-!
# The physical current and its sky energy

Ambient representatives of the two one-sided connection traces and the matter covector
are restricted to the tangent planes. The only integrable majorant is the one for
`r² e` in the end hypothesis. The connection contribution is continuous in the sky
despite the possible discontinuities of the adapted frame and the connection across the
break. The tail integral is evaluated from the graph trace and momentum.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.RotRay

/-- The connection and matter fields. The outer branch is used strictly above the graph.
Its value on the graph is the outer trace. Ambient representatives of one-forms are
evaluated only on tangent vectors. -/
structure Fields where
  W : ℝ → V3 → V3
  Wout : ℝ → V3 → V3
  Jm : ℝ → V3 → V3
  e : ℝ → V3 → ℝ

namespace Fields

variable (F : Fields) (G : GraphCoframe)

def angular (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  project (G.Uhat ω) (F.W s (nVec ω.1 ω.2))

def outer (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  project (G.Uhat ω) (F.Wout s (nVec ω.1 ω.2))

def w (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  if s ≤ (G.ray ω).X.T then F.angular G ω s else F.outer G ω s

def j (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  project (G.Uhat ω) (F.Jm s (nVec ω.1 ω.2))

def energy (ω : ℝ × ℝ) (s : ℝ) : ℝ := F.e s (nVec ω.1 ω.2)

def energyDensity (ω : ℝ × ℝ) (s : ℝ) : ℝ := Dt (G.ray ω) s * F.energy ω s

/-- Continuity of each one-sided connection, the dominant energy condition,
the coordinate momentum constraint, graph connection matching, and the end
majorant for `r²e`. The inner and outer fields can be extended by their traces. -/
structure Admissible : Prop where
  hW : Continuous fun p : ℝ × (ℝ × ℝ) => F.W (max p.1 0) (nVec p.2.1 p.2.2)
  hWout : Continuous fun p : ℝ × (ℝ × ℝ) => F.Wout (max p.1 0) (nVec p.2.1 p.2.2)
  cone : ∀ ω, Cone (G.ray ω) (F.j G ω) (F.energy ω)
  law : ∀ ω, Law (G.ray ω) (G.d ω) (F.w G ω) (F.j G ω)
  trace : ∀ ω i, ((G.ray ω).X.T + (G.ray ω).X.u) *
      (F.outer G ω (G.ray ω).X.T i - F.angular G ω (G.ray ω).X.T i) =
    jump (G.ray ω) 0 i * G.slopeT ω 0 + jump (G.ray ω) 1 i * G.slopeT ω 1
  he : Measurable (Function.uncurry F.e)
  end_bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω, F.energyDensity G ω s ≤ g s

end Fields

namespace GraphCoframe

variable (G : GraphCoframe)

lemma T_continuous : Continuous fun ω : ℝ × ℝ => (G.ray ω).X.T := by
  simp only [G.graph]
  exact G.hT.continuous.comp continuous_nVec

lemma L_tail (ω : ℝ × ℝ) (s : ℝ) (h : (G.ray ω).X.T < s) : L (G.d ω s) = G.slopeU ω := by
  rw [d, ite_eq_right h.not_ge]
  ext i
  fin_cases i <;> simp [L, outerJet]



/-- Clamp the radius to the inner interval for continuous expressions on product spaces. -/
def clamp (s : ℝ) (ω : ℝ × ℝ) : ℝ := min (max s 0) (G.ray ω).X.T

lemma clamp_mem (s : ℝ) (ω : ℝ × ℝ) : G.clamp s ω ∈ Icc 0 (G.ray ω).X.T :=
  ⟨le_min (le_max_right _ _) (G.ray ω).X.hT.le, min_le_right _ _⟩

lemma clamp_eq (s : ℝ) (ω : ℝ × ℝ) (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.clamp s ω = s := by rw [clamp, max_eq_left hs.1, min_eq_left hs.2]

lemma clamp_continuous : Continuous (Function.uncurry G.clamp) :=
  (continuous_fst.max continuous_const).min (G.T_continuous.comp continuous_snd)

lemma Dt_continuous : Continuous fun p : ℝ × (ℝ × ℝ) => Dt (G.ray p.2) (max p.1 0) := by
  have hc := G.determinant_continuous G.clamp_continuous continuous_snd
    (fun p => G.clamp_mem _ p.2)
  have hd : Continuous fun p : ℝ × (ℝ × ℝ) => (max p.1 0 + (G.ray p.2).X.u) ^ 2 :=
    ((continuous_fst.max continuous_const).add (G.u_continuous.comp continuous_snd)).pow 2
  let S : Set (ℝ × (ℝ × ℝ)) := {p | max p.1 0 ≤ (G.ray p.2).X.T}
  let R : Set (ℝ × (ℝ × ℝ)) := {p | (G.ray p.2).X.T ≤ max p.1 0}
  have hcover : S ∪ R = univ := eq_univ_of_forall fun p => le_total (max p.1 0) (G.ray p.2).X.T
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed (hc.continuousOn.congr ?_) (hd.continuousOn.congr ?_)
    (isClosed_le (continuous_fst.max continuous_const) (G.T_continuous.comp continuous_snd))
    (isClosed_le (G.T_continuous.comp continuous_snd) (continuous_fst.max continuous_const))
  · intro p hp
    simp only [Function.uncurry, clamp, min_eq_left (show max p.1 0 ≤ (G.ray p.2).X.T from hp)]
  · intro p hp
    change Dt (G.ray p.2) (max p.1 0) = _
    rw [Dt_eq, ← (G.ray p.2).X.r_sq (le_max_right _ _), (G.ray p.2).X.r_tail hp]

end GraphCoframe

namespace Fields

variable (F : Fields) (G : GraphCoframe)

/-- Continuous extension of the inner kinetic density, computed in the polar frame. -/
def compactEnergy (s : ℝ) (ω : ℝ × ℝ) : ℝ :=
  let t := G.clamp s ω
  let A := innerMap G.u G.T G.D t (nVec ω.1 ω.2)
  let v := F.W (max s 0) (nVec ω.1 ω.2)
  ((A (eθ ω.1 ω.2) ⬝ᵥ v) ^ 2 + (A (eφ ω.1 ω.2) ⬝ᵥ v) ^ 2) / Dt (G.ray ω) t

lemma kinetic_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    kinetic (G.ray ω) (F.w G ω) s = F.compactEnergy G s ω := by
  unfold compactEnergy
  rw [G.clamp_eq s ω hs, max_eq_left hs.1]
  exact (G.realize ω s hs).kinetic_eq (G.ray ω) rfl (by rw [w, ite_eq_left hs.2]; rfl)

lemma w_out (ω : ℝ × ℝ) (s : ℝ) (hs : (G.ray ω).X.T < s) :
    F.outer G ω s = F.w G ω s := by rw [w, ite_eq_right hs.not_ge]

namespace Admissible

variable {F G} (h : F.Admissible G)
include h

lemma outer_cont (ω : ℝ × ℝ) (i : Fin 2) :
    ContinuousOn (fun s => F.outer G ω s i) (Ici (G.ray ω).X.T) := by
  have hc : Continuous fun s => F.Wout (max s 0) (nVec ω.1 ω.2) :=
    h.hWout.comp (continuous_id.prodMk (continuous_const (y := ω)))
  refine (hc.dotProduct (continuous_const (y := G.Uhat ω i))).continuousOn.congr ?_
  intro s hs
  simp only [outer, project, max_eq_left ((G.ray ω).X.hT.le.trans hs)]

lemma connection (ω : ℝ × ℝ) : G.Connection ω (F.w G ω) := by
  refine ⟨?_, F.outer G ω, h.outer_cont ω, F.w_out G ω, ?_⟩
  · intro i
    have hc : Continuous fun s => F.W (max s 0) (nVec ω.1 ω.2) :=
      h.hW.comp (continuous_id.prodMk (continuous_const (y := ω)))
    refine (hc.dotProduct (continuous_const (y := G.Uhat ω i))).continuousOn.congr ?_
    intro s hs
    simp only [w, angular, project, ite_eq_left hs.2, max_eq_left hs.1]
  · intro i
    rw [w, ite_eq_left le_rfl]
    exact h.trace ω i

lemma compact_cont : Continuous (Function.uncurry (F.compactEnergy G)) := by
  have hc := G.map_continuous G.clamp_continuous continuous_snd
  have ht := continuous_eθ.comp (continuous_snd : Continuous (@Prod.snd ℝ (ℝ × ℝ)))
  have hp := continuous_eφ.comp (continuous_snd : Continuous (@Prod.snd ℝ (ℝ × ℝ)))
  have hd := G.determinant_continuous G.clamp_continuous continuous_snd
    (fun p => G.clamp_mem _ p.2)
  exact ((((hc.clm_apply ht).dotProduct h.hW).pow 2).add
    (((hc.clm_apply hp).dotProduct h.hW).pow 2)).div hd
    fun p => (Dt_pos (G.ray p.2) (G.clamp_mem _ p.2).1).ne'


lemma trace_cont : Continuous fun ω : ℝ × ℝ => F.Wout (G.ray ω).X.T (nVec ω.1 ω.2) := by
  have h0 : Continuous fun ω : ℝ × ℝ => F.Wout (max (G.ray ω).X.T 0) (nVec ω.1 ω.2) :=
    h.hWout.comp (G.T_continuous.prodMk continuous_id)
  simpa only [max_eq_left (G.ray _).X.hT.le] using h0

lemma trace_square_cont : Continuous fun ω : ℝ × ℝ =>
    tailEnergy ((G.ray ω).X.T + (G.ray ω).X.u)
      (F.outer G ω (G.ray ω).X.T) (G.slopeU ω) := by
  let v (ω : ℝ × ℝ) := F.Wout (G.ray ω).X.T (nVec ω.1 ω.2)
  let r (ω : ℝ × ℝ) := (G.ray ω).X.T + (G.ray ω).X.u
  let A (ω : ℝ × ℝ) := fderiv ℝ G.u (nVec ω.1 ω.2)
  have hr : Continuous r := G.T_continuous.add G.u_continuous
  have hv : Continuous v := h.trace_cont
  have hA : Continuous A := (G.hu.continuous_fderiv one_ne_zero).comp continuous_nVec
  have ht := hv.dotProduct continuous_eθ
  have hp := hv.dotProduct continuous_eφ
  have hθ := hA.clm_apply continuous_eθ
  have hφ := hA.clm_apply continuous_eφ
  have hdot : ∀ (p z : V3), dotCLM p z = p ⬝ᵥ z := fun p z => dotProduct_comm z p
  have hw : Continuous fun ω : ℝ × ℝ =>
      (F.outer G ω (G.ray ω).X.T 0) ^ 2 + (F.outer G ω (G.ray ω).X.T 1) ^ 2 := by
    refine ((ht.pow 2).add (hp.pow 2)).congr (fun ω => ?_)
    have hh := square_rot G.b ω.1 ω.2 (dotCLM (v ω))
    simp only [hdot] at hh
    exact hh.symm
  have hu : Continuous fun ω : ℝ × ℝ =>
      (G.slopeU ω 0) ^ 2 + (G.slopeU ω 1) ^ 2 :=
    ((hθ.pow 2).add (hφ.pow 2)).congr fun ω => (square_rot G.b ω.1 ω.2 (A ω)).symm
  have hwu : Continuous fun ω : ℝ × ℝ =>
      F.outer G ω (G.ray ω).X.T 0 * G.slopeU ω 0 +
      F.outer G ω (G.ray ω).X.T 1 * G.slopeU ω 1 := by
    refine ((ht.mul hθ).add (hp.mul hφ)).congr (fun ω => ?_)
    have hh := projection_rot G.b ω.1 ω.2 (dotCLM (v ω)) (A ω)
    simp only [hdot] at hh
    exact hh.symm
  exact (((hr.mul hw).sub hwu).add
    (hu.div hr (fun ω => (G.ray ω).X.hTu.ne'))).div_const 3

lemma compact_integral_cont : Continuous fun ω : ℝ × ℝ =>
    ∫ s in (0:ℝ)..(G.ray ω).X.T, F.compactEnergy G s ω := by
  have hh : Continuous (Function.uncurry fun ω s => F.compactEnergy G s ω) :=
    (h.compact_cont.comp (continuous_swap : Continuous (@Prod.swap (ℝ × ℝ) ℝ))).congr fun _ => rfl
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hh G.T_continuous

lemma kinetic_tail_eval (ω : ℝ × ℝ) :
    IntegrableOn (kinetic (G.ray ω) (F.w G ω)) (Ioi (G.ray ω).X.T) ∧
    (∫ s in Ioi (G.ray ω).X.T, kinetic (G.ray ω) (F.w G ω) s) =
      tailEnergy ((G.ray ω).X.T + (G.ray ω).X.u)
        (F.outer G ω (G.ray ω).X.T) (G.slopeU ω) :=
  kinetic_integral_tail _ (h.law ω) (h.cone ω) (G.L_tail ω) (h.outer_cont ω) (F.w_out G ω)

lemma kinetic_inner_integrable (ω : ℝ × ℝ) :
    IntegrableOn (kinetic (G.ray ω) (F.w G ω)) (Ioc 0 (G.ray ω).X.T) := by
  have hc : Continuous fun s => F.compactEnergy G s ω := h.compact_cont.uncurry_right ω
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun _ hs => (F.kinetic_eq G ω (Ioc_subset_Icc_self hs)).symm) measurableSet_Ioc

lemma kinetic_integrable (ω : ℝ × ℝ) :
    IntegrableOn (kinetic (G.ray ω) (F.w G ω)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (G.ray ω).X.hT.le]
  exact (h.kinetic_inner_integrable ω).union (h.kinetic_tail_eval ω).1

/-- The square of the connection has a continuous radial integral, including at the
zeros of the impact field. -/
theorem kinetic_continuous : Continuous fun ω : ℝ × ℝ =>
    ∫ s in Ioi (0:ℝ), kinetic (G.ray ω) (F.w G ω) s := by
  refine (h.compact_integral_cont.add h.trace_square_cont).congr (fun ω => ?_)
  have hs := (G.ray ω).X.hT.le
  rw [Pi.add_apply, ← Ioc_union_Ioi_eq_Ioi hs,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h.kinetic_inner_integrable ω) (h.kinetic_tail_eval ω).1,
    (h.kinetic_tail_eval ω).2, intervalIntegral.integral_of_le hs]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun _ ht =>
    (F.kinetic_eq G ω (Ioc_subset_Icc_self ht)).symm


/-! ## Matter and the full energy -/

lemma energy_measurable :
    Measurable fun p : ℝ × (ℝ × ℝ) => F.energyDensity G p.2 (max p.1 0) :=
  G.Dt_continuous.measurable.mul
    (h.he.comp (((measurable_fst.max measurable_const).prodMk
      (continuous_nVec.comp continuous_snd).measurable)))

lemma energy_nonneg (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ F.energyDensity G ω s :=
  mul_nonneg (Dt_pos _ hs).le (h.cone ω s hs).1

lemma energy_integrable (ω : ℝ × ℝ) : IntegrableOn (F.energyDensity G ω) (Ioi 0) := by
  obtain ⟨g, hg, hbound⟩ := h.end_bound
  have hm : Measurable (fun s : ℝ => (s, ω)) := measurable_id.prodMk measurable_const
  have hcomp := h.energy_measurable.comp hm
  simp only [Function.comp_def] at hcomp
  refine Integrable.mono' hg (hcomp.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [max_eq_left (le_of_lt hs)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (h.energy_nonneg ω (le_of_lt hs))]
    exact hbound s hs ω

lemma energy_integral_integrable :
    Integrable (fun ω => ∫ s in Ioi (0:ℝ), F.energyDensity G ω s) skyProb := by
  obtain ⟨g, hg, hbound⟩ := h.end_bound
  have hi : Integrable (fun p : ℝ × (ℝ × ℝ) => F.energyDensity G p.2 (max p.1 0))
      ((volume.restrict (Ioi 0)).prod skyProb) := by
    refine (hg.comp_fst skyProb).mono' h.energy_measurable.aestronglyMeasurable ?_
    have hs : ∀ᵐ p ∂((volume.restrict (Ioi (0:ℝ))).prod skyProb), 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hs] with p hp
    rw [max_eq_left hp.le, Real.norm_of_nonneg (h.energy_nonneg _ hp.le)]
    exact hbound _ hp p.2
  refine hi.integral_prod_right.congr (Eventually.of_forall fun ω => ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => by rw [max_eq_left (le_of_lt hs)]

lemma flat_integrable (ω : ℝ × ℝ) :
    IntegrableOn (flat (G.ray ω) (F.w G ω) (F.energy ω)) (Ioi 0) :=
  (h.kinetic_integrable ω).add (h.energy_integrable ω)

lemma flat_integral_integrable :
    Integrable (fun ω =>
      ∫ s in Ioi (0:ℝ), flat (G.ray ω) (F.w G ω) (F.energy ω) s) skyProb := by
  refine ((integrable_skyProb h.kinetic_continuous.continuousOn).add
    h.energy_integral_integrable).congr (Eventually.of_forall fun ω => ?_)
  exact (integral_add (h.kinetic_integrable ω) (h.energy_integrable ω)).symm

lemma current_integrable (ω : ℝ × ℝ) :
    IntegrableOn (current (G.ray ω) (F.w G ω) (F.j G ω) (F.energy ω)) (Ioi 0) :=
  integrable_current _ _ _ _ _ (h.cone ω) (h.law ω)
    (h.flat_integrable ω) (G.xLie_integrable ω)

end Admissible

/-- The connection and matter densities contribute to the physical energy. -/
def flatRay (ω : ℝ × ℝ) : ℝ :=
  ∫ s in Ioi (0:ℝ), flat (G.ray ω) (F.w G ω) (F.energy ω) s

/-- The current square in the comparison identity. -/
def currentRay (ω : ℝ × ℝ) : ℝ :=
  ∫ s in Ioi (0:ℝ), current (G.ray ω) (F.w G ω) (F.j G ω) (F.energy ω) s

namespace Admissible

variable {F G} (h : F.Admissible G)
include h

lemma currentRay_nonneg (ω : ℝ × ℝ) : 0 ≤ F.currentRay G ω :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => current_nonneg _ _ _ _ (h.cone ω) hs

lemma pairing (ω : ℝ × ℝ) :
    F.currentRay G ω - (G.ray ω).Xi - (G.ray ω).lin = F.flatRay G ω - G.paired ω :=
  radial_pairing _ _ _ _ _ (h.cone ω) (h.law ω) (G.joint ω (h.connection ω))
    (h.flat_integrable ω) (G.xLie_integrable ω) (G.hd_tail ω)

lemma mixed_integrable :
    Integrable (fun ω => F.currentRay G ω - (G.ray ω).Xi - (G.ray ω).lin) skyProb :=
  (h.flat_integral_integrable.sub G.pairing_zero.1).congr
    (Eventually.of_forall fun ω => (h.pairing ω).symm)

/-- Global angular transport follows from the physical momentum equations, including
the matter covector and the graph jump. -/
theorem transport :
    (∫ ω, F.flatRay G ω ∂skyProb) =
      ∫ ω, (F.currentRay G ω - (G.ray ω).Xi - (G.ray ω).lin) ∂skyProb := by
  have hi : Integrable (F.flatRay G) skyProb := h.flat_integral_integrable
  simp_rw [h.pairing]
  rw [integral_sub hi G.pairing_zero.1, G.pairing_zero.2, sub_zero]

end Admissible

end Fields

end

end NullPenrose.Characteristic.Momentum
