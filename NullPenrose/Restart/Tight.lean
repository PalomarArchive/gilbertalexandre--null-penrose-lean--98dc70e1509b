module

public import NullPenrose.Restart.Balance

/-!
# Equality on a round optical sheet

Once the volume or the comparison identity fixes the two endpoint radii,
the conserved electric flux leaves no room in the observation for pressure,
connection energy, magnetic energy, or variation in the radial field.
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

variable {S : Physical} {H : V3 → ℝ} {A : Current} {Q ν s : ℝ}

namespace Current.Coulomb

variable (h : A.Coulomb S H) (e : A.Electric S Q) (r : RoundRadii S)
include h e r

theorem round_lower (s : ℝ) (hs : 0 ≤ s) :
    Q ^ 2 / (s + S.aC) ^ 2 ≤ A.average S s := by
  rw [← r.rms_eq]
  exact h.flux e s hs

theorem round_integral :
    Q ^ 2 / S.aC ≤ ∫ s in Ioi (0:ℝ), A.average S s := by
  obtain ⟨hi,he⟩ := integral_Ioi_coulomb (Q := Q) (T := 0) (aC := S.aC)
    (by simpa using S.aC_pos)
  rw [zero_add] at he
  rw [← he]
  exact setIntegral_mono_on hi h.price_level measurableSet_Ioi
    fun t ht => h.round_lower e r t (le_of_lt ht)

lemma tight (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC) :
    ChargedPenrose.ae ν Q ≤ S.aC ∧ pressure S = 0 ∧
      (∫ s in Ioi (0:ℝ), A.average S s) = Q ^ 2 / S.aC := by
  have hb := h.measured_average ν
  rw [r.volume,heq] at hb
  have hu : (∫ ω, (S.X ω).u ∂skyProb) = S.aC := by simp [r.delay]
  rw [hu] at hb
  have hm := mCharged_isLeast (Q := Q) S.aC_pos hν
  have hp : 2 * mCharged ν Q S.aC ≤ phiQ ν Q S.aC := hm.1.2 ⟨_,le_rfl,rfl⟩
  have hi := h.round_integral e r
  have hn := pressure_nonneg S
  have he : phiQ ν Q S.aC = 2 * mCharged ν Q S.aC :=
    le_antisymm (by rw [phiQ]; linarith) hp
  have hx := hm.2 _ le_rfl he
  refine ⟨(le_max_right _ _).trans hx.ge,?_⟩
  rw [phiQ] at he
  constructor <;> linarith

lemma average_eq (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))),
      A.average S s = Q ^ 2 / (s + S.aC) ^ 2 := by
  obtain ⟨hi,he⟩ := integral_Ioi_coulomb (Q := Q) (T := 0) (aC := S.aC)
    (by simpa using S.aC_pos)
  have hl : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))),
      0 ≤ A.average S s - Q ^ 2 / (s + S.aC) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_nonneg.mpr (h.round_lower e r t (le_of_lt ht))
  have hm : IntegrableOn (fun s => A.average S s - Q ^ 2 / (s + S.aC) ^ 2) (Ioi 0) :=
    h.price_level.sub hi
  have hz := (integral_eq_zero_iff_of_nonneg_ae hl hm).mp (by
    rw [integral_sub (show IntegrableOn (A.average S) (Ioi 0) MeasureTheory.volume from h.price_level) hi,
      (h.tight e r hν heq).2.2,he,zero_add,sub_self])
  filter_upwards [hz] with t ht
  exact sub_eq_zero.mp ht


/-- Complete the square against the conserved electric flux. -/
def gap (A : Current) (S : Physical) (Q s : ℝ) (ω : Angle) :=
  A.price S 0 ω s + Q ^ 2 / (s + S.aC) ^ 2 -
    (2 * Q / (s + S.aC) ^ 2) * ((S.X ω).r s ^ 2 * A.electric (s,sky ω))

omit h e in
lemma gap_eq (A : Current) (Q : ℝ) (hs : 0 ≤ s) (ω : Angle) :
    gap A S Q s ω = kinetic S 0 ω s +
      (s + S.aC) ^ 2 * (A.e S 0 ω s - A.electric (s,sky ω) ^ 2) +
      (s + S.aC) ^ 2 * (A.electric (s,sky ω) - Q / (s + S.aC) ^ 2) ^ 2 := by
  have hp := add_pos_of_nonneg_of_pos hs S.aC_pos
  rw [gap,price,volume,zero_add,r.radius _ hs]
  field_simp
  ring

omit h in
lemma gap_nonneg (hs : 0 ≤ s) (ω : Angle) : 0 ≤ gap A S Q s ω := by
  rw [gap_eq r A Q hs]
  have hk : 0 ≤ kinetic S 0 ω s := by unfold kinetic volume; positivity
  exact add_nonneg (add_nonneg hk
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (e.bound _ _ hs))))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma gap_zero (hs : 0 ≤ s) (hp : A.average S s = Q ^ 2 / (s + S.aC) ^ 2) :
    ∀ᵐ ω ∂skyProb, gap A S Q s ω = 0 := by
  have hi := h.level_cost hs
  have hf := (h.electric_flux e hs).const_mul (2 * Q / (s+S.aC)^2)
  have hsum : Integrable (fun ω => A.price S 0 ω s + Q ^ 2 / (s + S.aC) ^ 2) skyProb :=
    hi.add (integrable_const _)
  have hg : Integrable (gap A S Q s) skyProb := hsum.sub hf
  apply (integral_eq_zero_iff_of_nonneg (gap_nonneg e r hs) hg).mp
  unfold gap
  rw [integral_sub hsum hf,integral_add hi (integrable_const _),
    integral_const_mul,e.conserved _ hs,integral_const,probReal_univ,one_smul]
  change A.average S s + _ - _ = _
  rw [hp]
  ring


omit h e r in
lemma zero_of_sq_P {M : M2} {v : Plane} (hm : M.det ≠ 0) (hs : sq (P M v) ≤ 0) :
    v = 0 := by
  have hp0 : P M v 0 = 0 := by unfold sq at hs; nlinarith [sq_nonneg (P M v 1)]
  have hp1 : P M v 1 = 0 := by unfold sq at hs; nlinarith [sq_nonneg (P M v 0)]
  apply P_injective hm
  ext i
  fin_cases i
  · rw [Fin.zero_eta,hp0]; simp [P]
  · rw [Fin.mk_one,hp1]; simp [P]

omit h in
theorem zero_cases (hs : 0 ≤ s) {ω : Angle} (hg : gap A S Q s ω = 0) :
    w S 0 ω s = 0 ∧ A.electric (s,sky ω) = Q / (s + S.aC) ^ 2 ∧
    A.e S 0 ω s = (Q / (s + S.aC) ^ 2) ^ 2 := by
  have hp := sq_pos_of_pos (add_pos_of_nonneg_of_pos hs S.aC_pos)
  have hk : 0 ≤ kinetic S 0 ω s := by unfold kinetic volume; positivity
  have hn := mul_nonneg hp.le (sub_nonneg.mpr (e.bound ω s hs))
  have ht := mul_nonneg hp.le (sq_nonneg (A.electric (s,sky ω) - Q / (s + S.aC) ^ 2))
  rw [gap_eq r A Q hs] at hg
  have hz : kinetic S 0 ω s = 0 := by linarith
  have he : (s + S.aC) ^ 2 * (A.e S 0 ω s - A.electric (s,sky ω) ^ 2) = 0 := by linarith
  have hf : (s + S.aC) ^ 2 * (A.electric (s,sky ω) - Q / (s + S.aC) ^ 2) ^ 2 = 0 := by
    linarith
  have hP := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_left hp.ne'))
  refine ⟨?_,hP, (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')).trans
    (congrArg (· ^ 2) hP)⟩
  have hd : volume S 0 ω s ≠ 0 := by rw [volume,zero_add,r.radius _ hs]; exact hp.ne'
  simp only [kinetic,zero_add] at hz
  exact zero_of_sq_P (det_E_pos (S.X ω) hs).ne'
    ((div_eq_zero_iff.mp hz).resolve_right hd).le

theorem flux_fields (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))), ∀ᵐ ω ∂skyProb,
      w S 0 ω s = 0 ∧ A.electric (s,sky ω) = Q / (s + S.aC) ^ 2 ∧
      A.e S 0 ω s = (Q / (s + S.aC) ^ 2) ^ 2 := by
  filter_upwards [h.average_eq e r hν heq,ae_restrict_mem measurableSet_Ioi] with t ht hs
  filter_upwards [h.gap_zero e r (le_of_lt hs) ht] with ω hω
  exact zero_cases e r (le_of_lt hs) hω


omit h e r in
theorem pressure_zero (hp : pressure S = 0) (x : V3) (hx : x ∈ S2) : S.p x = 0 := by
  obtain ⟨ω,hω,rfl⟩ := exists_skyDomain_nVec hx
  have he : ∀ᵐ η ∂skyProb, (S.X η).r 0 ^ 2 * S.p (sky η) = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun _ => mul_nonneg (sq_nonneg _) (S.hp _ (nVec_dot_self _ _)))
      (pressure_integrable S)).mp hp
  have ha : ∀ᵐ η ∂skyProb, S.p (sky η) = 0 := by
    filter_upwards [he] with η hη
    exact (mul_eq_zero.mp hη).resolve_left (pow_ne_zero _ ((S.X η).r_pos le_rfl).ne')
  exact eqOn_skyDomain_of_ae (S.hpc.comp continuous_nVec).continuousOn ha ω hω

omit h e r in
/-- A continuous interior representative is determined up to and including
the graph, even if its value on the exterior branch is different. -/
theorem extend_inner {F : ℝ → Angle → ℝ}
    (hs : ∀ t, Continuous (F t))
    (ht : ∀ ω, ContinuousOn (fun t => F t ω) (Icc 0 (S.X ω).T))
    (hz : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))),
      ∀ᵐ ω ∂skyProb, t < (S.X ω).T → F t ω = 0)
    {ω : Angle} (hω : ω ∈ skyDomain) (hm : s ∈ Icc 0 (S.X ω).T) : F s ω = 0 := by
  have h : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioo 0 (S.X ω).T)), F t ω = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (show Ioo 0 (S.X ω).T ⊆ Ioi 0 from fun _ hh => hh.1) hz]
      with t ht' htz
    have he : ∀ᵐ η ∂skyProb, max 0 ((S.X η).T - t) * F t η = 0 := by
      filter_upwards [htz] with η hη
      rcases lt_or_ge t (S.X η).T with hu | hu
      · rw [hη hu,mul_zero]
      · rw [max_eq_left (sub_nonpos.mpr hu),zero_mul]
    have hc : Continuous fun η => max 0 ((S.X η).T - t) * F t η :=
      (continuous_const.max ((T_cont S).sub continuous_const)).mul (hs t)
    exact (mul_eq_zero.mp (eqOn_skyDomain_of_ae hc.continuousOn he ω hω)).resolve_left
      (lt_of_lt_of_le (sub_pos.mpr ht'.2) (le_max_right _ _)).ne'
  have hf : EqOn (fun t => F t ω) (fun _ => 0) (Ioo 0 (S.X ω).T) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioo ((ht ω).mono Ioo_subset_Icc_self) continuousOn_const
  exact hf.of_subset_closure (ht ω) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (S.X ω).hT.ne]) hm


omit h e r in
theorem extend_sphere {F : Screen.Base → ℝ} {b : ℝ → ℝ}
    (hF : Continuous F) (hb : ContinuousOn b (Ici 0))
    (hz : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))),
      ∀ᵐ ω ∂skyProb, t < (S.X ω).T → F (t,sky ω) = b t)
    (ω : Angle) (hm : s ∈ Icc 0 (S.X ω).T) : F (s,sky ω) = b s := by
  obtain ⟨η,hη,hn⟩ := exists_skyDomain_nVec (nVec_dot_self ω.1 ω.2)
  have hu : s ∈ Icc 0 (S.X η).T := by rw [S.graph,hn,← S.graph ω]; exact hm
  have he : F (s,sky η) - b s = 0 := by
    refine extend_inner (F := fun t z => F (t,sky z) - b t)
      (fun _ => (hF.comp (continuous_const.prodMk continuous_nVec)).sub continuous_const)
      (fun _ => (hF.comp (continuous_id'.prodMk continuous_const)).continuousOn.sub
        (hb.mono Icc_subset_Ici_self)) ?_ hη hu
    filter_upwards [hz] with t ht
    filter_upwards [ht] with z hz'
    exact fun hzt => sub_eq_zero.mpr (hz' hzt)
  rw [sky,hn] at he
  exact sub_eq_zero.mp he

theorem connection_zero (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC)
    (ω : Angle) (hm : s ∈ Icc 0 (S.X ω).T) : components S.W ω s = 0 := by
  obtain ⟨η,hη,hn⟩ := exists_skyDomain_nVec (nVec_dot_self ω.1 ω.2)
  have hu : s ∈ Icc 0 (S.X η).T := by rw [S.graph,hn,← S.graph ω]; exact hm
  have he : components S.W η s = 0 := by
    ext i
    have hc (t : ℝ) : Continuous (fun z => components S.W z t i) := by
      have hv : Continuous (fun z => S.W t (sky z)) :=
        S.hW.continuous.comp (continuous_const.prodMk continuous_nVec)
      have ha : Continuous (fun z => axes z i) := by
        fin_cases i
        · exact continuous_eθ
        · exact continuous_eφ
      exact hv.dotProduct ha
    refine extend_inner (F := fun t z => components S.W z t i) hc
      (fun z => (((project_smooth S.hW (axes z) (sky z) i).continuous).continuousOn))
      ?_ hη hu
    filter_upwards [h.flux_fields e r hν heq] with t ht
    filter_upwards [ht] with z hz
    intro htz
    have hh := hz.1
    rw [w,zero_add,ite_eq_left htz] at hh
    exact congrFun hh i
  ext i
  have ht : axes ω i ⬝ᵥ sky η = 0 := by
    rw [sky,hn]
    fin_cases i
    · exact (axes_frame ω).hux
    · exact (axes_frame ω).hvx
  have hz := projection_zero (axes_frame η) he ht
  change S.W s (nVec η.1 η.2) ⬝ᵥ axes ω i = 0 at hz
  rw [hn] at hz
  exact hz

theorem energy_eq (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC)
    (ω : Angle) (hm : s ∈ Icc 0 (S.X ω).T) :
    S.e s (sky ω) = (Q / (s + S.aC) ^ 2) ^ 2 := by
  refine extend_sphere (F := S.e.uncurry) (b := fun t => (Q / (t + S.aC) ^ 2) ^ 2)
    S.he ?_ ?_ ω hm
  · exact (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun _ ht => pow_ne_zero _ (add_pos_of_nonneg_of_pos ht S.aC_pos).ne')).pow 2
  filter_upwards [h.flux_fields e r hν heq] with t ht
  filter_upwards [ht] with z hz
  intro htz
  have hh := hz.2.2
  rw [Current.e,zero_add,ite_eq_left htz] at hh
  exact hh


theorem tail_eq (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC) (ω : Angle) :
    H (sky ω) = Q ^ 2 := by
  obtain ⟨B,hB⟩ := isCompact_S2.bddAbove_image S.time.continuous.continuousOn
  have hb (η : Angle) : (S.X η).T ≤ B := by
    rw [S.graph]
    exact hB (mem_image_of_mem _ (nVec_dot_self _ _))
  let L := max B 0
  have : NeZero (MeasureTheory.volume.restrict (Ioi L)) := by
    constructor
    intro he
    have hf := congrArg (fun μ : Measure ℝ => μ univ) he
    simp [Real.volume_Ioi] at hf
  have he : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioi L)), ∀ᵐ η ∂skyProb,
      w S 0 η t = 0 ∧ A.electric (t,sky η) = Q / (t + S.aC) ^ 2 ∧
      A.e S 0 η t = (Q / (t + S.aC) ^ 2) ^ 2 :=
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_max_right _ _))
      (h.flux_fields e r hν heq)
  obtain ⟨t,ht,he'⟩ := ((ae_restrict_mem (measurableSet_Ioi (a := L))).and he).exists
  have hp := add_pos_of_nonneg_of_pos ((le_max_right B 0).trans (le_of_lt ht)) S.aC_pos
  have hz : ∀ᵐ η ∂skyProb, H (sky η) - Q ^ 2 = 0 := by
    filter_upwards [he'] with η hη
    have hu : (S.X η).T ≤ t := (hb η).trans ((le_max_left _ _).trans (le_of_lt ht))
    have ha := hη.2.2
    rw [Current.e,zero_add,ite_eq_right hu.not_gt,h.outside _ _ hu,r.delay,div_pow,← pow_mul] at ha
    exact sub_eq_zero.mpr ((div_left_inj₀ (pow_ne_zero 4 hp.ne')).mp ha)
  obtain ⟨η,hη,heq'⟩ := exists_skyDomain_nVec (nVec_dot_self ω.1 ω.2)
  have hc : Continuous fun η => H (sky η) - Q ^ 2 :=
    (h.continuous.comp continuous_nVec).sub continuous_const
  rw [sky,← heq']
  exact sub_eq_zero.mp (eqOn_skyDomain_of_ae hc.continuousOn hz η hη)


end Current.Coulomb

/-- Finite radial charged data in the given sky, with the Coulomb tail
evaluated on the moving terminal graph. -/
structure Radial (S : Physical) (H : V3 → ℝ) (Q : ℝ) : Prop extends RoundRadii S where
  pressure : ∀ x ∈ S2, S.p x = 0
  connection : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, components S.W ω s = 0
  energy : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, S.e s (sky ω) = (Q / (s + S.aC) ^ 2) ^ 2
  tail : ∀ ω, H (sky ω) = Q ^ 2

theorem Current.Coulomb.radial (h : A.Coulomb S H) (e : A.Electric S Q) (r : RoundRadii S)
    (hν : 0 ≤ ν) (heq : observed S H ν = mCharged ν Q S.aC) :
    ChargedPenrose.ae ν Q ≤ S.aC ∧ Radial S H Q := by
  have ht := h.tight e r hν heq
  exact ⟨ht.1,r,Current.Coulomb.pressure_zero ht.2.1,
    fun ω _ hs => h.connection_zero e r hν heq ω hs,fun ω _ hs => h.energy_eq e r hν heq ω hs,
    h.tail_eq e r hν heq⟩

end RN


end

end NullPenrose.ShearedFit
