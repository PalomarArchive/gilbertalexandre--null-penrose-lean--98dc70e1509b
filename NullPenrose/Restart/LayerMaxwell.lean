module

public import NullPenrose.Restart.LayerRays

/-!
# A charged focusing layer on the physical sheet

Both Maxwell transport equations hold on the full finite sheet.
The only residual matter is the nonnegative null focusing density.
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

open scoped ContDiff

namespace Layer

namespace Parameters

open Maxwell NullPenrose.ShearedSkyTransport NullPenrose.SkyTransport

variable (L : Parameters) (q : ℝ)

def field : Field where
  p z := L.coulomb q z.1
  b _ := 0
  t _ := 0
  hp := (L.coulomb_smooth q).continuous.comp continuous_fst
  hb := continuous_const
  ht := contDiff_const
  tangent _ _ := zero_dotProduct _

theorem electric_density (η : Angle) {s : ℝ} (hs : s ∈ Icc 0 L.δ) :
    Field.density (L.physical q) (L.field q).p s (sky η) = q := by
  have hu : (L.physical q).q (s,sky η) = L.radius s ^ 2 :=
    ((L.physical q).q_eq η hs).trans (congrArg (· ^ 2) (L.ray_r hs.1))
  change (L.physical q).q (s,sky η) * (q / L.positive s ^ 2) = q
  rw [hu,L.positive_eq hs.1,mul_div_cancel₀ _ (pow_ne_zero _ (L.radius_pos hs.1).ne')]

theorem current_zero : current (L.field q).t = 0 := by
  funext t x
  simp [Maxwell.current,field]

theorem star_zero : (L.field q).star (L.physical q) = 0 := by
  funext z
  simp [Field.star,field]

theorem current_star_zero : current ((L.field q).star (L.physical q)) = 0 := by
  rw [L.star_zero]
  funext t x
  simp [Maxwell.current]

theorem residual_zero (z : Base) : (L.field q).remainingJ (L.physical q) z = 0 := by
  rw [Field.remainingJ,L.star_zero]
  change (0:V3) - (2:ℝ) • (_ • (0:V3) - _ • (0:V3)) = 0
  simp

theorem equations : (L.field q).Equations (L.physical q) where
  electric η s hs ht := by
    rw [L.current_star_zero]
    simp only [divZS,divD,Pi.zero_apply,fderiv_zero,zero_apply,zero_dotProduct,zero_add]
    apply (hasDerivAt_const s q).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs ht] with t h
    exact L.electric_density q η (Ioo_subset_Icc_self h)
  magnetic η s _ _ := by
    rw [L.current_zero]
    simp only [divZS,divD,Pi.zero_apply,fderiv_zero,zero_apply,zero_dotProduct,zero_add]
    simpa [Field.density,field] using hasDerivAt_const s (0:ℝ)
  dec η s hs := by
    have hj := L.density_nonneg hs.1
    simp only [Field.matterDEC,L.residual_zero,Field.normSq,
      show (L.field q).t (s,sky η) = 0 from rfl,show (L.field q).b (s,sky η) = 0 from rfl,
      show (L.field q).p (s,sky η) = L.coulomb q s from rfl,
      show (L.physical q).e s (sky η) = L.coulomb q s ^ 2 from rfl,
      show ((L.physical q).X η).j s = L.density s from rfl]
    simp [hj]


theorem charge : (L.field q).Q (L.physical q) = q := by
  rw [Field.Q]
  simp_rw [L.electric_density q _ ⟨le_rfl,L.hδ.le⟩]
  simp

theorem magnetic : (L.field q).magneticCharge (L.physical q) = 0 := by
  simp [Field.magneticCharge,Field.density,field]

theorem graph_electric (η : Angle) : (L.field q).ge (L.physical q) (sky η) = q := by
  rw [Field.ge,Field.trace,L.current_star_zero]
  change Field.density _ _ L.δ (sky η) + _ = _
  rw [L.electric_density q η ⟨L.hδ.le,le_rfl⟩]
  simp

theorem graph_magnetic (η : Angle) : (L.field q).gm (L.physical q) (sky η) = 0 := by
  rw [Field.gm,Field.trace,L.current_zero]
  simp [Field.density,field]

theorem graph_flux (η : Angle) : (L.field q).H (L.physical q) (sky η) = q ^ 2 := by
  rw [Field.H,L.graph_electric,L.graph_magnetic]
  simp


theorem flat_energy :
    (L.physical q).Estar2 = L.b + ∫ s in (0:ℝ)..L.δ, q ^ 2 / L.radius s ^ 2 := by
  have he (η : Angle) : (L.physical q).rayEnergy η =
      L.b + ∫ s in (0:ℝ)..L.δ, q ^ 2 / L.radius s ^ 2 := by
    rw [Physical.rayEnergy,Physical.flatPrice,L.outer_zero,
      show (L.physical q).p (nVec η.1 η.2) = 0 from rfl,mul_zero,add_zero,add_zero]
    exact congrArg (L.b + ·) (intervalIntegral.integral_congr_Ioo_of_le L.hδ.le
      (fun _ hs => L.cost_eq q η hs.1.le))
  simp [Physical.Estar2,he]

theorem volume_term :
    (L.physical q).fitted.volumeTerm =
      L.b ^ 3 + 3 * ∫ s in (0:ℝ)..L.δ, ((s + L.b)^2 - L.radius s ^ 2) := by
  let S := L.physical q
  have he (η : Angle) : (∫ s in (0:ℝ)..L.δ,
      ((s + L.b)^2 - S.fitted.rad s η.1 η.2 ^ 2)) =
      ∫ s in (0:ℝ)..L.δ, ((s + L.b)^2 - L.radius s ^ 2) := by
    refine intervalIntegral.integral_congr_Ioo_of_le L.hδ.le fun s hs => ?_
    have ht : s ∈ Icc 0 (S.fitted.ray η).X.T := Ioo_subset_Icc_self hs
    have hr : S.fitted.rad s η.1 η.2 = L.radius s := by
      rw [GraphCoframe.rad,S.fitted.r_eq η ht]
      exact (S.comparison_radius S.solution.trial η s).trans (L.ray_r hs.1.le)
    rw [hr]
  change (∫ η, L.b ^ 3 + 3 * (∫ s in (0:ℝ)..L.δ,
    ((s + L.b)^2 - S.fitted.rad s η.1 η.2 ^ 2)) ∂skyProb) = _
  simp [he]

theorem surcharge_eq :
    surcharge (L.physical q) ((L.field q).H (L.physical q)) = q ^ 2 / (L.δ + L.b) := by
  change (∫ η, (L.field q).H (L.physical q) (sky η) / (L.δ + L.b) ∂skyProb) = _
  simp [L.graph_flux]


theorem split :
    (∫ s in (0:ℝ)..L.δ, q ^ 2 / L.radius s ^ 2) + q ^ 2 / (L.δ + L.b) =
      q ^ 2 * ∫ s in Ioi (0:ℝ), 1 / L.radius s ^ 2 := by
  let f (s : ℝ) := q ^ 2 / L.radius s ^ 2
  have hc : ContinuousOn f (Icc 0 L.δ) := continuousOn_const.div
    (L.radius_smooth.continuous.continuousOn.pow 2)
    (fun _ hs => pow_ne_zero _ (L.radius_pos hs.1).ne')
  have hi : IntegrableOn f (Ioc 0 L.δ) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu : EqOn f (fun s => q ^ 2 / (s + L.b) ^ 2) (Ioi L.δ) :=
    fun _ hs => by simp only [f,L.radius_outer (le_of_lt hs)]
  obtain ⟨hj,he⟩ := integral_Ioi_coulomb (Q := q) (T := L.δ) (aC := L.b)
    (add_pos L.hδ (L.ha.trans_le L.hab))
  have hg : IntegrableOn f (Ioi L.δ) := hj.congr_fun hu.symm measurableSet_Ioi
  have hz : q ^ 2 / (L.δ + L.b) = ∫ s in Ioi L.δ, f s :=
    (setIntegral_congr_fun measurableSet_Ioi hu).trans he |>.symm
  have hf : q ^ 2 * (∫ s in Ioi (0:ℝ), 1 / L.radius s ^ 2) = ∫ s in Ioi (0:ℝ), f s := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by unfold f; ring
  rw [hf,hz,intervalIntegral.integral_of_le L.hδ.le,← Ioc_union_Ioi_eq_Ioi L.hδ.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hg]

/-- The charged observation of the physical data is the thin-layer
expression, with no error from the terminal junction. -/
theorem observation (ν : ℝ) :
    2 * observed (L.physical q) ((L.field q).H (L.physical q)) ν =
      cutoff.obs L.a L.b q ν L.δ := by
  rw [measured_balance,L.flat_energy,L.surcharge_eq,surplus,L.volume_term,
    add_assoc L.b _ _,L.split,ConvexCutoff.obs]
  unfold radius
  ring


theorem exact_radial (he : L.b = L.a) :
    Radial (L.physical q) ((L.field q).H (L.physical q)) q := by
  refine ⟨⟨fun η => he.trans (L.area q).symm,fun η => ?_⟩,
    fun _ _ => rfl,?_,?_,L.graph_flux q⟩
  · rw [L.area]
    exact (L.ray_r le_rfl).trans L.radius_zero
  · intro η s _
    change components (fun _ _ => 0) η s = 0
    ext i
    simp [components,project]
  · intro η s hs
    change L.coulomb q s ^ 2 = _
    rw [coulomb,L.positive_eq hs.1,L.area,radius,ConvexCutoff.rδ,he,sub_self,zero_mul,sub_zero]

theorem exact_equality (ν : ℝ) (he : L.b = L.a) (ha : ChargedPenrose.ae ν q ≤ L.a) :
    observed (L.physical q) ((L.field q).H (L.physical q)) ν =
      mCharged ν ((L.field q).Q (L.physical q)) (L.physical q).aC := by
  rw [L.charge]
  exact (L.exact_radial q he).equality (by rw [L.area]; exact ha)

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
