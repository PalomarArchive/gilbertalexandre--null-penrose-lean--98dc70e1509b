module

public import NullPenrose.ShearedComplete.BandFrame

/-!
# # Recovering the auxiliary boundary conditions from measurements

At the final section the metric and its two first optical derivatives
are prescribed in the physical charts. These determine the sky radius,
outgoing shape and terminal normal connection. No separate condition
on their angular derivatives is used.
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open ZonalCaps

namespace Resolution

open RN.Pulse.Development RN.RadialChart
open RN.Pulse.Development.GaugeData.Leg
open NullPenrose.Characteristic.Goursat NullPenrose.Characteristic.Goursat.Chart
open Stereo
open scoped ContDiff

open Reading

namespace Band

variable {ν R : ℝ} (B : Band ν)

/-- The pointwise terminal observations. Neither the incoming expansion
nor the normal electric component has a prescribed value. -/
structure Face (R : ℝ) (p : Coord) (g : Coord → Mat) (a : Coord → Coord) : Prop where
  round : g p = metricTable 0 (R^2 * σ (p 2) (p 3)^2)
  connection : ∀ k ∈ screen 1 0, pdM g p 1 0 k = 0
  outgoing : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 0 k l / 2 = 1 / R * g p k l
  incoming : ∃ c : ℝ, ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 1 k l / 2 = c / 2 * g p k l
  field : ∃ X : ℝ, exterior a p = (LongLeg.radiation X 0 0).form

lemma Terminal.face {B : Band ν} {w : RN.Angle} {p : Coord} {g : Coord → Mat}
    {a : Coord → Coord} (h : B.Terminal R w p g a) : Face R p g a :=
  ⟨h.round,h.connection,h.outgoing,⟨_,h.incoming⟩,⟨_,h.field⟩⟩

/-- Measured terminal values, with no independent conditions on the
terminal angular metric, graph connection or expansion. -/
def Last (R : ℝ) (w : RN.Angle) : Prop :=
  ∃ i p g a, (RN.RadialChart.chart (pole i) p).2.2 = RN.sky w ∧
    B.Measured w (B.S.T (RN.sky w)) i p g a ∧ Face R p g a

namespace Last

variable {B : Band ν} {w : RN.Angle} (h : B.Last R w)

include h

lemma round :
    skyBlock B.S.q w (B.S.T (RN.sky w)) = R^2 • (1:M2) := by
  obtain ⟨i,p,g,a,hx,hm,ht⟩ := h
  refine sky_scalar i p hx ?_
  intro k hk l hl
  erw [← hm.metric k hk l hl,ht.round,column_dot i p k hk l hl]
  rw [show screen 1 0 = {2,3} by decide] at hk hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> simp [metricTable]

lemma radius (hR : 0 < R) : B.S.R (RN.sky w) = R := by
  have hp := B.S.hR (RN.sky w) (nVec_unit _ _)
  have he : (B.S.R (RN.sky w))^2 • (1:M2) = R^2 • (1:M2) :=
    (B.S.graph w).symm.trans h.round
  have hs := congrArg (fun M : M2 => M 0 0) he
  simp at hs
  nlinarith

lemma shear :
    skyBlock (radial B.S.q) w (B.S.T (RN.sky w)) = (2*R) • (1:M2) := by
  have hq := h.round
  obtain ⟨i,p,g,a,hx,hm,ht⟩ := h
  refine sky_scalar i p hx ?_
  intro k hk l hl
  have htilt := scalar_pair (axes_frame w) hq
    (column_tangent i p hx k) (column_tangent i p hx l)
  have he := ht.outgoing k hk l hl
  erw [hm.outgoing k hk l hl,hm.metric k hk l hl,htilt] at he
  dsimp only [RN.sky] at he ⊢
  field_simp at he
  linarith


lemma volume : B.S.rawVolume (B.S.T (RN.sky w),RN.sky w) = R^2 := by
  change B.S.rawVolume (B.S.T (RN.sky w),nVec w.1 w.2) = _
  rw [ScreenMetric.rawVolume,ScreenMetric.rawDet,det_block (axes_frame w)]
  change √(skyBlock B.S.q w (B.S.T (RN.sky w))).det = _
  rw [h.round,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
    Real.sqrt_sq (sq_nonneg _)]

lemma raised (hR : 0 < R) :
    B.raised (B.S.T (RN.sky w),RN.sky w) = (-1/R^2) • tgrad B.S.T (RN.sky w) := by
  have hk : B.slope (RN.sky w) ⬝ᵥ RN.sky w = 0 := by
    rw [slope,neg_dotProduct,tgrad_tan B.S.T (RN.sky w) (nVec_unit _ _),neg_zero]
  have ha : Tensor.adjugate (RN.sky w) (B.S.q (B.S.T (RN.sky w),RN.sky w)) (B.slope (RN.sky w)) =
      R^2 • B.slope (RN.sky w) :=
    adj_action (axes_frame w) h.round hk
  dsimp only [Band.raised,ScreenMetric.rawJ]
  rw [h.volume,ha,slope,smul_neg,smul_neg,smul_neg,smul_smul,smul_smul,← neg_smul]
  congr 1
  field_simp


lemma connection_pair (hR : 0 < R) (hgrad : tgrad B.S.R (RN.sky w) = 0)
    {v : V3} (hv : v ⬝ᵥ RN.sky w = 0) :
    B.S.rawZ B.W (RN.sky w) ⬝ᵥ v = B.torsion (B.S.T (RN.sky w),RN.sky w) v := by
  have hk : tgrad B.S.T (RN.sky w) ⬝ᵥ RN.sky w = 0 := tgrad_tan _ _ (nVec_unit _ _)
  have h₁ : radial B.S.q (B.S.T (RN.sky w),RN.sky w) (tgrad B.S.T (RN.sky w)) ⬝ᵥ v =
      2*R * (tgrad B.S.T (RN.sky w) ⬝ᵥ v) := scalar_pair (axes_frame w) h.shear hk hv
  have h₂ : radial B.S.q (B.S.T (RN.sky w),RN.sky w) v ⬝ᵥ tgrad B.S.T (RN.sky w) =
      2*R * (v ⬝ᵥ tgrad B.S.T (RN.sky w)) := scalar_pair (axes_frame w) h.shear hv hk
  dsimp only [ScreenMetric.rawZ,Band.torsion]
  rw [hgrad,smul_zero,add_zero,sub_dotProduct,tproj_dot_tan hv,
    smul_dotProduct,tproj_dot_tan hv,dual_dot,h.raised hR,map_smul,smul_dotProduct,
    h₁,h₂,h.radius hR,dotProduct_comm v,smul_eq_mul,smul_eq_mul]
  ring

lemma connection (hR : 0 < R) (hgrad : tgrad B.S.R (RN.sky w) = 0) :
    B.S.rawZ B.W (RN.sky w) = 0 := by
  have hb (v : V3) (hv : v ⬝ᵥ RN.sky w = 0) := h.connection_pair hR hgrad hv
  obtain ⟨i,p,g,a,hx,hm,ht⟩ := h
  refine column_projection i p hx (B.S.rawZ_tan B.W (nVec_unit _ _)) ?_
  intro k hk
  rw [hb _ (column_tangent i p hx k),← hm.connection k hk,ht.connection k hk,_root_.zero_div]

lemma electric_only :
    B.D.t (B.S.T (RN.sky w),RN.sky w) = 0 ∧ B.D.b (B.S.T (RN.sky w),RN.sky w) = 0 := by
  have hvol := h.volume
  have hr : 0 < R^2 := by
    rw [← hvol]
    exact B.S.rawVolume_pos w ⟨(B.S.hT _ (nVec_unit _ _)).le,le_rfl⟩
  obtain ⟨i,p,g,a,hx,hm,ht⟩ := h
  obtain ⟨X,hf⟩ := ht.field
  constructor
  · refine column_projection i p hx (B.D.tangent _ (nVec_unit _ _)) ?_
    intro k hk
    rw [← hm.radiation k hk,hf]
    rw [show screen 1 0 = {2,3} by decide] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> rfl
  have hm' := hm.magnetic
  rw [hf,hvol] at hm'
  change (0:ℝ) + (B.slope (RN.sky w) ⬝ᵥ skyColumn i p 2) * 0 -
    (B.slope (RN.sky w) ⬝ᵥ skyColumn i p 3) * 0 = _ at hm'
  rw [mul_zero,mul_zero,add_zero,sub_zero] at hm'
  exact (mul_eq_zero.mp hm'.symm).resolve_left
    (mul_pos hr (sq_pos_of_pos (scale_pos _ _))).ne'

end Last


/-- The observation only needs the two scalar moment conditions after
the terminal jets have been measured. -/
def Moments (Q E R : ℝ) (N : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
    (∫ w, B.D.p (B.S.T (RN.sky w),RN.sky w) * ChargedResolution.test f w ∂skyProb) =
      Q / R^2 * (∫ w, ChargedResolution.test f w ∂skyProb) ∧
    (∫ w, B.S.rawPg B.W B.p w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
      (E-R-ν*R^3)/R^2 * (∫ w, ChargedResolution.test f w ∂skyProb)

theorem of_measurements {Q E : ℝ} {N : ℕ} (hR : 0 < R)
    (h : ∀ w, B.Last R w) (hm : B.Moments Q E R N) : B.Readout Q E R N where
  round x hx := by
    obtain ⟨t,f,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact (h (t,f)).radius hR
  connection x hx := by
    obtain ⟨t,f,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    refine (h (t,f)).connection hR ?_
    have he := tgrad_congr_S2 (g := fun _ => R) (B.S.size.of_le (by norm_num : 1 ≤ (2:WithTop ℕ∞)))
      contDiff_const (fun a b => (h (a,b)).radius hR) t f
    rw [tgrad_const] at he
    exact he
  shear w := (h w).shear
  moments := hm

end Band

end Resolution


end

end NullPenrose.ShearedFit
