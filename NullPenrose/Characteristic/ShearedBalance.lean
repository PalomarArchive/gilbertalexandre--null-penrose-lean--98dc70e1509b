module

public import NullPenrose.Characteristic.ShearedPolar

/-!
# The moving-break balance law from a sheared coframe

Every field of the balance theorem is computed. The two inner
divergences are fluxes of the metric Hodge star and Cartan connection,
and their moving-boundary terms are evaluated by the coframe jump.
There is no input balance datum or observer functional.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

namespace FittedMomentumCone

open SmoothBalanceSheet (C2_comp C2_fd)

variable {K : FittedMomentumCone} (h : Smooth K.T K.u K.D K.fields)

/-- The full interface of the moving-cut divergence theorem. -/
def datum (ν : ℝ) : BalanceDatum where
  ν := ν
  T θ φ := K.T (nVec θ φ)
  Tθ θ φ := fderiv ℝ K.T (nVec θ φ) (eθ θ φ)
  Tφ θ φ := fderiv ℝ K.T (nVec θ φ) (sin θ • eφ θ φ)
  u θ φ := K.u (nVec θ φ)
  uθ θ φ := fderiv ℝ K.u (nVec θ φ) (eθ θ φ)
  uφ θ φ := fderiv ℝ K.u (nVec θ φ) (sin θ • eφ θ φ)
  hT θ φ := hasDerivAt_comp_nVec_θ K.hT θ φ
  hT' θ φ := hasDerivAt_comp_nVec_φ K.hT θ φ
  hu θ φ := hasDerivAt_comp_nVec_θ K.hu θ φ
  hu' θ φ := hasDerivAt_comp_nVec_φ K.hu θ φ
  hTc := C2_comp K.hT.continuous
  hTθc := C2_fd K.hT continuous_eθ
  hTφc := C2_fd K.hT ((continuous_sin.comp continuous_fst).smul continuous_eφ)
  huc := C2_comp K.hu.continuous
  huθc := C2_fd K.hu continuous_eθ
  huφc := C2_fd K.hu ((continuous_sin.comp continuous_fst).smul continuous_eφ)
  hTper θ := by simp only [nVec_periodic0]
  huper θ := by simp only [nVec_periodic0]
  hTpos := K.hpos
  hR1 θ φ := by rw [← K.R_eq]; exact K.R_pos _
  r := K.rad
  p := K.levelP ν
  Kq := K.gauss
  divw := K.divergence K.torsion
  wq2 := K.square K.torsion
  e := K.innerMatter
  hrc := h.rad_cont
  hpc := levelP_cont h ν
  hKqc := h.gauss_cont
  hdivwc := h.divergence_cont
  hwq2c := h.square_cont
  hec := innerMatter_cont h
  hcross θ φ s _ := cross_focusing h ν θ φ s
  hrT := K.R_eq
  Pw := jfθ (K.J K.torsion)
  Ww := jfφ (K.J K.torsion)
  Pwθ := jfθ' (K.J K.torsion)
  Wwφ := jfφ' (K.J K.torsion)
  hPw := contDiff_jfθ h.J_C1
  hWw := contDiff_jfφ h.J_C1
  hPwθ := hasDerivAt_jfθ h.J_C1
  hWwφ := hasDerivAt_jfφ h.J_C1
  hPwθc := continuous_jfθ' h.J_C1
  hWwφc := continuous_jfφ' h.J_C1
  hPw0 := jfθ_zero
  hPwπ := jfθ_pi
  hWwper := jfφ_per
  hdivw := K.div K.torsion
  wk θ φ := K.wk (nVec θ φ)
  hwkc := C2_comp (wk_C1 h).continuous
  hwk := K.flux_torsion
  Pη := jfθ K.H
  Wη := jfφ K.H
  Pηθ := jfθ' K.H
  Wηφ := jfφ' K.H
  hPη := contDiff_jfθ h.H_C1
  hWη := contDiff_jfφ h.H_C1
  hPηθ := hasDerivAt_jfθ h.H_C1
  hWηφ := hasDerivAt_jfφ h.H_C1
  hPηθc := continuous_jfθ' h.H_C1
  hWηφc := continuous_jfφ' h.H_C1
  hPη0 := jfθ_zero
  hPηπ := jfθ_pi
  hWηper := jfφ_per
  hgb := K.gb
  Kg := K.Kg
  pg := K.pg ν
  divZ := divS K.Z
  k2 θ φ := K.k2 (nVec θ φ)
  bkk θ φ := K.bkk (nVec θ φ)
  hKgc := h.Kg_cont
  hpgc := pg_cont h ν
  hdivZc := continuous_divS (Z_C1 h)
  hk2c := C2_comp h.k2_C1.continuous
  hbkkc := C2_comp h.bkk_C1.continuous
  Pg θ φ := sin θ * (K.Hg (nVec θ φ) ⬝ᵥ eθ θ φ)
  Wg θ φ := K.Hg (nVec θ φ) ⬝ᵥ eφ θ φ
  Pgθ := bFθ' K.Hg
  Wgφ := bFφ' K.Hg
  hg := skyFlux_field h.Hg_C1
  hgbg := K.gb_graph
  hdGamma := h.seam_flux
  lapT := lapS K.T
  PL := gFθ K.T
  WL := gFφ K.T
  PLθ := bFθ' (grad K.T)
  WLφ := bFφ' (grad K.T)
  hL := skyFlux_field (contDiff_grad h.time)
  hlapc := continuous_lapS h.time
  hlap θ φ := (lap_flux θ φ).symm
  hgraph := K.graph_pressure ν
  Z θ φ := polar (K.Z (nVec θ φ)) θ φ
  du θ φ := polar (K.du (nVec θ φ)) θ φ
  dR1 θ φ := polar (K.dR (nVec θ φ)) θ φ
  hZc := polar_cont (Z_C1 h).continuous
  hduc := polar_cont h.du_C1.continuous
  hdR1c := polar_cont h.dR_C1.continuous
  PZ θ φ := sin θ * (K.Z (nVec θ φ) ⬝ᵥ eθ θ φ)
  WZ θ φ := K.Z (nVec θ φ) ⬝ᵥ eφ θ φ
  PZθ := bFθ' K.Z
  WZφ := bFφ' K.Z
  hZ := skyFlux_field (Z_C1 h)
  hdivZ := K.divZ_flux
  hgZ := K.flux_Z
  hgu := K.flux_delay
  hk2 := K.polar_k2
  hwg := K.graph_pairing

/-- The constructed balance datum observes this coframe, including
the outer connection trace and the physical inner kinetic energy. -/
theorem observed (ν : ℝ) : Observation K (datum h ν) where
  time := fun _ _ => rfl
  delay := fun _ _ => rfl
  radius θ φ s hs := by
    have hs' : s ∈ Icc 0 (K.ray (θ, φ)).X.T := by rw [K.graph]; exact hs
    exact K.r_eq (θ, φ) hs'
  pressure := K.levelP_zero ν
  energy θ φ _ hs := K.innerMatter_eq θ φ hs
  end_vacuum := h.vacuum
  connection θ φ s hs := by
    have hs' : s ∈ Icc 0 (K.ray (θ, φ)).X.T := by rw [K.graph]; exact hs
    exact K.kinetic K.fields (θ, φ) hs'
  differential := K.polar_delay
  graph := K.polar_Z

/-- The observed density in the chosen sky, directly from level and
moving-graph fields. -/
def measured (K : FittedMomentumCone) (ν θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let R := K.R x
  R ^ 3 * K.Kg θ φ + R ^ 2 * K.pg ν θ φ +
    R * divS K.Z θ φ + R * (K.Z x ⬝ᵥ K.Z x) / 3 + ν * R ^ 3

def fixedEnergy (K : FittedMomentumCone) (ν : ℝ) : ℝ :=
  (∫ ω, K.measured ν ω.1 ω.2 ∂skyProb) / 2

def volumeTerm (K : FittedMomentumCone) : ℝ :=
  ∫ ω, ((K.u (nVec ω.1 ω.2)) ^ 3 +
    3 * ∫ s in (0:ℝ)..K.T (nVec ω.1 ω.2),
      ((s + K.u (nVec ω.1 ω.2)) ^ 2 - K.rad s ω.1 ω.2 ^ 2)) ∂skyProb

include h

lemma measured_eq (ν : ℝ) : K.measured ν = (datum h ν).LHS := by
  funext θ φ
  let x := nVec θ φ
  let r := K.T x + K.u x
  change K.measured ν θ φ = r^3 * K.Kg θ φ + r^2 * K.pg ν θ φ +
    r * divS K.Z θ φ + r * ‖polar (K.Z x) θ φ‖ ^ 2 / 3 + ν * r^3
  dsimp only [r, x, measured]
  rw [K.R_eq, polar_square (K.Z_tan (nVec_unit _ _))]

lemma fixedEnergy_eq (ν : ℝ) : K.fixedEnergy ν = (datum h ν).En2 / 2 := by
  rw [fixedEnergy, measured_eq h]
  rfl

lemma measured_cont (ν : ℝ) : C2 (K.measured ν) := by
  rw [measured_eq h]
  exact (datum h ν).C2_LHS

/-- Moving Stokes and the cosmological volume correction for the
constructed pressure and both physical connection traces. -/
theorem fixed_balance (ν : ℝ) :
    K.fixedEnergy ν = (K.Estar2 + ν * K.volumeTerm) / 2 := by
  rw [fixedEnergy_eq h, (observed h ν).balance]
  rfl

theorem fixed_bound {ν : ℝ} (hν : 0 ≤ ν) :
    FiniteInequality.mν ν K.aC ≤ K.fixedEnergy ν := by
  rw [fixedEnergy_eq h]
  exact (observed h ν).energy_ge hν

theorem fixed_rigidity {ν : ℝ} (hν : 0 ≤ ν) :
    K.fixedEnergy ν = FiniteInequality.mν ν K.aC ↔ K.Radial := by
  rw [fixedEnergy_eq h]
  exact (observed h ν).eq_iff_radial hν

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
