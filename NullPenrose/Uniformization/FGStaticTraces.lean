module

public import NullPenrose.Uniformization.FGTimelike
public import NullPenrose.Uniformization.FGStaticExterior

/-!
# Static traces, connection and endpoint pressure

Both null expansions come from the first-variation traces of the physical
graph. Differentiating the angular metric at fixed time determines the
outward trace. Staticity and spherical symmetry annihilate the timelike
trace and the normalized connection, respectively.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
namespace Static

open Matrix Data

namespace Solution

variable {γ β : ℝ} (U : Solution γ β) {L : ℝ} (hL : 0 < L)

lemma shift_zero (z : ℝ) (x : Sph) : (U.data hL).shift (cut z x) = 0 := by
  rw [Data.shift,Data.mixed,mixed_zero,tilt_zero]
  simp

lemma w_zero (z : ℝ) (x : Sph) : (U.data hL).w (cut z x) = 0 := by
  have hd : (U.data hL).dta radialDir (cut z x) = 0 := by
    ext i
    simp [Data.dta, Data.partialAt, U.mixed_zero hL]
  simp [Data.w,Data.normalCross,hd,shift_zero,tilt_zero]

lemma Q_eq (z : ℝ) (x : Sph) :
    (U.data hL).Q (cut z x) = minus z ^ 2 • (1 : Mat) + z ^ 3 • (U.d z • P (cut z x)) := by
  simp [Data.Q, tilt_zero, mixed_zero]
  rfl

lemma squash_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    squash (U.data hL).Q (cut z x) = U.q z ^ 2 • P (cut z x) := by
  filter_upwards [U.q_sq] with z hz x
  rw [squash, Q_eq, mul_add, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm,
    P_idem, add_mul, smul_mul_assoc, P_idem, smul_mul_assoc, smul_mul_assoc, P_idem,
    hz, add_smul, mul_smul]

lemma fixed_eq (d : Cyl) (z : ℝ) (x : Sph) :
    (U.data hL).fixed d (cut z x) = (U.data hL).daa d (cut z x) := by
  simp [Data.fixed,tilt_zero]

lemma gaa_diff :
    ∀ᶠ z in 𝓝[>] 0, ∀ (x : Sph) (i j : J),
      DifferentiableAt ℝ (fun c => (U.data hL).gaa c i j) ((U.data hL).atGraph (cut z x)) :=
  eventually_collar.mp (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (U.data hL).cylinder_diff ((U.data hL).gaa_regular i j))

lemma radial_daa :
    ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph, (U.data hL).daa radialDir (cut z x) =
      (-(z * minus z)) • (1 : Mat) +
        (2 * U.q z * deriv U.q z + z * minus z) • P (cut z x) := by
  have he := (eventually_nhdsWithin_iff.mp U.q_sq).eventually_nhds.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [U.gaa_diff hL,U.ode.filter_mono nhdsWithin_le_nhds,
    he,self_mem_nhdsWithin] with z hf hy hh hz x
  let c (s : ℝ) : Cyl := (s,U.time z,pt x)
  have hc : HasDerivAt c radialDir z :=
    (hasDerivAt_id' z).prodMk (hasDerivAt_const _ (U.time z,pt x))
  have hm := (((hasDerivAt_const z (1 : ℝ)).sub
    (((hasDerivAt_id' z).pow 2).div_const 4)).pow 2)
  have hq := hy.1.differentiableAt.hasDerivAt.pow 2
  ext i j
  have h := (hf x i j).hasFDerivAt.comp_hasDerivAt z hc
  have hd := (hm.mul_const ((1 : Mat) i j)).add
    ((hq.sub hm).mul_const (P (cut z x) i j))
  have hx := h.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [hh, Ioi_mem_nhds hz] with s hs hsz
    have hs' := hs hsz
    change (minus s ^ 2 * (1 : Mat) i j + s ^ 3 * (U.d s * P (cut z x) i j)) =
      minus s ^ 2 * (1 : Mat) i j + (U.q s ^ 2 - minus s ^ 2) * P (cut z x) i j
    rw [hs']; ring))
  change (fderiv ℝ (fun c => (U.data hL).gaa c i j)
    ((U.data hL).atGraph (cut z x)) radialDir) = _
  rw [hx]
  simp [minus]
  ring

lemma slice_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    (U.data hL).slice radialDir (cut z x) = (2 * U.q z * deriv U.q z) • P (cut z x) := by
  filter_upwards [U.radial_daa hL] with z hz x
  rw [slice, squash, fixed_eq, hz, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
    P_idem, add_mul, smul_mul_assoc, P_idem, smul_mul_assoc, P_idem, ← add_smul]
  ring_nf

lemma trace_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    (U.data hL).T (cut z x) = 4 * deriv U.q z / U.q z := by
  filter_upwards [U.slice_eq hL,U.squash_eq hL,
    eventually_collar.mp (U.data hL).inverse_squash, U.valid.filter_mono nhdsWithin_le_nhds]
    with z hs hq hi hv x
  have he := hi x
  rw [hq, mul_smul_comm] at he
  rw [T, contract, hs, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have hx := congrArg Matrix.trace he
  rw [Matrix.trace_smul,smul_eq_mul, P_trace] at hx
  rw [eq_div_iff hv.1.ne']
  linear_combination 2 * deriv U.q z * hx

lemma normal_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    (U.data hL).normal (cut z x) = 2 * U.D z / U.q z := by
  filter_upwards [U.trace_eq hL,U.valid.filter_mono nhdsWithin_le_nhds,
    U.evolution.filter_mono nhdsWithin_le_nhds] with z ht hv he x
  rw [normal, ht]
  change 2 - z / 2 * _ = _
  have hp := hv.1
  field_simp
  linarith [he]

lemma timelike_eq (z : ℝ) (x : Sph) :
    (U.data hL).timelike (cut z x) = (0,-dz (U.data hL).φ (cut z x),0) := by
  simp [timelike,frame,shift_zero]

lemma time_daa : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    (U.data hL).daa ((U.data hL).timelike (cut z x)) (cut z x) = 0 := by
  filter_upwards [U.gaa_diff hL] with z hf x
  rw [timelike_eq]
  ext i j
  let b := -dz (U.data hL).φ (cut z x)
  let c (s : ℝ) : Cyl := (z,U.time z + b*s,pt x)
  have hc : HasDerivAt c (0,b,0) 0 := by
    have hb : HasDerivAt (fun s => U.time z + b*s) b 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add (U.time z))
    exact (hasDerivAt_const _ z).prodMk (hb.prodMk (hasDerivAt_const _ (pt x)))
  have hd : DifferentiableAt ℝ (fun c => (U.data hL).gaa c i j) (c 0) := by
    simp only [c, mul_zero, add_zero]
    exact hf x i j
  have h := hd.hasFDerivAt.comp_hasDerivAt _ hc
  have he := h.unique (hasDerivAt_const _ ((U.data hL).gaa (c 0) i j))
  simp only [c,mul_zero,add_zero] at he
  exact he

lemma time_trace_zero : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    (U.data hL).timeTrace (cut z x) = 0 := by
  filter_upwards [U.time_daa hL,
    eventually_collar.mp (U.data hL).smooth_timelike.differentiable] with z ha hw x
  have hd (i : J) : (dfield (U.data hL).timelike i (cut z x)).2.2 = 0 := by
    ext j
    rw [dfield_angular (hw x)]
    refine da_const_on_sphere ?_ ?_ i
    · exact differentiableAt_pi.mp (hw x).snd.snd j
    · intro y
      simp only [timelike_eq]
  have hs : (U.data hL).timeShape (cut z x) = 0 := by
    ext i j
    simp [timeShape, dmetric, test, E, frame, tilt_zero, ha, metric, mixed_zero, hd]
  simp [timeTrace,contract,hs]

lemma theta_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    (U.data hL).theta (cut z x) = 2 * U.D z / U.q z / L := by
  filter_upwards [U.time_trace_zero hL, U.normal_eq hL] with z ht hn x
  rw [theta, ht, hn, add_zero]
  rfl

lemma Z_zero : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph, (U.data hL).Z (cut z x) = 0 := by
  have hn := U.null hL
  have hlog := (theta_order hn).left.log
    (fun x => by rw [theta_wall hn]; exact div_ne_zero (by norm_num) hL.ne')
  filter_upwards [U.theta_eq hL, eventually_collar.mp hlog.differentiable] with z ht hd x
  rw [Z,w_zero]
  ext i
  simp only [Pi.sub_apply,Pi.zero_apply]
  rw [da_const_on_sphere (hd x) (fun y => by rw [ht y, ht x]), sub_zero]

lemma pressure_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    U.radius L z * ((U.data hL).mean (U.data hL).ell (cut z x) *
      (U.data hL).mean (U.data hL).inward (cut z x) / 2) =
      -potential γ L (U.radius L z) β / U.radius L z := by
  filter_upwards [U.theta_eq hL, U.normal_eq hL, U.time_trace_zero hL,
    eventually_collar.mp (U.data hL).mean_null,U.potential_eq hL,
    U.valid.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ht hn hw hm hp hv hz x
  rw [(hm x).1,(hm x).2,ht,hw,hn,hp,radius]
  change L * U.q z / z * (_ * ((0 - 2 * U.D z / U.q z) / (2 * L)) / 2) = _
  have hq := hv.1
  change 0 < z at hz
  field_simp
  ring

end Solution

end Static

end NullPenrose.Uniformization.FG
end
