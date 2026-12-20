module

public import NullPenrose.ShearedComplete.HodgeSchauder
public import NullPenrose.ShearedComplete.KernelBox

/-!
# The complex fitting homotopy

Separate the round moment of the delayed end from the finite angular correction.
Each component of that correction contributes its own scalar shift. Subtracting
the corresponding mean gives a pair of sources for the compact Hodge inverse.
The additional term vanishes at time zero, including its derivative in the data.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional

open NullPenrose.SphereGreenOperator NullPenrose.Fit.FitData

variable {M : ℝ} (X : FitData)

namespace Kernel

variable (Q : Kernel M)

def value (z : Par) (x : Sph) := Q.boxed X z.2.1 (pt x, WithLp.ofLp (z.2.2 x))

lemma value_cont : Continuous (Function.uncurry (Q.value X)) :=
  Q.boxed_continuous X |>.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
    ((continuous_pt.comp continuous_snd).prodMk
      ((PiLp.continuous_ofLp 2 _).comp continuous_evalPar)))

def values : C(Par, SF) := ContinuousMap.curry ⟨_, Q.value_cont X⟩

lemma values_apply (z : Par) (x : Sph) : Q.values X z x = Q.value X z x := rfl

include Q in
lemma M_nonneg : 0 ≤ M := by
  have h := Q.size 1 one_pos (![0, 0, 1], 0)
    (by simp [domain]; exact pow_pos (dc_pos one_pos) _) north_mem_S2
  exact le_trans (abs_nonneg _) h

lemma values_bound (z : Par) : ‖Q.values X z‖ ≤ M :=
  (ContinuousMap.norm_le _ Q.M_nonneg).mpr fun x => by
    rw [Real.norm_eq_abs]
    exact Q.boxed_bound _ _ _ (ofLp_dot_self x)

def shift (z : Par) : ℝ := avg (Q.values X z) / avg (X.ILc z)

lemma continuous_shift : Continuous (Q.shift X) :=
  (continuous_avg.comp (Q.values X).continuous).div (continuous_avg.comp X.ILc.continuous)
    (fun z => (X.avg_ILc_pos z).ne')

lemma shift_mul (z : Par) : Q.shift X z * avg (X.ILc z) = avg (Q.values X z) :=
  div_mul_cancel₀ _ (X.avg_ILc_pos z).ne'

/-- Shifted finite correction at the current homotopy time. -/
def correction (z : Par) : SF :=
  z.1 • (Q.shift X z • X.ILc z - Q.values X z)

lemma correction_cont : Continuous (Q.correction X) :=
  continuous_fst.smul (((Q.continuous_shift X).smul X.ILc.continuous).sub
    (Q.values X).continuous)

lemma correction_mean (z : Par) : avg (Q.correction X z) = 0 := by
  rw [correction, avg_smul, avg_sub, avg_smul, shift_mul, sub_self, mul_zero]

lemma correction_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ X.ParBox, ‖Q.correction X z‖ ≤ C := by
  obtain ⟨_, _, L, _, _, hL, hbound⟩ := X.exists_kernel_bounds
  have hA := X.hub.trans_le X.hA
  have hM := Q.M_nonneg
  refine ⟨M * L * (4 * X.A) + M, by positivity, fun z hz => ?_⟩
  have hl : 1 / L ≤ avg (X.ILc z) :=
    le_avg_of_le fun x => one_div_le_one_div_of_le (X.Lpt_pos (z,x))
      (hbound _ (X.arg_mem hz x)).2.2
  have hs : |Q.shift X z| ≤ M * L := by
    rw [shift, abs_div, abs_of_pos (X.avg_ILc_pos z), div_le_iff₀ (X.avg_ILc_pos z)]
    calc
      _ ≤ M := (abs_avg_le _).trans (Q.values_bound X z)
      _ = M * L * (1 / L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hi : ‖X.ILc z‖ ≤ 4 * X.A := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have hp : 0 < X.ILc z x := one_div_pos.mpr (X.Lpt_pos (z,x))
    rw [Real.norm_of_nonneg hp.le, ILc_apply]
    unfold ILpt Lpt
    refine (X.inv_LK_le _ _).trans ?_
    rw [X.aC_eq hz.2.1]; linarith [hz.2.2.1]
  rw [correction, norm_smul, Real.norm_of_nonneg hz.1.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hz.1.2).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hs hi (norm_nonneg _) (by positivity)) (Q.values_bound _ _)

end Kernel

variable (R I : Kernel M)

/-- The divergence and curl sources. -/
def pairSource (z : Par) : SF × SF :=
  ((2 : ℝ) • (X.Sc z + R.correction X z), (2 : ℝ) • I.correction X z)

lemma pair_mean (z : Par) :
    avg (pairSource X R I z).1 = 0 ∧ avg (pairSource X R I z).2 = 0 := by
  simp only [pairSource, avg_smul, avg_add, X.avg_Sc, Kernel.correction_mean, add_zero, mul_zero,
    and_self]

lemma pair_continuous : Continuous (pairSource X R I) :=
  ((X.Sc.continuous.add (R.correction_cont X)).const_smul (2:ℝ)).prodMk
    ((I.correction_cont X).const_smul (2:ℝ))

def Hom (t : ℝ) (p : ℝ × Fld) : ℝ × Fld :=
  (p.1 - avg (X.Cc (t,p)) + X.ub, hodgeOp (pairSource X R I (t,p)))

lemma hom_continuous : Continuous (Function.uncurry (Hom X R I)) :=
  ((continuous_snd.fst.sub (continuous_avg.comp X.Cc.continuous)).add continuous_const).prodMk
    (hodgeOp.continuous.comp (pair_continuous X R I))

lemma hom_zero : Hom X R I 0 = X.Hom greenOp 0 := by
  funext p
  simp only [Hom, pairSource, Kernel.correction, zero_smul, add_zero, smul_zero, FitData.Hom]
  congr 1
  ext y
  simp [hodgeOp_apply, crossE]

lemma compact_hom :
    ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (Hom X R I t) (closure X.O) K := by
  obtain ⟨M₁, MS, hMS, hM⟩ := X.exists_bounds
  obtain ⟨CR, hCR, hR⟩ := R.correction_bound X
  obtain ⟨CI, hCI, hI⟩ := I.correction_bound X
  let J := 2 * X.A + M₁ + X.ub
  let C := 2 * (MS + CR + CI)
  refine ⟨Icc (-J) J ×ˢ closure (hodgeOp '' Metric.closedBall 0 C),
    isCompact_Icc.prod (hodgeOp_isCompact.isCompact_closure_image_closedBall _),
    fun t ht p hp => ?_⟩
  have hz := X.mem_ParBox ht hp
  obtain ⟨hc, hS⟩ := hM _ hz
  refine ⟨?_, subset_closure ⟨_, ?_, rfl⟩⟩
  · have := abs_le.mp hc
    have hub := X.hub
    constructor <;> simp only [Hom, J] <;> linarith [hz.2.1, hz.2.2.1]
  · rw [mem_closedBall_zero_iff, pairSource, Prod.norm_def]
    simp only [norm_smul, Real.norm_two]
    unfold C
    have hR' := hR _ hz
    have hI' := hI _ hz
    refine max_le ?_ ?_
    · linarith [norm_add_le (X.Sc (t,p)) (R.correction X (t,p))]
    · linarith

structure Point where
  t : ℝ
  a : ℝ
  b : Fld
  time : t ∈ Icc (0:ℝ) 1
  inside : (a, b) ∈ closure X.O
  fixed : Hom X R I t (a, b) = (a, b)

namespace Point

variable {X R I} (P : Point X R I)

abbrev z : Par := (P.t, P.a, P.b)

lemma sub (x : Sph) : Subcrit P.a ‖P.b x‖ := X.subcrit_of_closure P.inside x

lemma c_eq (x : Sph) : X.Cc P.z x = intercept P.a ‖P.b x‖ := by
  rw [Cc_apply]
  change intercept (X.aC P.a) (X.dC P.a (P.b x)) = _
  rw [(X.clamp_eq P.inside x).1, (X.clamp_eq P.inside x).2]

lemma inverse_eq (x : Sph) : X.ILc P.z x = 1 / Lker P.a ‖P.b x‖ := by
  rw [ILc_apply]
  change 1 / Lker (X.aC P.a) (X.dC P.a (P.b x)) = _
  rw [(X.clamp_eq P.inside x).1, (X.clamp_eq P.inside x).2]

lemma mean : avg (X.Cc P.z) = X.ub := by
  have hf := congrArg Prod.fst P.fixed
  change P.a - avg (X.Cc P.z) + X.ub = P.a at hf
  linarith

lemma lower : X.ub ≤ P.a := by
  rw [← P.mean]
  exact avg_le_of_le fun x => (P.c_eq x).trans_le (P.sub x).intercept_le

lemma positive : 0 < P.a := X.hub.trans_le P.lower

lemma field_eq : P.b = hodgeOp (pairSource X R I P.z) :=
  (congrArg Prod.snd P.fixed).symm

/-- At a fixed point the shift of the round part vanishes by the mean equation.
The angular shifts of the two components generally remain nonzero. -/
lemma round_eq (hu : ∀ x : Sph, 0 < X.u x) (x : Sph) :
    X.Sc P.z x = intercept P.a ‖P.b x‖ - X.ut P.t x := by
  have hT (y : Sph) :
      X.Tpt (P.z, y) = 1 + Lker P.a ‖P.b y‖ * (X.ut P.t y - intercept P.a ‖P.b y‖) := by
    have hi : 0 < X.ut P.t y := by
      have hyy := hu y
      have htt := P.time
      have hx := X.hub
      unfold FitData.ut
      rcases le_total X.ub (X.u y) with h | h
      · nlinarith [htt.1]
      · nlinarith [htt.2]
    change DelayAndDegree.T0plus (X.ut P.t y) (X.aC P.a) (X.dC P.a (P.b y)) = _
    rw [(X.clamp_eq P.inside y).1, (X.clamp_eq P.inside y).2, T0plus_eq (P.sub y) hi]
  have hL (y : Sph) : X.Lpt (P.z, y) = Lker P.a ‖P.b y‖ := by
    change Lker (X.aC P.a) (X.dC P.a (P.b y)) = _
    rw [(X.clamp_eq P.inside y).1, (X.clamp_eq P.inside y).2]
  have he : X.QTc P.z = utS X P.t - X.Cc P.z := by
    ext y
    rw [QTc_apply, QTpt, hT, hL, ContinuousMap.sub_apply, P.c_eq, utS_apply]
    field_simp [(P.sub y).Lker_pos.ne']
    ring
  have hz : X.zeta P.z = 0 := by
    rw [zeta, he, avg_sub, avg_utS, P.mean, sub_self, zero_div]
  rw [Sc_apply, Spt, hT, hL, hz]
  field_simp [(P.sub x).Lker_pos.ne']
  ring

end Point

end

end NullPenrose.ShearedFit
