module

public import NullPenrose.ShearedComplete.GraphTransport

/-!
# Exact tail of the physical connection

On the appended round end the dominant energy condition forces `J_m = 0`. The
momentum equation then fixes the entire connection from its right trace at the graph.
We derive its integrated square, with no asymptotic or energy assumption on `w`.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.RotRay

variable (N : NonzeroImpactRay)

lemma optical_tail {s : ℝ} (hs : N.X.T < s) :
    optical N s = !![(s + N.X.u)⁻¹, 0; 0, (s + N.X.u)⁻¹] := by
  obtain ⟨hx, hy⟩ := tail_rows N hs.le
  have hx₁ : N.x₁ s = ![1, 0] := by
    rw [show N.x₁ s = N.path.row₁ 0 s from rfl, N.row₁_tail hs]
    funext m; fin_cases m <;> simp [erow, Matrix.one_apply]
  have hy₁ : N.y₁ s = ![0, 1] := by
    rw [show N.y₁ s = N.path.row₁ 1 s from rfl, N.row₁_tail hs]
    funext m; fin_cases m <;> simp [erow, Matrix.one_apply]
  have hσ : 0 < s + N.X.u := by linarith [N.X.hTu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [optical, a00, a01, a10, a11, Dt, hx, hy, hx₁, hy₁, wedge]

lemma P_tail {s : ℝ} (hs : N.X.T ≤ s) (v : Plane) (i : Fin 2) :
    P (frame N s) v i = (s + N.X.u) * v i := by
  rw [frame_tail N hs]
  fin_cases i <;> simp [P]

lemma P_zero_tail {Jm : ℝ → Plane} {e : ℝ → ℝ} (hc : Cone N Jm e) {s : ℝ}
    (hs : N.X.T < s) (i : Fin 2) : P (frame N s) (Jm s) i = 0 := by
  have hs0 := N.X.hT.trans hs
  have hh := (hc s hs0.le).2
  rw [N.X.hjtail s hs, mul_zero, zero_mul] at hh
  have hz := (P_norm (N := N) hs0.le (Jm s)).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith only [hz, sq_nonneg (P (frame N s) (Jm s) 0),
      sq_nonneg (P (frame N s) (Jm s) 1)]

/-- In orthonormal round coordinates the tail law is `((s+u)² w)' = -du`. -/
theorem tail_deriv {d : ℝ → Jet} {w Jm : ℝ → Plane} {e : ℝ → ℝ}
    (hm : Law N d w Jm) (hc : Cone N Jm e)
    {g : Plane} (hg : ∀ t, N.X.T < t → L (d t) = g)
    {s : ℝ} (hs : N.X.T < s) (i : Fin 2) :
    HasDerivAt (fun t => (t + N.X.u) ^ 2 * w t i + t * g i) 0 s := by
  have hs0 := N.X.hT.trans hs
  have he : (frame N s).det ≠ 0 := by rw [frame_det]; exact (Dt_pos N hs0.le).ne'
  obtain ⟨dA, hd, hw⟩ := hm s hs0 hs.ne'
  have h := hasDerivAt_difference he (optical_symm hs0 hs.ne') (frame_deriv hs0 hs.ne') hd hw i
  have hi := (hasDerivAt_id' s).add_const N.X.u
  have hh := ((hi.mul_const (2 * g i)).sub (hi.mul h)).sub (hasDerivAt_const s (N.X.u * g i))
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hs] with t ht
    simp only [Pi.sub_apply, Pi.mul_apply, hg t ht, P_tail N ht.le]
    ring
  · have hσ : 0 < s + N.X.u := by linarith [N.X.hTu]
    rw [optical_tail N hs, hg _ hs, P_zero_tail N hc hs]
    simp only [P_tail N hs.le]
    fin_cases i <;> simp <;> field_simp <;> ring

/-- Recover the connection from the outer trace `W(T)`. -/
theorem tail_value {d : ℝ → Jet} {w W Jm : ℝ → Plane} {e : ℝ → ℝ}
    (hm : Law N d w Jm) (hc : Cone N Jm e)
    {g : Plane} (hg : ∀ t, N.X.T < t → L (d t) = g)
    (hW : ∀ i, ContinuousOn (fun s => W s i) (Ici N.X.T))
    (he : ∀ s, N.X.T < s → W s = w s)
    {s : ℝ} (hs : N.X.T < s) (i : Fin 2) :
    w s i = ((N.X.T + N.X.u) ^ 2 * W N.X.T i - (s - N.X.T) * g i) /
      (s + N.X.u) ^ 2 := by
  let F (t : ℝ) := (t + N.X.u) ^ 2 * W t i + t * g i
  have hcont : ContinuousOn F (Icc N.X.T s) :=
    ((((continuous_id.add continuous_const).pow 2).continuousOn.mul
      ((hW i).mono Icc_subset_Ici_self))).add (continuousOn_id.mul continuousOn_const)
  have hd : ∀ t ∈ Ioo N.X.T s, HasDerivAt F 0 t := by
    intro t ht
    refine (tail_deriv N hm hc hg ht.1 i).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht.1] with r hr
    simp [F, he r hr]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hcont hd
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, F, he s hs] at h
  have hσ : 0 < s + N.X.u := by linarith [N.X.hTu]
  apply (eq_div_iff (pow_ne_zero 2 hσ.ne')).mpr
  linarith

/-! ## Evaluation of the tail integral -/

def tailPrimitive (u C v s : ℝ) : ℝ :=
  -(C ^ 2 / 3) / (s + u) ^ 3 + C * v / (s + u) ^ 2 - v ^ 2 / (s + u)

lemma tailPrimitive_deriv {u s : ℝ} (hs : 0 < s + u) (C v : ℝ) :
    HasDerivAt (tailPrimitive u C v) (((C - (s + u) * v) / (s + u) ^ 2) ^ 2) s := by
  have h := (hasDerivAt_id' s).add_const u
  refine ((((hasDerivAt_const s (-(C ^ 2 / 3))).div (h.pow 3) (pow_ne_zero 3 hs.ne')).add
    ((hasDerivAt_const s (C * v)).div (h.pow 2) (pow_ne_zero 2 hs.ne'))).sub
    ((hasDerivAt_const s (v ^ 2)).div h hs.ne')).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma tailPrimitive_limit (u C v : ℝ) :
    Tendsto (tailPrimitive u C v) atTop (𝓝 0) := by
  have hs := tendsto_atTop_add_const_right _ u (tendsto_id (α := ℝ))
  have h := ((tendsto_const_nhds (x := -(C ^ 2 / 3))).div_atTop
    (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp hs)).add
      ((tendsto_const_nhds (x := C * v)).div_atTop
        (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp hs))
  have hl := h.sub ((tendsto_const_nhds (x := v ^ 2)).div_atTop hs)
  rw [zero_add, sub_zero] at hl
  exact hl

/-- The exact contribution of one component to the tail energy. -/
theorem tail_integral {T u : ℝ} (h : 0 < T + u) (w v : ℝ) {g : ℝ → ℝ}
    (hg : ∀ s, T < s → g s = ((T + u) ^ 2 * w - (s - T) * v) / (s + u) ^ 2) :
    IntegrableOn (fun s => g s ^ 2) (Ioi T) ∧
      (∫ s in Ioi T, g s ^ 2) = ((T + u) * w ^ 2 - w * v + v ^ 2 / (T + u)) / 3 := by
  let C := (T + u) ^ 2 * w + (T + u) * v
  have hc := (tailPrimitive_deriv h C v).continuousAt.continuousWithinAt (s := Ici T)
  have hd : ∀ s ∈ Ioi T, HasDerivAt (tailPrimitive u C v) (g s ^ 2) s := by
    intro s hs
    rw [hg s hs]
    refine (tailPrimitive_deriv (show 0 < s + u by linarith [show T < s from hs]) C v).congr_deriv ?_
    unfold C
    ring
  have hp : ∀ s ∈ Ioi T, 0 ≤ g s ^ 2 := fun _ _ => sq_nonneg _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp (tailPrimitive_limit u C v), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp (tailPrimitive_limit u C v)]
  unfold tailPrimitive C
  field_simp
  ring


/-- Angular-connection square density, expressed in round covector components. -/
def kinetic (w : ℝ → Plane) (s : ℝ) : ℝ :=
  let p := P (frame N s) (w s)
  (p 0 ^ 2 + p 1 ^ 2) / Dt N s

lemma kinetic_tail (w : ℝ → Plane) {s : ℝ} (hs : N.X.T ≤ s) :
    kinetic N w s = w s 0 ^ 2 + w s 1 ^ 2 := by
  simpa [flat, kinetic] using flat_tail N w (fun _ => 0) hs

/-- Integrated connection energy of the round continuation. -/
def tailEnergy (r : ℝ) (W g : Plane) : ℝ :=
  (r * (W 0 ^ 2 + W 1 ^ 2) - (W 0 * g 0 + W 1 * g 1) +
    (g 0 ^ 2 + g 1 ^ 2) / r) / 3

theorem kinetic_integral_tail {d : ℝ → Jet} {w W Jm : ℝ → Plane} {e : ℝ → ℝ}
    (hm : Law N d w Jm) (hc : Cone N Jm e)
    {g : Plane} (hg : ∀ t, N.X.T < t → L (d t) = g)
    (hW : ∀ i, ContinuousOn (fun s => W s i) (Ici N.X.T))
    (he : ∀ s, N.X.T < s → W s = w s) :
    IntegrableOn (kinetic N w) (Ioi N.X.T) ∧
      (∫ s in Ioi N.X.T, kinetic N w s) = tailEnergy (N.X.T + N.X.u) (W N.X.T) g := by
  have hh := fun i => tail_integral N.X.hTu (W N.X.T i) (g i)
    (g := fun s => w s i) fun s hs => tail_value N hm hc hg hW he hs i
  constructor
  · refine ((hh 0).1.add (hh 1).1).congr_fun ?_ measurableSet_Ioi
    exact fun _ hs => (kinetic_tail N w (le_of_lt hs)).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi
      (fun _ hs => kinetic_tail N w (le_of_lt hs)),
      integral_add (hh 0).1 (hh 1).1, (hh 0).2, (hh 1).2, tailEnergy]
    ring


/-- Components of a covector represented by an ambient vector. -/
def project (U : Fin 2 → V3) (v : V3) : Plane := fun i => v ⬝ᵥ U i

lemma projection_rot (b : V3 → V3) (θ φ : ℝ) (f g : V3 →L[ℝ] ℝ) :
    f (ehat b θ φ 0) * g (ehat b θ φ 0) + f (ehat b θ φ 1) * g (ehat b θ φ 1) =
      f (eθ θ φ) * g (eθ θ φ) + f (eφ θ φ) * g (eφ θ φ) := by
  simp [ehat, map_add, map_smul]
  linear_combination (f (eθ θ φ) * g (eθ θ φ) + f (eφ θ φ) * g (eφ θ φ)) *
    sin_sq_add_cos_sq (ψ b θ φ)

lemma square_rot (b : V3 → V3) (θ φ : ℝ) (f : V3 →L[ℝ] ℝ) :
    f (ehat b θ φ 0) ^ 2 + f (ehat b θ φ 1) ^ 2 =
      f (eθ θ φ) ^ 2 + f (eφ θ φ) ^ 2 := by
  simpa only [sq] using projection_rot b θ φ f f

lemma Represents.P_apply {U : Fin 2 → V3} {n : V3} {C : Endo} {E : M2}
    (he : Represents U n C E) (hF : Frame (U 0) (U 1) n) (v : V3) (i : Fin 2) :
    P E (project U v) i = C (U i) ⬝ᵥ v := by
  rw [hF.dot_eq (C (U i)) v, he.entries, he.entries, he.tangent]
  fin_cases i <;> simp [P, project, adj] <;> ring

lemma Represents.kinetic_eq {n : V3} {C : Endo} {b : V3 → V3} {θ φ s : ℝ}
    (hn : n = nVec θ φ) (he : Represents (ehat b θ φ) n C (frame N s))
    {w : ℝ → Plane} {v : V3} (hw : w s = project (ehat b θ φ) v) :
    kinetic N w s =
      ((C (eθ θ φ) ⬝ᵥ v) ^ 2 + (C (eφ θ φ) ⬝ᵥ v) ^ 2) / Dt N s := by
  subst n
  simp only [kinetic, hw, he.P_apply (hat_frame b θ φ)]
  exact congrArg (fun z => z / Dt N s) (square_rot b θ φ ((dotCLM v).comp C))

end

end NullPenrose.Characteristic.Momentum
