module

public import NullPenrose.Restart.CornerActualCongrNatural
public import NullPenrose.Restart.CornerGlobalOverlap

/-!
# Transverse congruences agree in overlapping angular charts
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature

variable {i j : Bool} {x : Plane}

def angleChange (i j : Bool) (x : Plane) : Plane :=
  Stereo.angular j (Stereo.point i x)

theorem angleChange_mem (h : x ∈ Stereo.Global.overlap i j) :
    angleChange i j x ∈ Stereo.Global.overlap j i := by
  change Stereo.point j (angleChange i j x) ∈ Stereo.away i
  rw [angleChange,Stereo.point_angular j h]
  exact Stereo.point_away _ _

theorem angleChange_inverse (h : x ∈ Stereo.Global.overlap i j) :
    angleChange j i (angleChange i j x) = x := by
  rw [angleChange,angleChange,Stereo.point_angular j h,Stereo.angular_point]

theorem angleChange_smooth (h : x ∈ Stereo.Global.overlap i j) :
    ContDiffAt ℝ ∞ (angleChange i j) x := by
  have he := Stereo.Global.smooth_change (q := (0,0,x)) h
  have hc : ContDiff ℝ ∞ (fun y : Plane => ((0:ℝ),(0:ℝ),y)) := by fun_prop
  exact (he.comp x hc.contDiffAt).snd.snd

theorem angleChange_deriv (h : x ∈ Stereo.Global.overlap i j) :
    Surjective (fderiv ℝ (angleChange i j) x) := by
  have hm := angleChange_mem h
  have he : angleChange i j ∘ angleChange j i =ᶠ[𝓝 (angleChange i j x)] id :=
    ((Stereo.Global.overlap_open j i).eventually_mem hm).mono fun _ hu => angleChange_inverse hu
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hi : DifferentiableAt ℝ (angleChange i j) (angleChange j i (angleChange i j x)) := by
    rw [angleChange_inverse h]
    exact (angleChange_smooth h).differentiableAt (by simp)
  rw [fderiv_comp _ hi ((angleChange_smooth hm).differentiableAt (by simp)),
    angleChange_inverse h,fderiv_id] at hd
  intro w
  exact ⟨fderiv ℝ (angleChange j i) (angleChange i j x) w,DFunLike.congr_fun hd w⟩

variable {g g' : Spacetime → Mat} {D D' : Set Spacetime}
    {X N T X' N' T' : Plane → Spacetime}
    {Γ V L Γ' V' L' : ℝ × Plane → Spacetime}
    {K K' B B' : Set Plane} {ε ε' δ δ' : ℝ} {I : Set ℝ}

/-- The initial transition is imposed on an angular neighbourhood.
Along the old collar a metric germ suffices away from the cut, and
its value alone at the cut. The resulting three identities apply on
the entire connected time interval. -/
theorem Family.stereo (h : Family g D X N K Γ V ε) (h' : Family g' D' X' N' K' Γ' V' ε')
    (hl : Opposite g Γ V T B L δ) (hl' : Opposite g' Γ' V' T' B' L' δ')
    (hI : IsPreconnected I) (h₀ : 0 ∈ I)
    (he : I ⊆ Ioo (-ε) ε) (he' : I ⊆ Ioo (-ε') ε')
    (ha : x ∈ Stereo.Global.overlap i j)
    (hx : x ∈ B) (hy : angleChange i j x ∈ B')
    (hg : g (X x) = Rechart.pull (jacMat (Stereo.Φ i j) (X x)) (g' (Stereo.Φ i j (X x))))
    (hc : ∀ᶠ z in 𝓝 x, z ∈ K ∧ angleChange i j z ∈ K' ∧
      X' (angleChange i j z) = Stereo.Φ i j (X z) ∧
      N' (angleChange i j z) = fderiv ℝ (Stereo.Φ i j) (X z) (N z) ∧
      X z ∈ Stereo.Global.domain i j ∧ Gauge.Regular g' (X' (angleChange i j z)) ∧
      ∀ s ∈ I, s ≠ 0 → Rechart.Change (Stereo.Φ i j) g g' (Γ (s,z)))
    (t : ℝ) (ht : t ∈ I) (hd : t ∈ Ioo (-δ) δ) (hd' : t ∈ Ioo (-δ') δ') :
    Γ' (t,angleChange i j x) = Stereo.Φ i j (Γ (t,x)) ∧
    V' (t,angleChange i j x) = fderiv ℝ (Stereo.Φ i j) (Γ (t,x)) (V (t,x)) ∧
    L' (t,angleChange i j x) = fderiv ℝ (Stereo.Φ i j) (Γ (t,x)) (L (t,x)) := by
  have ho : ∀ᶠ z in 𝓝 x, Γ' (t,angleChange i j z) = Stereo.Φ i j (Γ (t,z)) ∧
      V' (t,angleChange i j z) = fderiv ℝ (Stereo.Φ i j) (Γ (t,z)) (V (t,z)) := by
    filter_upwards [hc] with z hz
    obtain ⟨hz,hy,hX,hN,hp,hr,hc⟩ := hz
    exact h.natural h' hI h₀ he he' hz hy hX hN
      ((Stereo.Global.smooth hp).of_le (by simp)) hr hc t ht
  obtain ⟨hz,hy',_,_,hp,_,hc⟩ := hc.self_of_nhds
  obtain ⟨hP,hV⟩ := ho.self_of_nhds
  refine ⟨hP,hV,hl.natural hl' t hd hd' hx hy
    ((h.smooth _ (he ht) _ hz).differentiableAt (by simp))
    ((h'.smooth _ (he' ht) _ hy').differentiableAt (by simp))
    ((angleChange_smooth ha).differentiableAt (by simp)) (angleChange_deriv ha)
    ?_ ?_ (ho.mono fun _ hu => hu.1) hV⟩
  · by_cases hu : t = 0
    · rw [hu,h.initial x hz]
      exact (Stereo.Global.smooth hp).differentiableAt (by simp)
    exact (hc _ ht hu).smooth.differentiableAt (by simp)
  · by_cases hu : t = 0
    · rw [hu,h.initial x hz]
      exact hg
    exact (hc _ ht hu).here


end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
