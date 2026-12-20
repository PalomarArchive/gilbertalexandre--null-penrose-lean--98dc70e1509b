module

public import NullPenrose.Restart.RadialAspect

/-!
# Two stereographic null charts covering the product with the sphere
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


abbrev Direction := Fin 3 → ℝ
abbrev Event := ℝ × ℝ × Direction

/-- Both choices ε = ±1 are positively oriented. -/
def stereo (ε x z : ℝ) : Direction :=
  ![x * σ x z,ε * (z * σ x z),ε * (σ x z - 1)]

def chart (ε : ℝ) (p : Point) : Event :=
  (p 0,p 1,stereo ε (p 2) (p 3))

def patch (ε : ℝ) := {y : Event | 1 + ε * y.2.2 2 ≠ 0}

def sphere := {y : Event | y.2.2 ⬝ᵥ y.2.2 = 1}

def coords (ε : ℝ) (y : Event) : Point :=
  let u := y.2.2
  ![y.1,y.2.1,u 0 / (1+ε*u 2),ε*u 1 / (1+ε*u 2)]

theorem chart_smooth (ε : ℝ) : ContDiff ℝ ∞ (chart ε) := by
  have hs : ContDiff ℝ ∞ (fun p : Point => σ (p 2) (p 3)) := by
    unfold σ
    exact contDiff_const.div (by fun_prop) (by intro; positivity)
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) ?_)
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [stereo] <;> fun_prop

theorem patch_open (ε : ℝ) : IsOpen (patch ε) :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem coords_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (coords ε) (patch ε) := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i <;> simp [coords]
  · fun_prop
  · fun_prop
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => h
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => h

theorem scale_identity (x z : ℝ) : σ x z * (1 + x^2 + z^2) = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (by positivity))

variable {ε : ℝ}

theorem stereo_unit (hε : ε^2 = 1) (x z : ℝ) :
    stereo ε x z ⬝ᵥ stereo ε x z = 1 := by
  simp only [dotProduct,Fin.sum_univ_three,stereo]
  simp
  linear_combination ((z * σ x z)^2 + (σ x z - 1)^2)*hε + σ x z * scale_identity x z

theorem chart_patch (hε : ε^2 = 1) (p : Point) : chart ε p ∈ patch ε := by
  have hp := scale_pos (p 2) (p 3)
  simp [patch,chart,stereo,← mul_assoc,← pow_two,hε]
  exact hp.ne'

theorem coords_chart (hε : ε^2 = 1) (p : Point) :
    coords ε (chart ε p) = p := by
  have hp := scale_pos (p 2) (p 3)
  ext i
  fin_cases i <;> simp [coords,chart,stereo,← mul_assoc,← pow_two,hε,hp.ne']

theorem scale_inverse {u : Direction} (hu : u ⬝ᵥ u = 1) (hε : ε^2 = 1)
    (hh : 1 + ε*u 2 ≠ 0) :
    σ (u 0 / (1+ε*u 2)) (ε*u 1 / (1+ε*u 2)) = 1+ε*u 2 := by
  simp only [dotProduct,Fin.sum_univ_three] at hu
  rw [σ,div_eq_iff (by positivity)]
  apply mul_left_cancel₀ hh
  field_simp
  linear_combination -hu - ((u 1)^2 + (u 2)^2)*hε

theorem chart_coords (hε : ε^2 = 1) {y : Event} (hy : y ∈ sphere) (hc : y ∈ patch ε) :
    chart ε (coords ε y) = y := by
  have hp : 1 + ε*y.2.2 2 ≠ 0 := hc
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  fin_cases i <;> simp [chart,coords,stereo,scale_inverse (u:=y.2.2) hy hε hp,
    hp,← mul_assoc,← pow_two,hε]

theorem covered (y : Event) : y ∈ patch 1 ∨ y ∈ patch (-1) := by
  simp [patch]
  grind


def variation (p v : Point) :=
  -(p 2 * v 2 + p 3 * v 3) * σ (p 2) (p 3)^2

def push (ε : ℝ) (p v : Point) : Event :=
  let c := σ (p 2) (p 3)
  let d := variation p v
  (v 0,v 1,![v 2*c+p 2*d,ε*(v 3*c+p 3*d),ε*d])

def line (p v : Point) (t : ℝ) : Point := p + t • v

lemma line_eq (p v : Point) : line p v 0 = p := by simp [line]

lemma line_derivative (p v : Point) : HasDerivAt (line p v) v 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  rw [one_smul] at hh
  exact hh

lemma line_component (p v : Point) (i : Index) :
    HasDerivAt (fun t => line p v t i) (v i) 0 :=
  hasDerivAt_pi.mp (line_derivative p v) i

lemma line_scale (p v : Point) :
    HasDerivAt (fun t => σ (line p v t 2) (line p v t 3)) (variation p v) 0 := by
  have hp : 0 < 1 + p 2 ^ 2 + p 3 ^ 2 := by positivity
  have hx := line_component p v 2
  have hz := line_component p v 3
  have hh := (hasDerivAt_const (0:ℝ) (2:ℝ)).fun_div
    (((hx.fun_pow 2).const_add 1).fun_add (hz.fun_pow 2)) (by rw [line_eq]; exact hp.ne')
  unfold variation σ
  convert hh using 1
  rw [line_eq,div_pow]
  ring

theorem pushforward (ε : ℝ) (p v : Point) : fderiv ℝ (chart ε) p v = push ε p v := by
  have hd := ((chart_smooth ε).differentiable (by simp) (line p v 0)).hasFDerivAt.comp_hasDerivAt
    0 (line_derivative p v)
  rw [line_eq] at hd
  apply hd.unique
  refine (line_component p v 0).prodMk ((line_component p v 1).prodMk ?_)
  have hs := line_scale p v
  have hx := (line_component p v 2).fun_mul hs
  have hz := ((line_component p v 3).fun_mul hs).const_mul ε
  rw [line_eq] at hx hz
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hz
  · exact (hs.sub_const 1).const_mul ε


theorem spherical_tangent (hε : ε^2 = 1) (p v : Point) :
    (chart ε p).2.2 ⬝ᵥ (push ε p v).2.2 = 0 := by
  simp [chart,stereo,push,dotProduct,Fin.sum_univ_three]
  have he : variation p v + (p 2*v 2 + p 3*v 3) * σ (p 2) (p 3)^2 = 0 := by
    rw [variation,neg_mul,neg_add_cancel]
  linear_combination
    ((p 3 * σ (p 2) (p 3)) * (v 3 * σ (p 2) (p 3) + p 3 * variation p v) +
      (σ (p 2) (p 3) - 1) * variation p v) * hε +
      variation p v * scale_identity (p 2) (p 3) + he

theorem push_dot (hε : ε^2 = 1) (p v w : Point) :
    (push ε p v).2.2 ⬝ᵥ (push ε p w).2.2 =
      σ (p 2) (p 3) ^ 2 * (v 2 * w 2 + v 3 * w 3) := by
  simp [push,dotProduct,Fin.sum_univ_three]
  have he (a b : ℝ) : ε*a*(ε*b) = a*b := by linear_combination a*b*hε
  rw [he,he]
  unfold variation
  linear_combination
    σ (p 2) (p 3)^3 * (p 2*v 2+p 3*v 3) * (p 2*w 2+p 3*w 3) * scale_identity (p 2) (p 3)


namespace Profile

variable (P : Profile)

/-- One metric and Maxwell field on the whole product. Tangent vectors
have angular component orthogonal to the sphere label. -/
def globalMetric (y v w : Event) :=
  -(v.1*w.2.1 + v.2.1*w.1 + P.a y.1 * v.2.1*w.2.1) + P.r y.1 ^ 2 * (v.2.2 ⬝ᵥ w.2.2)

def globalField (Q : ℝ) (y v w : Event) :=
  Q / P.r y.1^2 * (v.1*w.2.1 - v.2.1*w.1)

theorem metric_pullback (hε : ε^2 = 1) (p v w : Point) :
    P.globalMetric (chart ε p) (fderiv ℝ (chart ε) p v) (fderiv ℝ (chart ε) p w) =
      pair (P.metric p) v w := by
  rw [globalMetric,pushforward,pushforward,push_dot hε,metric,metric_pair]
  simp [chart,push,height]
  ring

theorem field_pullback (Q : ℝ) (ε : ℝ) (p v w : Point) :
    P.globalField Q (chart ε p) (fderiv ℝ (chart ε) p v) (fderiv ℝ (chart ε) p w) =
      pair (P.field Q p) v w := by
  rw [globalField,pushforward,pushforward]
  simp [chart,push,field,electricTable,pair,dotProduct,mulVec,Fin.sum_univ_four]
  ring

theorem coverage (Q : ℝ) {y : Event} (hy : y ∈ sphere) :
    ∃ (ε : ℝ) (p : Point), ε^2 = 1 ∧ chart ε p = y ∧
      ∀ v w, P.globalMetric y (fderiv ℝ (chart ε) p v) (fderiv ℝ (chart ε) p w) =
          pair (P.metric p) v w ∧
        P.globalField Q y (fderiv ℝ (chart ε) p v) (fderiv ℝ (chart ε) p w) =
          pair (P.field Q p) v w := by
  obtain ⟨ε,hε,hp⟩ : ∃ ε : ℝ, ε^2 = 1 ∧ y ∈ patch ε := by
    rcases covered y with h | h
    · exact ⟨1,one_pow _,h⟩
    · exact ⟨-1,by norm_num,h⟩
  have he := chart_coords hε hy hp
  refine ⟨ε,coords ε y,hε,he,fun v w => ?_⟩
  generalize coords ε y = p at *
  subst y
  exact ⟨P.metric_pullback hε p v w,P.field_pullback Q ε p v w⟩


end Profile

def orientation (ε : ℝ) (p : Point) :=
  Matrix.det (Matrix.of ![(chart ε p).2.2,
    (fderiv ℝ (chart ε) p (Pi.single 2 (1:ℝ))).2.2,
    (fderiv ℝ (chart ε) p (Pi.single 3 (1:ℝ))).2.2])

theorem orientation_eq (hε : ε^2 = 1) (p : Point) :
    orientation ε p = σ (p 2) (p 3)^2 := by
  simp [orientation,pushforward,chart,stereo,push,variation,Matrix.det_fin_three]
  linear_combination
    σ (p 2) (p 3)^2 * (σ (p 2) (p 3) * (1 + p 2^2 + p 3^2) - 1) * hε +
    σ (p 2) (p 3)^2 * scale_identity (p 2) (p 3)

theorem orientation_pos (hε : ε^2 = 1) (p : Point) : 0 < orientation ε p := by
  rw [orientation_eq hε]
  exact sq_pos_of_pos (scale_pos _ _)

end

end NullPenrose.ShearedFit.RN.RadialChart
