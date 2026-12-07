/-
Copyright (c) 2026 Jiajun Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiajun Wu
-/

import Mathlib

/-!
The definition of ProjectivePoint and ProjectiveLine, with proof that they satisfy the axioms
of a ProjectivePlane.
-/

-- set_option pp.proofs true

open Module
open Submodule
open LinearMap
open Matrix
open scoped Matrix
open LinearIndependent
open LinearEquiv
open Configuration

/--
An abbreviation for `ℝ³`.
-/
abbrev V := Fin 3 → ℝ

/--
A point in the real projective plane, represented by a one-dimensional linear subspace of ℝ³`.
-/
structure ProjectivePoint where
  /--
  The underlying subspace of a ProjectivePoint.
  -/
  space : Submodule ℝ V
  dim_eq : finrank ℝ space = 1

/--
A line in the real projective plane, represented by a two-dimensional linear subspace of ℝ³.
-/
structure ProjectiveLine where
  /--
  The underlying subspace of a ProjectiveLine.
  -/
  space : Submodule ℝ V
  dim_eq : finrank ℝ space = 2

/--
Incidence between a projective point and a projective line. A point lies on a line if its
representing subspace is contained in the subspace representing the line.
-/
instance : Membership ProjectivePoint ProjectiveLine where
  mem L P := P.space ≤ L.space

@[simp]
theorem mem_iff_on {P : ProjectivePoint} {L : ProjectiveLine} :
    P ∈ L ↔ P.space ≤ L.space := by
  rfl

/--
The intersection of two planes in ℝ³ have dimension at least one.
-/
theorem intersection_dim_ge_one {U W : Submodule ℝ V}
    (hU : finrank ℝ U = 2) (hW : finrank ℝ W = 2) :
    1 ≤ finrank ℝ (U ⊓ W :) := by
  have h := finrank_sup_add_finrank_inf_eq U W
  have h1 := finrank_le (U ⊔ W :)
  have h2 : finrank ℝ V = 3 := by simp
  omega

theorem le_of_finrank_inf_ge {U W : Submodule ℝ V}
    (hU : finrank ℝ U = 2) (hUW : finrank ℝ (U ⊓ W :) ≥ 2) :
    U ≤ W := by
  have h : U ⊓ W = U := by
    apply eq_of_le_of_finrank_le inf_le_left
    grind
  rw [← h]
  simp

/--
The intersection of two distinct planes in ℝ³ have dimension at most one.
-/
theorem intersection_dim_le_one {U W : Submodule ℝ V}
    (hU : finrank ℝ U = 2) (hW : finrank ℝ W = 2) (hne : U ≠ W) :
    finrank ℝ (U ⊓ W :) ≤ 1 := by
  contrapose! hne
  have h1 : finrank ℝ (U ⊓ W :) ≥ 2 := by omega
  refine le_antisymm (le_of_finrank_inf_ge hU h1) ?_
  apply le_of_finrank_inf_ge hW
  rw [inf_comm]
  exact h1

/--
The intersection of two distinct planes in ℝ³ have dimension equal to one.
-/
theorem intersection_dim_eq_one {U W : Submodule ℝ V}
    (hU : finrank ℝ U = 2) (hW : finrank ℝ W = 2) (hne : U ≠ W) :
    finrank ℝ (U ⊓ W :) = 1 :=
  le_antisymm (intersection_dim_le_one hU hW hne) (intersection_dim_ge_one hU hW)

/--
Two ProjectivePoints are equal if their corresponding spaces are equal.
-/
theorem point_eq_of_space_eq {P Q : ProjectivePoint} (h : P.space = Q.space) :
    P = Q := by
  cases P
  cases Q
  congr

/--
Two ProjectiveLines are equal if their corresponding spaces are equal.
-/
theorem line_eq_of_space_eq {L1 L2 : ProjectiveLine} (h : L1.space = L2.space) :
    L1 = L2 := by
  cases L1
  cases L2
  congr


/--
A ProjectivePoint at which two different ProjectiveLines intersect.
-/
@[simp]
def intersectionPoint {L1 L2 : ProjectiveLine} (hne : L1 ≠ L2) : ProjectivePoint where
  space := L1.space ⊓ L2.space
  dim_eq := intersection_dim_eq_one L1.dim_eq L2.dim_eq (mt line_eq_of_space_eq hne)

/-
intersectionPoint lies on both lines.
-/

theorem intersectionPoint_on_left {L1 L2 : ProjectiveLine} (hne : L1 ≠ L2) :
    (intersectionPoint hne) ∈ L1 := by
  simp

theorem intersectionPoint_on_right {L1 L2 : ProjectiveLine} (hne : L1 ≠ L2) :
    (intersectionPoint hne) ∈ L2 := by simp

/--
Any two different ProjectiveLines have a common ProjectivePoint.
-/
theorem projective_lines_intersect_exists {L1 L2 : ProjectiveLine} (hne : L1 ≠ L2) :
    ∃ P : ProjectivePoint, P ∈ L1 ∧ P ∈ L2 := by
  exact ⟨intersectionPoint hne, ⟨intersectionPoint_on_left hne, intersectionPoint_on_right hne⟩⟩

/--
Any ProjectivePoint that lies on both ProjectiveLines must be the intersectionPoint.
-/
theorem common_point_eq_intersectionPoint {L1 L2 : ProjectiveLine}
    (hne : L1 ≠ L2) {Q : ProjectivePoint}
    (hQ1 : Q ∈ L1) (hQ2 : Q ∈ L2) :
    Q = intersectionPoint hne := by
  apply point_eq_of_space_eq
  simp only [intersectionPoint]
  refine eq_of_le_of_finrank_eq (le_inf hQ1 hQ2) ?_
  rw [Q.dim_eq, intersection_dim_eq_one L1.dim_eq L2.dim_eq (mt line_eq_of_space_eq hne)]

/--
The intersectionPoint of two different ProjectiveLines exists and is unique.
-/
theorem projective_lines_intersect_unique {L1 L2 : ProjectiveLine} (hne : L1 ≠ L2) :
    ∃! P : ProjectivePoint, P ∈ L1 ∧ P ∈ L2 := by
  refine ⟨intersectionPoint hne,
    ⟨intersectionPoint_on_left hne, intersectionPoint_on_right hne⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  exact common_point_eq_intersectionPoint hne hy1 hy2

/-
Now we begin to show the dual statement:
any two different ProjectivePoints determine a unique ProjectiveLine
-/

/--
Any two one-dimensional subspace whose intersection's dimension equals one must be equal.
-/
theorem eq_of_finrank_inf_eq_one {U W : Submodule ℝ V}
    (hU : finrank ℝ U = 1) (hW : finrank ℝ W = 1) (h : finrank ℝ ↥(U ⊓ W) = 1) :
    (U = W) := by
  have h1 : (U ⊓ W) = U := by
    refine eq_of_le_of_finrank_eq inf_le_left ?_
    rw [h, hU]
  have h2 : (U ⊓ W) = W := by
    refine eq_of_le_of_finrank_eq inf_le_right ?_
    rw [h, hW]
  exact h1.symm.trans h2

/--
The intersection of the spaces of any two different ProjectivePoint has dimension zero.
-/
theorem point_intersection_dim_eq_zero {P1 P2 : ProjectivePoint} (hne : P1 ≠ P2) :
    finrank ℝ ↥(P1.space ⊓ P2.space) = 0 := by
  contrapose hne
  have h1 : finrank ℝ ↥(P1.space ⊓ P2.space) ≤ finrank ℝ P1.space := by
    exact finrank_mono inf_le_left
  have h2 : finrank ℝ ↥(P1.space ⊓ P2.space) = 1 := by
    rw [P1.dim_eq] at h1
    omega
  refine point_eq_of_space_eq (eq_of_finrank_inf_eq_one P1.dim_eq P2.dim_eq h2)

/--
The sum (⊔) of the spaces of two different ProjectivePoints has dimension two.
-/
theorem point_union_dim_eq_two {P1 P2 : ProjectivePoint} (hne : P1 ≠ P2) :
    finrank ℝ ↥(P1.space ⊔ P2.space) = 2 := by
  have h := finrank_sup_add_finrank_inf_eq P1.space P2.space
  simpa [point_intersection_dim_eq_zero hne, P1.dim_eq, P2.dim_eq] using h

/--
The ProjectiveLine through two different ProjectivePoints.
-/
def lineThrough {P1 P2 : ProjectivePoint} (hne : P1 ≠ P2) : ProjectiveLine where
  space := P1.space ⊔ P2.space
  dim_eq := point_union_dim_eq_two hne

/-
Clearly, two ProjectivePoints lie on the lineThrough them.
-/

theorem left_on_lineThrough {P1 P2 : ProjectivePoint} (hne : P1 ≠ P2) :
    P1 ∈ (lineThrough hne) := le_sup_left

theorem right_on_lineThrough {P1 P2 : ProjectivePoint} (hne : P1 ≠ P2) :
    P2 ∈ (lineThrough hne) := le_sup_right

/--
A line that passes through two ProjectivePoints must be their lineThrough.
-/
theorem common_line_eq_lineThrough {P1 P2 : ProjectivePoint}
    (hne : P1 ≠ P2) {L : ProjectiveLine}
    (hP1 : P1 ∈ L) (hP2 : P2 ∈ L) :
    L = lineThrough hne := by
  apply line_eq_of_space_eq
  simp only [lineThrough]
  apply Eq.symm
  refine eq_of_le_of_finrank_eq ?_ ?_
  · exact sup_le hP1 hP2
  · rw [point_union_dim_eq_two hne, L.dim_eq]

/--
The lineThrough two different ProjectivePoints exists and is unique.
-/
theorem projective_points_determine_unique {P1 P2 : ProjectivePoint} (hne : P1 ≠ P2) :
    ∃! L : ProjectiveLine, P1 ∈ L ∧ P2 ∈ L := by
  refine ⟨lineThrough hne, ⟨left_on_lineThrough hne, right_on_lineThrough hne⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  exact common_line_eq_lineThrough hne hy1 hy2

/--
Given any ProjectiveLine, there exists a ProjectivePoint not on that line.
-/
theorem exists_point_not_on_line (L : ProjectiveLine) :
    ∃ P : ProjectivePoint, P ∉ L := by
  have hne : L.space ≠ ⊤:= by
    by_contra heq
    have h_dim : finrank ℝ L.space = finrank ℝ (⊤ : Submodule ℝ V) := by
      rw [heq]
    simp [L.dim_eq] at h_dim
  have hle : L.space < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have h : ∃ x ∈ (⊤ : Submodule ℝ V), x ∉ L.space :=
    SetLike.exists_of_lt hle
  rcases h with ⟨v, -, hv⟩
  have hn0 : v ≠ 0 := by
    contrapose hv
    simp [hv]
  have hdim : finrank ℝ (Submodule.span ℝ {v}) = 1 :=
    finrank_span_singleton hn0
  use ⟨Submodule.span ℝ {v}, hdim⟩
  simpa using hv

/--
Given any ProjectivePoint, there exists a ProjectiveLine not through that point.
-/
theorem exists_line_not_through_point (P : ProjectivePoint) :
    ∃ L : ProjectiveLine, P ∉ L := by
  have ⟨q, hq⟩: ∃ Q, IsCompl P.space Q :=
    Submodule.exists_isCompl P.space
  have hdim : finrank ℝ P.space + finrank ℝ q = finrank ℝ V :=
    finrank_add_eq_of_isCompl hq
  simp [P.dim_eq] at hdim
  have hq2 : finrank ℝ q = 2 := by omega
  use ⟨q, hq2⟩
  simp only [mem_iff_on]
  by_contra hpq
  have hdim2 : finrank ℝ (P.space ⊓ q :) = 1 := by
    rw [inf_eq_left.mpr hpq, P.dim_eq]
  have hdim3 : finrank ℝ (P.space ⊓ q :) = 0 := by
    rw [hq.inf_eq_bot, finrank_bot]
  rw [hdim2] at hdim3
  omega

/--
If two ProjectivePoints lie on two ProjectiveLines, either the two ProjectivePoints are equal,
or the two ProjectiveLines are equal.
-/
theorem incidence_eq_or_eq {P1 P2 : ProjectivePoint} {L1 L2 : ProjectiveLine}
    (h11 : P1 ∈ L1) (h21 : P2 ∈ L1)
    (h12 : P1 ∈ L2) (h22 : P2 ∈ L2) :
    P1 = P2 ∨ L1 = L2 := by
  by_cases h : L1 = L2
  · simp [h]
  · left
    have hP1 : P1 = intersectionPoint h :=
      common_point_eq_intersectionPoint h h11 h12
    have hP2 : P2 = intersectionPoint h :=
      common_point_eq_intersectionPoint h h21 h22
    simp [hP1, hP2]

/--
The dot product with a fixed vector `a` in three-dimensional real space,
viewed as a linear map in the second argument.
-/
def dotWith (a : V) : V →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' := dotProduct_add a
  map_smul' c x := dotProduct_smul c a x

@[simp]
theorem dotWith_apply (a x : V) : dotWith a x = a ⬝ᵥ x := rfl

/--
A function that dots with a vector `a` is not zero if `a` is not zero.
-/
theorem dotWith_ne_zero {a : V} (ha : a ≠ 0) :
    dotWith a ≠ 0 := by
  contrapose! ha
  have h0 : (dotWith a) (![1, 0, 0] : V) = 0 := by rw [ha]; rfl
  have h1 : (dotWith a) (![0, 1, 0] : V) = 0 := by rw [ha]; rfl
  have h2 : (dotWith a) (![0, 0, 1] : V) = 0 := by rw [ha]; rfl
  simp [vecHead, vecTail] at h0 h1 h2
  funext i
  fin_cases i <;> simp [*]

/--
The kernel of a nonzero linear map from `ℝ³` to `ℝ` has dimension two.
-/
theorem finrank_ker_eq_two {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    finrank ℝ (ker f) = 2 := by
  have hle : finrank ℝ f.range ≤ finrank ℝ ℝ :=
    finrank_le f.range
  simp at hle
  have hne : finrank ℝ f.range ≠ 0 := by
    by_contra h
    apply hf
    rw [← range_eq_bot, finrank_eq_zero.mp h]
  have hdim : finrank ℝ f.range + finrank ℝ f.ker = finrank ℝ V :=
    finrank_range_add_finrank_ker f
  simp at hdim
  omega

/--
A ProjectivePoint whose space is `span(v)`, where `v` is a nonzero vector.
-/
def pointOf {v : V} (hv : v ≠ 0) : ProjectivePoint where
  space := span ℝ {v}
  dim_eq := finrank_span_singleton hv

/--
A ProjectiveLine whose space is the kernel of a nonzero function `f`.
-/
def lineOf {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ProjectiveLine where
  space := ker f
  dim_eq := finrank_ker_eq_two hf

/--
`pointOf v` lies on `lineOf f` if and only if `f v=0`.
-/
theorem pointOf_mem_lineOf_iff {v : V} {hv : v ≠ 0} {f : V →ₗ[ℝ] ℝ} {hf : f ≠ 0} :
    pointOf hv ∈ lineOf hf ↔ f v = 0 := by
  constructor
  · intro h
    simpa [pointOf, lineOf] using h
  · intro h
    simpa [pointOf, lineOf]

/--
There exist three points and three lines such that `p₂` and `p₃` lie on `l₂`, `p₂` lies on `l₃`,
and none of the other incidences in the statement hold. This is the `exists_config` field
required by `Configuration.ProjectivePlane`.
-/
theorem exists_projective_configuration :
    ∃ (p₁ p₂ p₃ : ProjectivePoint) (l₁ l₂ l₃ : ProjectiveLine),
    p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧
    p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
  have e100 : (![1, 0, 0] : V) ≠ 0 := by simp
  have e010 : (![0, 1, 0] : V) ≠ 0 := by simp
  have e001 : (![0, 0, 1] : V) ≠ 0 := by simp
  have e111 : (![1, 1, 1] : V) ≠ 0 := by simp
  refine ⟨pointOf e111, pointOf e010, pointOf e100,
          lineOf (dotWith_ne_zero e111),
          lineOf (dotWith_ne_zero e001),
          lineOf (dotWith_ne_zero e100), ?_⟩
  simp [-mem_iff_on, pointOf_mem_lineOf_iff]

/--
`ProjectivePoint` and `ProjectiveLine`, with incidence given by subspace containment,
form a projective plane in the sense of Mathlib's `Configuration.ProjectivePlane`.
-/
instance : ProjectivePlane ProjectivePoint ProjectiveLine where
  exists_point := exists_point_not_on_line
  exists_line := exists_line_not_through_point
  eq_or_eq := incidence_eq_or_eq
  mkPoint := by
    intro l1 l2 hne
    exact intersectionPoint hne
  mkPoint_ax := by
    intro l1 l2 hne
    exact ⟨intersectionPoint_on_left hne, intersectionPoint_on_right hne⟩
  mkLine := by
    intro p1 p2 hne
    exact lineThrough hne
  mkLine_ax := by
    intro p1 p2 hne
    exact ⟨left_on_lineThrough hne, right_on_lineThrough hne⟩
  exists_config := exists_projective_configuration
