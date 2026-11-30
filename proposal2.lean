/-
Copyright (c) 2026 Teddy Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Wu
-/

import Mathlib

/-!
The definition of ProjectivePoint and ProjectiveLine, with proof that they satisfy the axioms
of a ProjectivePlane.
-/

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

/-- An abbreviation for `ℝ^{3×3}`. -/
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

/-! ## Step 1: Formalise collinearity.
First, we define collinearity and show that collinear iff determinant equals 0.
Thus Pappus theorem can be described algebraically.
-/

/-- Three ProjectivePoint are collinear if they lie on some ProjectiveLine. -/
def ProjectiveCollinear (P Q R : ProjectivePoint) : Prop :=
  ∃ L : ProjectiveLine, P ∈ L ∧ Q ∈ L ∧ R ∈ L

/-- A matrix's rows are linearly independent iff the determinant of that matrix is 0. -/
theorem not_linearIndependent_iff_det_eq_zero (A : M) :
    ¬ LinearIndependent ℝ A ↔ A.det = 0 := by
  constructor
  · exact det_eq_zero_of_not_linearIndependent_rows
  · intro hdet hli
    have hu : IsUnit A := linearIndependent_rows_iff_isUnit.mp hli
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
    exact hu hdet

lemma exists_ge_finrank_succ [FiniteDimensional ℝ V] (p : Submodule ℝ V)
    (hp : finrank ℝ p < finrank ℝ V) :
    ∃ q : Submodule ℝ V, p ≤ q ∧ finrank ℝ q = finrank ℝ p + 1 := by
  have hne : p < ⊤ := by
    contrapose! hp
    simp only [not_lt_top_iff] at hp
    rw [hp]
    simp
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (p := p) (q := ⊤) hne
  have hv0 : v ≠ 0 := by
      contrapose hv
      simp [hv]
  refine ⟨p ⊔ ℝ ∙ v, le_sup_left, ?_⟩
  have h := finrank_sup_add_finrank_inf_eq p (ℝ ∙ v)
  rw [finrank_span_singleton hv0,
      ((disjoint_span_singleton' hv0).mpr hv).eq_bot] at h
  simpa using h

lemma exists_ge_finrank_eq [FiniteDimensional ℝ V] {p : Submodule ℝ V} {n : ℕ}
    (hpn : finrank ℝ p ≤ n) (hn : n ≤ finrank ℝ V) :
    ∃ q : Submodule ℝ V, p ≤ q ∧ finrank ℝ q = n := by
  induction n, hpn using Nat.le_induction with
  | base => use p
  | succ n hpn ih =>
    obtain ⟨q, hpq, hq⟩ := ih (by omega)
    obtain ⟨r, hqr, hr⟩ := exists_ge_finrank_succ q (by omega)
    refine ⟨r, hpq.trans hqr, ?_⟩
    rw [hr, hq]

/-- Three vectors are not linearly independent iff the dimension of their span ≤ 2. -/
theorem not_linearIndependent_iff_finrank_le_two (u v w : V) :
    ¬ LinearIndependent ℝ ![u, v, w] ↔
    finrank ℝ (span ℝ {u, v, w}) ≤ 2 := by
  have hr : Set.range ![u, v, w] = ({u, v, w} : Set V) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have h3 : finrank ℝ (span ℝ ({u, v, w} : Set V)) ≤ 3 := by
    have h := finrank_le (span ℝ {u, v, w})
    simpa using h
  rw [linearIndependent_iff_card_eq_finrank_span, hr, Fintype.card_fin]
  simp [Set.finrank]
  omega

/-- The span of three vectors is a subspace of L iff each vector lies in L. -/
theorem span_range_le_iff {u v w : V} {L : Submodule ℝ V} :
    span ℝ {u, v, w} ≤ L ↔ u ∈ L ∧ v ∈ L ∧ w ∈ L := by
  simp [span_le, Set.subset_def]

/--
Three vectors lie on the underlying space of some ProjectiveLine iff they are
linearly dependent.
-/
theorem mem_ProjectiveLine_iff_not_linearIndependent (u v w : V) :
    (∃ L : ProjectiveLine, u ∈ L.space ∧ v ∈ L.space ∧ w ∈ L.space)
    ↔ (¬ LinearIndependent ℝ ![u, v, w]) := by
  rw [not_linearIndependent_iff_finrank_le_two]
  simp only [← span_range_le_iff]
  constructor
  · rintro ⟨L, hL⟩
    have h := finrank_mono hL
    simpa [L.dim_eq] using h
  · intro h
    let S : Submodule ℝ V := span ℝ {u, v, w}
    have hle : 2 ≤ finrank ℝ V := by simp
    have ⟨L, ⟨hL1, hL2⟩⟩ := exists_ge_finrank_eq h hle
    use {space := L, dim_eq := hL2}

/-- Three vectors are collinear iff the matrix formed by them has determinant equals 0. -/
theorem collinear_iff_det_zero
    {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ProjectiveCollinear (pointOf hu) (pointOf hv) (pointOf hw) ↔ det ![u, v, w] = 0 := by
  simp only [ProjectiveCollinear, pointOf, mem_iff_on, span_singleton_le_iff_mem]
  rw [← not_linearIndependent_iff_det_eq_zero ![u, v, w],
      ← mem_ProjectiveLine_iff_not_linearIndependent]

/-!
It it more convient to descrive a ProjectiveLine using a vector rather than a functional,
so we define lineOfNormal as follows.
-/

/-- A ProjectiveLine determined by the normal vector of its underlying space. -/
def lineOfNormal {v : V} (hv : v ≠ 0) : ProjectiveLine :=
  lineOf (dotWith_ne_zero hv)

/-- Incidence implies zero dot product. -/
theorem pointOf_mem_lineOfNormal_iff {u v : V} {hu : u ≠ 0} {hv : v ≠ 0} :
    pointOf hu ∈ lineOfNormal hv ↔ v ⬝ᵥ u = 0 := by
  simp [pointOf, lineOfNormal, lineOf]

/-! # Step 2: Describe lineThrough and intersectionPoint using cross product.
Now that ProjectivePoint and ProjectiveLine are described by vectors, we can now show
that lineThrough and intersectionPoint are both described by cross product.
-/

/-- If `u` and `v` are linearly independent, then `u` is non-zero. -/
theorem ne_zero_left_of_li {u v : V} (h : LinearIndependent ℝ ![u, v]) : u ≠ 0 := by
  simpa using h.ne_zero 0

/-- If `u` and `v` are linearly independent, then `v` is non-zero. -/
theorem ne_zero_right_of_li {u v : V} (h : LinearIndependent ℝ ![u, v]) : v ≠ 0 := by
  simpa using h.ne_zero 1

/-- Linearly independent vectors have non-zero cross product. -/
theorem cross_ne_zero_of_li
    {u v : V}
    (h : LinearIndependent ℝ ![u, v]) :
    u ⨯₃ v ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent]
  exact h

/--
If `u` and `v` are linearly independent, then the PorjectivePoint determined by
`u` and `v` are different.
-/
theorem pointOf_ne_of_li {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    pointOf (ne_zero_left_of_li h) ≠ pointOf (ne_zero_right_of_li h) := by
  simp only [pointOf, ne_eq, ProjectivePoint.mk.injEq]
  rw [pair_iff] at h
  contrapose! h
  have hu : u ∈ ℝ ∙ v := by
    simp [← h]
  have ⟨a, ha⟩ := mem_span_singleton.mp hu
  refine ⟨1, -a, ?_, ?_⟩
  · simp [ha]
  · simp

/--
If `u` and `v` are linearly independent, then the ProjectiveLine determined by
`u` and `v` are different.
-/
theorem lineOf_ne_of_li {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    lineOfNormal (ne_zero_left_of_li h) ≠ lineOfNormal (ne_zero_right_of_li h) := by
  intro heq
  simp only [lineOfNormal, lineOf, ProjectiveLine.mk.injEq] at heq
  let x : V := u ⨯₃ (u ⨯₃ v)
  have h1 : v ⬝ᵥ (u ⨯₃ (u ⨯₃ v)) = -((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  have hu : x ∈ (dotWith u).ker := by simp [x]
  have hv : x ∉ (dotWith v).ker := by
    simp only [mem_ker, dotWith_apply, x]
    rw [h1]
    simpa [crossProduct_ne_zero_iff_linearIndependent] using h
  apply hv
  rw [← heq]
  exact hu

/--
The lineThrough two different ProjectivePoints determined by `u` and `v` is a ProjectiveLine
determined by `u ⨯ v`.
-/
theorem cross_represents_lineThrough
    {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    lineThrough (pointOf_ne_of_li h) = lineOfNormal (cross_ne_zero_of_li h) := by
  symm
  apply common_line_eq_lineThrough
  · rw [pointOf_mem_lineOfNormal_iff, dotProduct_comm, dot_self_cross]
  · rw [pointOf_mem_lineOfNormal_iff, dotProduct_comm, dot_cross_self]

/--
The intersectionPoint of two different ProjectiveLines determined by `u` and `v` is a
ProjectivePoint determined by `u ⨯ v`.
-/
theorem cross_represents_intersection
    {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    intersectionPoint (lineOf_ne_of_li h) = pointOf (cross_ne_zero_of_li h) := by
  symm
  apply common_point_eq_intersectionPoint
  · rw [pointOf_mem_lineOfNormal_iff, dot_self_cross]
  · rw [pointOf_mem_lineOfNormal_iff, dot_cross_self]

/-! # Step 3: Show a weaker version of Pappus theeorem in coordinate form
Using the tools we already have, Pappus theorem says a determinant consisting cross products
is zero. By assuming the two lines in the statement are x and y axis, the calculation can
be reduced significantly and ring can close the goal.
-/

/--
The algebraic identity representing a special case of Pappus theorem, where the two lines are
the x and y axis.
-/
theorem pappus_det {A B C A' B' C' : V}
    (hA : A 0 = 0) (hB : B 0 = 0) (hC : C 0 = 0)
    (hA' : A' 1 = 0) (hB' : B' 1 = 0) (hC' : C' 1 = 0) :
    det ![(A ⨯₃ B') ⨯₃ (A' ⨯₃ B),
          (A ⨯₃ C') ⨯₃ (A' ⨯₃ C),
          (B ⨯₃ C') ⨯₃ (B' ⨯₃ C)] = 0 := by
  rw [det_fin_three, crossProduct]
  simp [hA, hB, hC, hA', hB', hC']
  ring

/--
If `p` and `q` are LI, `r` and `s` are LI, and `p ⨯ q` and `r ⨯ s` are LI, then
lineThough the ProjectivePoints `p` and `q` is not equal to lineThough the
ProjectivePoints `r` and `s`.
-/
theorem lineThrough_ne_of_li {p q r s : V}
    (hpq : LinearIndependent ℝ ![p, q]) (hrs : LinearIndependent ℝ ![r, s])
    (hn : LinearIndependent ℝ ![p ⨯₃ q, r ⨯₃ s]) :
    lineThrough (pointOf_ne_of_li hpq) ≠ lineThrough (pointOf_ne_of_li hrs) := by
  simp only [cross_represents_lineThrough hpq, cross_represents_lineThrough hrs]
  exact lineOf_ne_of_li hn

/--
If `p` and `q` are LI, `r` and `s` are LI, and `p ⨯ q` and `r ⨯ s` are LI, then
lineThough the ProjectivePoints `p` and `q` is not equal to lineThough the
ProjectivePoints `r` and `s`. Their intersection is the ProjectivePoint represented
by `(p ⨯ q) ⨯ (r ⨯ s)`.
-/
theorem intersection_eq_cross_cross {p q r s : V}
    (hpq : LinearIndependent ℝ ![p, q]) (hrs : LinearIndependent ℝ ![r, s])
    (hn : LinearIndependent ℝ ![p ⨯₃ q, r ⨯₃ s]) :
    intersectionPoint (lineThrough_ne_of_li hpq hrs hn) = pointOf (cross_ne_zero_of_li hn) := by
  symm
  apply common_point_eq_intersectionPoint
  · rw [cross_represents_lineThrough hpq, pointOf_mem_lineOfNormal_iff, dot_self_cross]
  · rw [cross_represents_lineThrough hrs, pointOf_mem_lineOfNormal_iff, dot_cross_self]

/--
A special case of pappus theorem where the two lines are x and y axis, stated using
coordinates and linear independence.
-/
theorem pappus_coord {A B C A' B' C' : V}
    (hA : A 0 = 0) (hB : B 0 = 0) (hC : C 0 = 0)
    (hA' : A' 1 = 0) (hB' : B' 1 = 0) (hC' : C' 1 = 0)
    (h1 : LinearIndependent ℝ ![A, B']) (h2 : LinearIndependent ℝ ![A', B])
    (hX : LinearIndependent ℝ ![A ⨯₃ B', A' ⨯₃ B])
    (h3 : LinearIndependent ℝ ![A, C']) (h4 : LinearIndependent ℝ ![A', C])
    (hY : LinearIndependent ℝ ![A ⨯₃ C', A' ⨯₃ C])
    (h5 : LinearIndependent ℝ ![B, C']) (h6 : LinearIndependent ℝ ![B', C])
    (hZ : LinearIndependent ℝ ![B ⨯₃ C', B' ⨯₃ C]) :
    ProjectiveCollinear
      (intersectionPoint (lineThrough_ne_of_li h1 h2 hX))
      (intersectionPoint (lineThrough_ne_of_li h3 h4 hY))
      (intersectionPoint (lineThrough_ne_of_li h5 h6 hZ)) := by
  rw [intersection_eq_cross_cross h1 h2 hX,
      intersection_eq_cross_cross h3 h4 hY,
      intersection_eq_cross_cross h5 h6 hZ]
  rw [collinear_iff_det_zero]
  simp [pappus_det hA hB hC hA' hB' hC']

/-! ## Step 4: Show invertible linear transformation preserves projective relation.
To show the general version of Pappus theorem, we need to find an invertible linear
transformation sending any two different lines to x and y axis, and show that this
thransformation preserves incidence and collinearity.
-/

/-- The image of a projective point under an invertible linear map. -/
def mapPoint (T : V ≃ₗ[ℝ] V) (P : ProjectivePoint) : ProjectivePoint where
  space := P.space.map (T : V →ₗ[ℝ] V)
  dim_eq := by
    have h := T.finrank_map_eq P.space
    rw [P.dim_eq] at h
    exact h

/-- The image of a projective line under an invertible linear map. -/
def mapLine (T : V ≃ₗ[ℝ] V) (L : ProjectiveLine) : ProjectiveLine where
  space := L.space.map (T : V →ₗ[ℝ] V)
  dim_eq := by
    have h := T.finrank_map_eq L.space
    rw [L.dim_eq] at h
    exact h

@[simp]
theorem mapPoint_space (T : V ≃ₗ[ℝ] V) (P : ProjectivePoint) :
    (mapPoint T P).space = P.space.map (T : V →ₗ[ℝ] V) := rfl

@[simp]
theorem mapLine_space (T : V ≃ₗ[ℝ] V) (L : ProjectiveLine) :
    (mapLine T L).space = L.space.map (T : V →ₗ[ℝ] V) := rfl

/-- An invertible linear transformation preserves incidence. -/
theorem linearEquiv_preserves_incidence (T : V ≃ₗ[ℝ] V)
    (P : ProjectivePoint) (L : ProjectiveLine) :
    mapPoint T P ∈ mapLine T L ↔ P ∈ L := by
  simp only [mem_iff_on, mapPoint_space, mapLine_space]
  rw [map_le_map_iff_of_injective]
  exact T.injective

/--
Given an invertible linear map `T`, a map sending a ProjectivePoint to its image under `T`
is injective.
-/
theorem mapPoint_injective (T : V ≃ₗ[ℝ] V) : Function.Injective (mapPoint T) := by
  simp only [Function.Injective, mapPoint, ProjectivePoint.mk.injEq]
  intro a1 a2 h
  have h1 := map_injective_of_injective T.injective h
  exact point_eq_of_space_eq h1

/-- The image of two different ProjectivePoint under an invertible linear map is different. -/
theorem mapPoint_ne (T : V ≃ₗ[ℝ] V) {P Q : ProjectivePoint} (h : P ≠ Q) :
    mapPoint T P ≠ mapPoint T Q := by
  contrapose h
  apply mapPoint_injective T
  exact h

/-- Given an invertible linear map `T` and a ProjectivePoint `P`, `T⁻¹(T(P))=P`. -/
theorem mapPoint_symm_mapPoint (T : V ≃ₗ[ℝ] V) (P : ProjectivePoint) :
    mapPoint T.symm (mapPoint T P) = P := by
  apply point_eq_of_space_eq
  simp only [mapPoint_space]
  rw [← map_comp, symm_comp]
  simp

/-- `T` sends the ProjectivePoint represented by `v` to the ProjectivePoint represented by `T v`. -/
theorem mapPoint_pointOf (T : V ≃ₗ[ℝ] V) {v : V} (hv : v ≠ 0) :
    mapPoint T (pointOf hv) = pointOf (T.map_ne_zero_iff.mpr hv) := by
  simp only [mapPoint, pointOf, ProjectivePoint.mk.injEq]
  rw [← Set.image_singleton, Submodule.map_span]
  rfl

/-- `T` sends the lineThrough `P, Q` to the lineThrough `T P, T Q`. -/
theorem mapLine_lineThrough (T : V ≃ₗ[ℝ] V) {P Q : ProjectivePoint} (hne : P ≠ Q) :
    mapLine T (lineThrough hne) = lineThrough (mapPoint_ne T hne) := by
  simp [mapLine, lineThrough]

/--
If three ProjectivePoint are collinear, their image under an invertible linear map
are also collinear.
-/
lemma collinear_mapPoint (T : V ≃ₗ[ℝ] V) {P Q R : ProjectivePoint}
    (h : ProjectiveCollinear P Q R) :
    ProjectiveCollinear (mapPoint T P) (mapPoint T Q) (mapPoint T R) := by
  obtain ⟨L, hP, hQ, hR⟩ := h
  use mapLine T L
  repeat rw [linearEquiv_preserves_incidence]
  exact ⟨hP, hQ, hR⟩

/-- An invertible linear transformation preserves collinearity. -/
theorem linearEquiv_preserves_collinear (T : V ≃ₗ[ℝ] V) {P Q R : ProjectivePoint} :
    ProjectiveCollinear (mapPoint T P) (mapPoint T Q) (mapPoint T R) ↔
    ProjectiveCollinear P Q R := by
  constructor
  · intro h
    have h1 := collinear_mapPoint T.symm h
    repeat rw [mapPoint_symm_mapPoint] at h1
    exact h1
  · intro h
    exact collinear_mapPoint T h

/-! ## Step 5: Build lemmas to convert incidence statements to vector statements.
When proving pappus_coord, we start with statements involving vectors
(e.g. `LinearIndependent ℝ ![u, v]`), and built lemmas to convert them to statements involving
incidence (e.g. `pointOf hu ≠ pointOf hv`).

The general Pappus theorem is stated via incidence instead of coordinates. To utilise
pappus_coord we need lemmas converting incidence statements back to vector statements. The
following are some converse to the previous lemmas.
-/

/-- Every ProjectivePoint is represented by some nonzero vector. -/
theorem exists_rep (P : ProjectivePoint) : ∃ (v : V) (hv : v ≠ 0), P = pointOf hv := by
  have hdim := P.dim_eq
  have h : P.space ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have ⟨b, hb1, hb2⟩ := exists_mem_ne_zero_of_ne_bot h
  use b, hb2
  apply point_eq_of_space_eq
  simp only [pointOf]
  symm
  apply eq_of_le_of_finrank_eq
  · rw [span_singleton_le_iff_mem]
    exact hb1
  · rw [finrank_span_singleton hb2, hdim]

/-- Distinct points have linearly independent representatives (converse of `pointOf_ne_of_li`). -/
theorem li_of_pointOf_ne {u v : V} {hu : u ≠ 0} {hv : v ≠ 0}
    (h : pointOf hu ≠ pointOf hv) : LinearIndependent ℝ ![u, v] := by
  rw [pair_iff]
  contrapose! h
  obtain ⟨s, t, h1, h2⟩ := h
  have hs : s ≠ 0 := by
    rintro rfl
    simp only [zero_smul, zero_add, smul_eq_zero, ne_eq, forall_const] at h1 h2
    apply h2
    rcases h1 with ht0 | hv0
    · exact ht0
    · contradiction
  simp only [pointOf, ProjectivePoint.mk.injEq]
  apply eq_of_le_of_finrank_eq
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    apply (smul_mem_iff _ hs).mp
    rw [eq_neg_of_add_eq_zero_left h1]
    exact neg_mem (smul_mem _ _ (mem_span_singleton_self v))
  · simp [finrank_span_singleton hu, finrank_span_singleton hv]

/-- Distinct lines have linearly independent normal vectors (converse of `lineOf_ne_of_li`). -/
theorem li_of_lineOfNormal_ne {a b : V} {ha : a ≠ 0} {hb : b ≠ 0}
    (h : lineOfNormal ha ≠ lineOfNormal hb) : LinearIndependent ℝ ![a, b] := by
  rw [pair_symm_iff, pair_iff' hb]
  contrapose! h
  obtain ⟨c, hc⟩ := h
  simp only [lineOfNormal, lineOf, ProjectiveLine.mk.injEq]
  have hne : c ≠ 0 := by
    contrapose ha
    simp only [ha, zero_smul] at hc
    symm at hc
    exact hc
  ext i
  rw [← hc]
  simp only [mem_ker, dotWith_apply, smul_dotProduct, smul_eq_mul,
             mul_eq_zero, or_iff_right_iff_imp]
  intro hc0
  contradiction

/--
If the lines `pq` and `rs` are distinct, their normal vectors `p × q`, `r × s` are
linearly independent (converse of `lineThrough_ne_of_li`).
-/
theorem li_cross_of_lineThrough_ne {p q r s : V}
    (hpq : LinearIndependent ℝ ![p, q]) (hrs : LinearIndependent ℝ ![r, s])
    (h : lineThrough (pointOf_ne_of_li hpq) ≠ lineThrough (pointOf_ne_of_li hrs)) :
    LinearIndependent ℝ ![p ⨯₃ q, r ⨯₃ s] := by
  rw [cross_represents_lineThrough hpq, cross_represents_lineThrough hrs] at h
  exact li_of_lineOfNormal_ne h

/-- A point lying on both lines `pq` and `rs` is represented by `(p × q) × (r × s)`. -/
theorem eq_pointOf_cross_cross_of_mem {p q r s : V}
    (hpq : LinearIndependent ℝ ![p, q]) (hrs : LinearIndependent ℝ ![r, s])
    (hn : LinearIndependent ℝ ![p ⨯₃ q, r ⨯₃ s]) {X : ProjectivePoint}
    (h1 : X ∈ lineThrough (pointOf_ne_of_li hpq))
    (h2 : X ∈ lineThrough (pointOf_ne_of_li hrs)) :
    X = pointOf (cross_ne_zero_of_li hn) := by
  have h := common_point_eq_intersectionPoint (lineThrough_ne_of_li hpq hrs hn) h1 h2
  rw [← intersection_eq_cross_cross hpq hrs hn]
  exact h

/--
In a Pappus configuration (`P, Q ∈ l`, `P', Q' ∈ m`, `l ≠ m`), the lines `PQ'` and `P'Q`
are distinct.
-/
theorem lineThrough_ne_lineThrough {P Q P' Q' : ProjectivePoint} {l m : ProjectiveLine}
    (hlm : l ≠ m) (hP : P ∈ l) (hQ : Q ∈ l) (hP' : P' ∈ m) (hQ' : Q' ∈ m)
    (hPQ : P ≠ Q) (hP'Q' : P' ≠ Q') (hPQ' : P ≠ Q') (hP'Q : P' ≠ Q) :
    lineThrough hPQ' ≠ lineThrough hP'Q := by
  contrapose hlm
  have hP1 : P ∈ lineThrough hPQ' := by
    simp [lineThrough]
  have hQ1 : Q ∈ lineThrough hPQ' := by
    rw [hlm]
    simp [lineThrough]
  have hP2 : P' ∈ lineThrough hPQ' := by
    rw [hlm]
    simp [lineThrough]
  have hQ2 : Q' ∈ lineThrough hPQ' := by
    simp [lineThrough]
  have h1 := common_line_eq_lineThrough hPQ hP hQ
  have h2 := common_line_eq_lineThrough hP'Q' hP' hQ'
  have h3 := common_line_eq_lineThrough hPQ hP1 hQ1
  have h4 := common_line_eq_lineThrough hP'Q' hP2 hQ2
  rw [h1, h2, ← h3, h4]

/-- The line `x = 0`. -/
def lineX : ProjectiveLine := lineOfNormal (v := ![1, 0, 0]) (by simp)

/-- The line `y = 0`. -/
def lineY : ProjectiveLine := lineOfNormal (v := ![0, 1, 0]) (by simp)

theorem pointOf_mem_lineX_iff {v : V} {hv : v ≠ 0} : pointOf hv ∈ lineX ↔ v 0 = 0 := by
  simp [lineX, lineOfNormal, lineOf, pointOf, vecHead]

theorem pointOf_mem_lineY_iff {v : V} {hv : v ≠ 0} : pointOf hv ∈ lineY ↔ v 1 = 0 := by
  simp [lineY, lineOfNormal, lineOf, pointOf, vecTail, vecHead]

theorem lineX_ne_lineY : lineX ≠ lineY := by
  intro h
  have h010 : (![0, 1, 0] : V) ≠ 0 := by simp
  have hx : pointOf h010 ∈ lineX := pointOf_mem_lineX_iff.mpr (by simp)
  rw [h, pointOf_mem_lineY_iff] at hx
  simp at hx

/-! ## Step 6: Show pappus_normalized
Now we can show the weaker version of pappus theorem, stated via incidence instead of coordinates.
We use the previous converse lemmas to obtain vectors and invoke pappus_det.
-/

/-- Pappus' theorem when `l` is `x = 0` and `m` is `y = 0`, stated via incidence. -/
theorem pappus_normalized {A B C A' B' C' X Y Z : ProjectivePoint}
    (hA : A ∈ lineX) (hB : B ∈ lineX) (hC : C ∈ lineX)
    (hA' : A' ∈ lineY) (hB' : B' ∈ lineY) (hC' : C' ∈ lineY)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hB'C' : B' ≠ C')
    (hAB' : A ≠ B') (hA'B : A' ≠ B) (hAC' : A ≠ C') (hA'C : A' ≠ C)
    (hBC' : B ≠ C') (hB'C : B' ≠ C)
    (hX1 : X ∈ lineThrough hAB') (hX2 : X ∈ lineThrough hA'B)
    (hY1 : Y ∈ lineThrough hAC') (hY2 : Y ∈ lineThrough hA'C)
    (hZ1 : Z ∈ lineThrough hBC') (hZ2 : Z ∈ lineThrough hB'C) :
    ProjectiveCollinear X Y Z := by
  obtain ⟨a, ha, rfl⟩ := exists_rep A
  obtain ⟨b, hb, rfl⟩ := exists_rep B
  obtain ⟨c, hc, rfl⟩ := exists_rep C
  obtain ⟨a', ha', rfl⟩ := exists_rep A'
  obtain ⟨b', hb', rfl⟩ := exists_rep B'
  obtain ⟨c', hc', rfl⟩ := exists_rep C'
  have hA0 := pointOf_mem_lineX_iff.mp hA
  have hB0 := pointOf_mem_lineX_iff.mp hB
  have hC0 := pointOf_mem_lineX_iff.mp hC
  have hA'0 := pointOf_mem_lineY_iff.mp hA'
  have hB'0 := pointOf_mem_lineY_iff.mp hB'
  have hC'0 := pointOf_mem_lineY_iff.mp hC'
  have h1 := li_of_pointOf_ne hAB'
  have h2 := li_of_pointOf_ne hA'B
  have h3 := li_of_pointOf_ne hAC'
  have h4 := li_of_pointOf_ne hA'C
  have h5 := li_of_pointOf_ne hBC'
  have h6 := li_of_pointOf_ne hB'C
  have hX := li_cross_of_lineThrough_ne h1 h2
    (lineThrough_ne_lineThrough lineX_ne_lineY hA hB hA' hB' hAB hA'B' hAB' hA'B)
  have hY := li_cross_of_lineThrough_ne h3 h4
    (lineThrough_ne_lineThrough lineX_ne_lineY hA hC hA' hC' hAC hA'C' hAC' hA'C)
  have hZ := li_cross_of_lineThrough_ne h5 h6
    (lineThrough_ne_lineThrough lineX_ne_lineY hB hC hB' hC' hBC hB'C' hBC' hB'C)
  obtain rfl := eq_pointOf_cross_cross_of_mem h1 h2 hX hX1 hX2
  obtain rfl := eq_pointOf_cross_cross_of_mem h3 h4 hY hY1 hY2
  obtain rfl := eq_pointOf_cross_cross_of_mem h5 h6 hZ hZ1 hZ2
  rw [collinear_iff_det_zero]
  exact pappus_det hA0 hB0 hC0 hA'0 hB'0 hC'0

/-! ## Step 7: Construct the desired transformation and prove the general theorem
It remains to show that any pappus configuration can be transformed so that `l` becomes the
x axis and `m` becomes the y axis. We do this by selecting three linearly independent vectors
and send them to `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`, respectively.
-/

/--
For any ProjectivePoint `P` and projectiveLine `L`, there exists a vector on `L.space` but
not on `P.space`.
-/
theorem exists_mem_line_not_mem_point (P : ProjectivePoint) (L : ProjectiveLine) :
    ∃ v ∈ L.space, v ∉ P.space := by
  rw [← SetLike.not_le_iff_exists]
  intro h
  have hdim := Submodule.finrank_mono h
  rw [L.dim_eq, P.dim_eq] at hdim
  omega

/-- Equivalent statement of `pointOf hv ∈ L`. -/
theorem pointOf_mem_iff {v : V} {hv : v ≠ 0} {L : ProjectiveLine} :
    pointOf hv ∈ L ↔ v ∈ L.space := by
  simp [pointOf, span_singleton_le_iff_mem]

/-- Any two distinct lines can be moved to `x = 0` and `y = 0` by an invertible linear map. -/
theorem exists_linearEquiv_normalize {l m : ProjectiveLine} (hlm : l ≠ m) :
    ∃ T : V ≃ₗ[ℝ] V, mapLine T l = lineX ∧ mapLine T m = lineY := by
  let R := intersectionPoint hlm
  obtain ⟨r, ⟨hr1, hr2⟩⟩ := exists_rep R
  obtain ⟨p, ⟨hp1, hp2⟩⟩ := exists_mem_line_not_mem_point R l
  obtain ⟨q, ⟨hq1, hq2⟩⟩ := exists_mem_line_not_mem_point R m
  have hp0 : p ≠ 0 := by
    contrapose hp2
    simp [hp2]
  have hq0 : q ≠ 0 := by
    contrapose hq2
    simp [hq2]
  have hrR : r ∈ R.space := by
    rw [hr2]
    simp [pointOf]
  have hRsp : R.space = l.space ⊓ m.space := rfl
  have hrl : r ∈ l.space := by
    rw [hRsp] at hrR
    rcases hrR with ⟨h, _⟩
    exact h
  have hrm : r ∈ m.space := by
    rw [hRsp] at hrR
    rcases hrR with ⟨_, h⟩
    exact h
  have hpr : LinearIndependent ℝ ![p, r] := by
    apply li_of_pointOf_ne (hu := hp0) (hv := hr1)
    intro h
    apply hp2
    rw [hr2, ← h]
    exact mem_span_singleton_self p
  have hqr : LinearIndependent ℝ ![q, r] := by
    apply li_of_pointOf_ne (hu := hq0) (hv := hr1)
    intro h
    apply hq2
    rw [hr2, ← h]
    exact mem_span_singleton_self q
  have hli : LinearIndependent ℝ ![q, p, r] := by
    apply linearIndependent_finCons.mpr
    constructor
    · exact hpr
    · have hql : q ∉ l.space := by
        contrapose hq2
        rw [hRsp]
        exact ⟨hq2, hq1⟩
      have hle : span ℝ (Set.range ![p, r]) ≤ l.space := by
        rw [span_le]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, range_cons, range_empty,
                   Set.union_empty, Set.union_singleton]
        rintro i (hir | hip)
        · simp [hir, hrl]
        · simp at hip
          simp [hip, hp1]
      contrapose hql
      exact hle hql
  let b : Basis (Fin 3) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ i, b i = ![q, p, r] i := by
    intro i
    simp [b]
  let T : V ≃ₗ[ℝ] V := b.equivFun
  have hT : ∀ i, T (![q, p, r] i) = Pi.single i 1 := by
    intro i
    rw [← hb]
    funext j
    rw [b.equivFun_self i j, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hTq : T q = Pi.single 0 1 := hT 0
  have hTp : T p = Pi.single 1 1 := hT 1
  have hTr : T r = Pi.single 2 1 := hT 2
  refine ⟨T, ?_, ?_⟩
  · have hne : pointOf hp0 ≠ pointOf hr1 := pointOf_ne_of_li hpr
    rw [common_line_eq_lineThrough hne (pointOf_mem_iff.mpr hp1) (pointOf_mem_iff.mpr hrl),
      mapLine_lineThrough]
    symm
    apply common_line_eq_lineThrough
    · rw [mapPoint_pointOf, pointOf_mem_lineX_iff, hTp]; simp
    · rw [mapPoint_pointOf, pointOf_mem_lineX_iff, hTr]; simp
  · have hne : pointOf hq0 ≠ pointOf hr1 := pointOf_ne_of_li hqr
    rw [common_line_eq_lineThrough hne (pointOf_mem_iff.mpr hq1) (pointOf_mem_iff.mpr hrm),
      mapLine_lineThrough]
    symm
    apply common_line_eq_lineThrough
    · rw [mapPoint_pointOf, pointOf_mem_lineY_iff, hTq]; simp
    · rw [mapPoint_pointOf, pointOf_mem_lineY_iff, hTr]; simp

/-- **Pappus' theorem**, stated via incidence: `X` lies on `AB'` and `A'B`, etc. -/
theorem pappus_theorem {A B C A' B' C' X Y Z : ProjectivePoint} {l m : ProjectiveLine}
    (hlm : l ≠ m)
    (hA : A ∈ l) (hB : B ∈ l) (hC : C ∈ l)
    (hA' : A' ∈ m) (hB' : B' ∈ m) (hC' : C' ∈ m)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hB'C' : B' ≠ C')
    (hAB' : A ≠ B') (hA'B : A' ≠ B) (hAC' : A ≠ C') (hA'C : A' ≠ C)
    (hBC' : B ≠ C') (hB'C : B' ≠ C)
    (hX1 : X ∈ lineThrough hAB') (hX2 : X ∈ lineThrough hA'B)
    (hY1 : Y ∈ lineThrough hAC') (hY2 : Y ∈ lineThrough hA'C)
    (hZ1 : Z ∈ lineThrough hBC') (hZ2 : Z ∈ lineThrough hB'C) :
    ProjectiveCollinear X Y Z := by
  obtain ⟨T, hTl, hTm⟩ := exists_linearEquiv_normalize hlm
  apply (linearEquiv_preserves_collinear T).mp
  have hl : ∀ {P : ProjectivePoint}, P ∈ l → mapPoint T P ∈ lineX := by
    intro P h
    rw [← hTl, linearEquiv_preserves_incidence]
    exact h
  have hm : ∀ {P : ProjectivePoint}, P ∈ m → mapPoint T P ∈ lineY := by
    intro P h
    rw [← hTm, linearEquiv_preserves_incidence]
    exact h
  have hthr : ∀ {P Q R : ProjectivePoint} (hPQ : P ≠ Q),
      R ∈ lineThrough hPQ → mapPoint T R ∈ lineThrough (mapPoint_ne T hPQ) := by
    intro P Q R hPQ h
    rw [← mapLine_lineThrough, linearEquiv_preserves_incidence]
    exact h
  exact pappus_normalized
    (hl hA) (hl hB) (hl hC) (hm hA') (hm hB') (hm hC')
    (mapPoint_ne T hAB) (mapPoint_ne T hAC) (mapPoint_ne T hBC)
    (mapPoint_ne T hA'B') (mapPoint_ne T hA'C') (mapPoint_ne T hB'C')
    (mapPoint_ne T hAB') (mapPoint_ne T hA'B) (mapPoint_ne T hAC') (mapPoint_ne T hA'C)
    (mapPoint_ne T hBC') (mapPoint_ne T hB'C)
    (hthr hAB' hX1) (hthr hA'B hX2) (hthr hAC' hY1) (hthr hA'C hY2)
    (hthr hBC' hZ1) (hthr hB'C hZ2)
