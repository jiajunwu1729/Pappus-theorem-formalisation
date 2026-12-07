# Formalising Pappus' Theorem in Lean 4

A formalisation of **Pappus' hexagon theorem** in the real projective plane, written in Lean 4 with Mathlib as coursework for *Formalising Mathematics* (MATH60040) at Imperial College London, 2026–27.

> **Pappus' theorem.** Let $A, B, C$ be distinct points on a line $l$ and $A', B', C'$ distinct points on a different line $m$. Then the three intersection points
> $X = AB' \cap A'B$, $Y = AC' \cap A'C$ and $Z = BC' \cap B'C$ are collinear.

The development contains no `sorry`.

## Files

| File | Contents |
| --- | --- |
| [`ProjectivePlane.lean`](ProjectivePlane.lean) | A model of the real projective plane: points are 1-dimensional and lines are 2-dimensional subspaces of $\mathbb{R}^3$, with incidence given by inclusion. Proves that any two distinct lines meet in a unique point and any two distinct points lie on a unique line, and registers the model as an instance of Mathlib's `Configuration.ProjectivePlane`. |
| [`Pappus.lean`](Pappus.lean) | Pappus' theorem for this model, building on `ProjectivePlane.lean`. |

## Main results

- `instance : ProjectivePlane ProjectivePoint ProjectiveLine` (in `ProjectivePlane.lean`): the model satisfies Mathlib's axioms for a projective plane.
- `collinear_iff_det_zero`: three projective points are collinear if and only if the determinant of their representing vectors vanishes.
- `pappus_det`: the polynomial identity behind the theorem, when the two lines are the coordinate lines $x = 0$ and $y = 0$.
- `pappus_normalized`: Pappus' theorem in that normalised position.
- `pappus_theorem`: Pappus' theorem for any two distinct lines $l \neq m$, stated in terms of incidence.

## Proof strategy

1. **Collinearity as a determinant.** Three points are collinear exactly when their representing vectors are linearly dependent, that is, when the $3 \times 3$ determinant they form is zero.
2. **Joins and meets as cross products.** The line through two points has normal vector equal to the cross product of their representatives, and the intersection of two lines is represented by the cross product of their normals.
3. **A normalised case.** When $l$ and $m$ are the lines $x = 0$ and $y = 0$, the statement becomes a polynomial identity in the coordinates, which `ring` closes.
4. **Reduction to the normalised case.** An invertible linear map of $\mathbb{R}^3$ sends $l$ and $m$ to the two coordinate lines. Such maps preserve incidence and collinearity, so the general theorem follows from the normalised one.

## Building

The repository is a Lake project pinned to Lean `v4.32.0` and Mathlib `v4.32.0`. With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Next steps

Mathlib does not yet contain Pappus' theorem. I plan to rewrite the proof within Mathlib's existing framework for projective spaces over an arbitrary field, and see whether it can be contributed to the library.

## Author

Jiajun Wu, Imperial College London

## License

Released under the [Apache License 2.0](LICENSE), the same license as Mathlib.
