# A single Z corridor

The [statement](SingleZChallenge.lean) uses only Mathlib. It concerns one continuous rigid motion through a Z. A body that works for just one fixed gap above the threshold is already subject to the sharp bound. No monotonicity of the angle or the motion is assumed.

For $d\ge\sqrt{11+8\sqrt 2}$ the corridor is the union

$$
([-1,0]\times[0,\infty))\cup([-1,d+1]\times[0,1])\cup([d,d+1]\times(-\infty,1]).
$$

The whole body starts in the left strip and finishes in the right strip. A motion is a continuous angle and translation over $[0,3]$. The walls are included. The plane has product Lebesgue measure.

For the unique positive solution of $4y^3+3y=1$, the largest area is

$$
1+4y^2+\arctan y = 1.64495521842544085\ldots
$$

The theorem gives one compact connected maximizing body for all those gaps, and uniqueness up to rotation and translation among compact connected sets at each gap. It makes no assertion that the threshold is minimal.

## Why one passage suffices

The [proof](SingleZSolution.lean) uses the [two-passage formalization by The-Anh Vu-Le](https://github.com/vltanh/lean4-ambidextrous-sofa/tree/0f24fe48b4cadf02a442420e677b45a036136dbf) for its cap estimates, equality cases and reference shape. The dependency is confined to the proof. A single Z passage has its own quantifiers and requires an additional argument.

When the times covered by the two corners cover the motion, minimizing the lifted angle on the closed overlap and cutting at the appropriate level visits produces the cap bounds even in the presence of reversals. The separation argument handles the alternative by using the first relevant tilt and the width of the initial strip. The reference path supplies the lower bound. The fixed-gap proof sharpens the sufficient gap in the [single-Z manuscript](https://doi.org/10.5281/zenodo.25745974). The final theorem translates the implementation into the coordinate statement without importing the Challenge.

## Check the formalization

Run the following from a clean checkout with the pinned toolchain.

```sh
lake exe cache get
lake build SingleZChallenge SingleZSolution
```

The Solution imports [the coordinate definitions](SingleZDefinitions.lean), which have the same Mathlib imports and verbatim definitions as the standalone Challenge. The single deliberate proof placeholder is in the Challenge. The [Comparator configuration](comparator.json) selects `SingleZResult.maximum`. The solution must use only `propext`, `Classical.choice` and `Quot.sound`. The manual GitHub Actions workflow runs the full Palomar mechanical check at a pinned pipeline revision.

The [metadata](formalization.yaml) lists source material, automated methods and review limits. Andrew Adams Schoen directed this AI-assisted project. No human peer review is claimed.
