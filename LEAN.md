# One light face per member in Lean 4

[Paper](paper.pdf) · [Decomposition statements](formal/LightPlan.lean) · [Public workflow](https://github.com/Javilop/erdos-719-light-faces/actions/workflows/verify.yml)

## Scope

The formal proof establishes the existence and cost assertions of Theorems 1 and 2, both criteria of Corollary 3 and the additive bound of Section 11. It also gives the obstruction in the shaded subfamily of every nonempty proper link with row size at least two in a minimal violation of the stronger covering inequality.

In the namespace `Sauer.Light`, `k` counts elements in a face. A row is a set of size `k+1`. The paper uses *k* for row size. Theorem 2 is formulated on indexed hyperedges. The incidence list `E x` records the vertices of edge `x`. The coefficient type can be any linearly ordered additive commutative monoid with monotone addition. Vertex costs are nonnegative. It suffices to specify any set of available vertices certified by `Low` and `Cheap`. The allowance `d` must bound the deficit on each subfamily of rows with no such vertex. This is expressed in `Residual` by a covering set and a matching witnessing the inequality for each subfamily.

| Assertion | Formal reference |
| --- | --- |
| Pairing and privacy within the unpaired rows | [pair_rows](formal/LightPair.lean) |
| Strict improvement by exchanging a mate | [Paired.swap](formal/LightMove.lean) |
| Coverage of the paired block and all outside contacts | [Paired.block](formal/LightBlock.lean) |
| Payment bound and two consecutive optimizations | [Paired.price and optimize](formal/LightCost.lean) |
| Greedy step on the unpaired rows | [peel](formal/LightPeel.lean) |
| Theorem 2 | [weighted](formal/LightWeighted.lean) |
| Passage to faces and inheritance of the defect bound | [facing and Deficit.mono](formal/LightFaces.lean) |
| Theorem 1 and its additive version | [one_light and Deficit.except](formal/LightException.lean) |
| Lifting through an arbitrary admissible core | [lift](formal/LightLift.lean) |
| Corollary 3, its two decomposition statements and the additive extension | [lit_cover, Plan.cover, erdos_719_light, erdos_719_dark and erdos_719_with_defect](formal/LightPlan.lean) |
| Necessary condition in every live link | [obstruction](formal/LightObstruction.lean) |

The two exact decomposition statements insert either a `Lit` or a zero-defect `Plan` hypothesis in the statement from Formal Conjectures. The exception theorem covers all members **outside** the returned packing. The link reduction uses this same packing to cover the omitted members on lifting. These statements have hypotheses on the input.

The running time, the double-subdivision example, the optional tests of Section 7 and the numerical and graph-theoretic applications of the obstruction are arguments in the paper. The Python checks exercise finite examples. The Lean proof uses none of their output.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The unmodified paper and the Python examples have their own job.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 28 local Lean files counting the audit module. The axiom check reads 97 reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile twelve unchanged copies of declarations, then change one premise or conclusion per copy. A proof error is required in each changed copy. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
