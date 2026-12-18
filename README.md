# One light face per member

Javi Lopez · 18 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](LEAN.md) · [Checks](checks/README.md) · [Erdős Problem 719](https://www.erdosproblems.com/719)

Take a finite family of distinct *k*-sets, *k* ≥ 2. A face has size *k* − 1. Its degree counts the members containing it. Suppose **each member has at least one face of degree one or two**. There is a polynomial algorithm producing

- a packing *P*, with no face used twice,
- at most (*k* − 1)|*P*| faces covering every member outside *P*.

The algorithm pairs members before choosing the packing. This removes the need for disjoint lists of alternatives on a maximum packing. The double subdivisions in Section 6 give an infinite family in which every maximum packing fails that earlier test.

## Scope

- Theorem 2 gives a weighted statement for arbitrary hypergraphs. It bounds the extra cost by a defect on the edges with no available vertex. Its proof uses optimization on the residual family.
- Corollary 3 lifts the packing exception to a full cover when a sequence of links satisfies the criteria. In the case of simplex families this proves the required decomposition bound on the specified class of inputs.
- Section 11 gives an additive bound and necessary conditions for a minimal counterexample to the stronger rank-four covering inequality.

This is a **partial result** on the Erdős–Sauer problem. In particular the packing may have members exempt from the cover in Theorem 1.

## Verification

The general proofs are in the [article](paper.pdf). The [Lean 4 supplement](LEAN.md) proves the existence and cost bounds in Theorems 1 and 2, the link reduction with additive defect, the restricted decomposition statements and the necessary condition on shaded subfamilies. The article gives the polynomial time argument and the separation example. To run the finite checks from the root with Python 3.10 or later, use

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/verify.py
```

[Testing notes](checks/README.md) · [Expected output](checks/counts.txt) · [File hashes](SHA256SUMS)

## Credit and licensing

The argument builds on the link reduction of C. Davis and contributors and the earlier [switch argument](https://github.com/Javilop/erdos-719-link-switches/blob/b34effea26c7ea733796237379eba0e2949d543e/paper.pdf). The [sources](THIRD-PARTY-NOTICES.md) and the bibliography describe the antecedents. Javi Lopez directed the research with extensive assistance from OpenAI Codex in discovery, mathematics, programming, checks, drafting and revision.

[MIT license for code](LICENSE) · [CC BY 4.0 for text and data](LICENSE-DATA)
