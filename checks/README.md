# Running the checks

Use `python3 -B checks/verify.py` from the repository root with Python 3.10 or later. The driver runs the suite with two hash seeds and compares each run to the [recorded output](counts.txt).

- [basics.py](basics.py) implements the direct incidence and set checks, including exact optimization on small examples.
- [transfer.py](transfer.py) forms the disjoint pairs, exchanges mates and changes the reference when the primary or secondary objective increases. For the weighted tests it calls an exact routine on the residual edges.
- [construct.py](construct.py) lifts link certificates and checks the outside members against the lifted packing. It also checks a triple family and double subdivisions of complete graphs.
- [controls.py](controls.py) runs the exhaustive small tests and fifteen negative controls.

The unit-cost tests range over all graphs and all triple systems on five labelled points with a vertex of degree at most two on each edge. They treat points as hypergraph vertices. The lifting tests use the hypergraph of faces of the link. The weighted tests use all 2,048 families on four points with edge sizes two through four, for the costs and budgets specified in the code.

The counts concern finite checks of the constructions. The proofs of the inequalities and polynomial time bound are in the [article](../paper.pdf).
