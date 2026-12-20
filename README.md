# Conformal Poisson embedding in Lean

A Lean formalization of Theorem 1.1 of *The conformal Poisson embedding method
for the anisotropic Calderón problem with a potential*, by Cătălin I. Cârstea,
Tony Liimatainen, Yi-Hsuan Lin, and William Trad
([selected manuscript, arXiv:2610.13592v1](https://arxiv.org/abs/2610.13592v1)).

The theorem concerns compact connected real analytic Riemannian manifolds with
boundary, of dimension at least three, with independent signed real analytic
potentials and nonresonant Dirichlet problems. Equality of the local
Dirichlet-to-Neumann maps on an arbitrary nonempty open boundary patch determines
a unique analytic diffeomorphism and positive conformal multiplier on the
interior together with that patch. The conclusion includes the metric and
potential gauge identities, both boundary normalizations, and the relation
between all original Dirichlet solutions using the same map and multiplier.

The Lean theorem is
[`ConformalPoisson.MathlibOnly.theorem_1_1`](MathlibOnly/Results.lean).
Import [`Solution`](Solution.lean) to use it. Import
[`MathlibOnly.Statements`](MathlibOnly/Statements.lean) to read its full
statement with Mathlib and the definitions in this repository.

Here `n` is the boundary dimension, so the manifold dimension is `n + 1`.
`AnalyticProblem` specifies the metric, potential, and nonresonance.
`MatchingMeasurements` specifies the Dirichlet solvers, outward unit normals,
analytic boundary identification, and equality of the measured data.
[Example](Consumer.lean) · [Proof guide](docs/PROOF_GUIDE.md)

## Time and system requirements

The project pins Lean **4.36.0-rc2** and Mathlib commit
`2ddf59c8f14245864e6c0ed227a2dab76b9efea2`. The lockfile pins all transitive
dependencies. The required Tau Ceti sources are bundled in this repository.

Allow several gigabytes of disk space for dependencies and build outputs.
The [proof assembly](Proof/Assembly.lean) requires about 9.5 GiB of RAM
during elaboration. A machine with at least 16 GiB of RAM is appropriate.
A first build can take hours. Subsequent builds reuse Lake’s cache.

## Build and inspect the sources

Install [elan](https://github.com/leanprover/elan), then run these commands from
this directory. The toolchain is selected by `lean-toolchain`.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) audits the theorem for the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. The example compiles in the
default build. Run `python3 scripts/check-sources.py` to verify the packaged
files. [Verification notes](docs/VERIFICATION.md)

The [proof guide](docs/PROOF_GUIDE.md) and
[mathematical notes](docs/expansion/README.md) describe the main arguments.
The proof uses [supporting modules](Proof/) and bundled [Tau Ceti sources](TauCeti/).

## Scope

This is a formalization of the main theorem. The analytical consequences needed
by that theorem are proved in the project from the pinned libraries. General
versions of every cited PDE theorem are not separate claims of this package.
Standard monographs guide the analytical arguments; their results are not
introduced as extra axioms or unproved theorem parameters.

Two accepted proof-route departures are recorded in the proof guide. Boundary
determination uses finite second-order boundary layers to recover metric jets,
followed by analytic germ equality and transfer of a common raw symbol family.
Global no-escape uses analytic continuation of an inverse and a weak-conformal
constant-germ contradiction. This package does not claim a formalization of the
manuscript's separate smooth curvature-blow-up lemma or a general identification
of the complete Dirichlet-to-Neumann pseudodifferential symbol.

## License and citation

The project's original contributions are under the
[BSD 3-Clause License](LICENSE). Bundled third-party code retains its original
copyright and license; see [third-party notices](THIRD_PARTY_NOTICES.md).
[`CITATION.cff`](CITATION.cff) supplies the four authors' citation metadata.

## Acknowledgements

This formalization was developed with AI-assisted proof authoring and independent
AI reader sessions, followed by human ratification. Lean, Mathlib, Tau Ceti,
and the earlier anisotropic Calderón formalization supply substantial library
and proof support. Their authorship is credited separately in the third-party
notices.
