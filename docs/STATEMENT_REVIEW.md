# Independent review of the Mathlib-only statement

The selected source is [arXiv:2610.13592v1](https://arxiv.org/abs/2610.13592v1),
Theorem 1.1 and formulas (1.1)–(1.10), together with the
[frozen Lean statement](../ComparatorChallenges/ConformalPoisson.lean).
The released proof base was `4cfcab036aedbb4f825a3aeb366da12fe5673ddd`.

The independent reader `/root/conformal_statement_reader` reviewed checksummed
copies of `Boundary.lean`, `Statements.lean`, and `Equivalence.lean` read-only
and had no authorship role. The reader passed statement fidelity after checking
the sign of the Schrödinger operator, outward normal, compactly supported
boundary data and their transport, the observed domain, and the two boundary
normalizations. They also verified that the gauge equations, all solution
identities, and uniqueness refer to one common map and multiplier.

The declared Dirichlet solvers and smooth null-kernel premise are inherited
from the frozen statement. The adapter retypes the same data in the
released boundary atlas and proves equivalence of the result after transport.

| Reviewed file | SHA-256 |
| --- | --- |
| `Boundary.lean` | `77cab39090aa0497228cc17a3ba2a73da755308627137e282da2cecc1de29394` |
| `Statements.lean` | `6b5519320de74c4cb7dbbd28c9a2d6eaade7b6657f0e04e413b522bbd55cfe1c` |
| `Equivalence.lean` | `f2c3ad3994b999908ceb7d40394657f00dc8464856ea6d54d825bca4abcf085e` |

The standalone statement compiled using the pinned Mathlib packages alone.
Lean rebuilt the released `Solution.lean` and compiled the equivalence, proof
adapter, and consumer against that build. `lake env lean Check.lean` passed
with a guard requiring the axiom list of
`ConformalPoisson.MathlibOnly.theorem_1_1` to be exactly `propext`,
`Classical.choice`, and `Quot.sound`. The release source checks also passed.
