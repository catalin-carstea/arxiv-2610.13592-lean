# Verification

Use the Lean and Mathlib pins in [lean-toolchain](../lean-toolchain) and
[lake-manifest.json](../lake-manifest.json).

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
python3 scripts/check-sources.py
```

[Check.lean](../Check.lean) requires Theorem 1.1 to use only `propext`,
`Classical.choice`, and `Quot.sound`. The statement definitions were
independently read against the manuscript. The [example](../Consumer.lean)
compiles with the theorem in the default build.

To inspect the statement definitions with only Mathlib, copy
[MathlibOnly/Boundary.lean](../MathlibOnly/Boundary.lean) and
[MathlibOnly/Statements.lean](../MathlibOnly/Statements.lean) into a Lake
project with the pinned Mathlib revision and compile them in that order.
