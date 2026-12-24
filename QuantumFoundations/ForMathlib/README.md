# ForMathlib

A file in this directory extends one file of Mathlib and has that file's path below `ForMathlib/`:
the lemmas for `Mathlib/Analysis/Complex/Basic.lean` are in `ForMathlib/Analysis/Complex/Basic.lean`.
Declarations carry Mathlib names in Mathlib namespaces, no statement mentions a notion of this
library, and each file is a candidate for a Mathlib pull request.

The complex-analysis file bounds the real part of a complex number by the square root of any upper
bound of its squared modulus. The matrix-analysis file computes `tr(E X)` in the eigenbasis of a
Hermitian `X`.
