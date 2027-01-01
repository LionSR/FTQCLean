# Pastawski, Clemente, Cirac, arXiv:1010.2901 (v2): the projector in the jumps of the 4D Toom rule

Appendix IX, "4D Quantum Toom's rule" and "Master equation". The Lean theorem for this master
equation is `SweepRule.Dim.toom_memory` in `FTQCLean/FT/LocalDecoder/SweepRule/Async/Lindblad.lean`.

**What is printed.**

* (29): the edge stabilizers `E` are products of `Z`. (30): the cube stabilizers `C` are products
  of `X`.
* Text: "X 'flip' a qubit if both its neighboring lower side Z edge stabilizers are not satisfied,
  but also to Z 'flip' a qubit if both its lower side X cube stabilizers are not satisfied".
* (33): `P^X = ¼ (1 - E_(v,e₁)) (1 - E_(v,e₂))` for the qubit `p = e₁ + e₂`.
* (32), (38): the jumps are `L^Z = Z P^X` and `L^X = X P^Z`, with `P^Z` "in terms of Z type
  stabilizers".

**The problem.** By (33) and (38), a `Z` flip acts where two edge stabilizers are violated. These are
products of `Z` by (29), so they commute with the flip. The jump cannot remove the violation that
triggers it. This contradicts the text, where the edge stabilizers trigger an `X` flip.

**The repair.** Follow the text: the projector made of the edge stabilizers goes with `X`, and the
one made of the cube stabilizers with `Z`. The formulas (32) and (38) are right as they stand if
`P^X` is made of `X`-type and `P^Z` of `Z`-type stabilizers; then the `E` in (33) is the wrong one.
We take this to be a slip in the notation. Their simulation may well use the rule of the text; we
did not see the code.

**What the Lean theorem uses.** The rule of the text, with `X` and `Z` exchanged everywhere: the edge
checks are products of `X` and trigger `Z` flips, the 3-cell checks are products of `Z` and trigger
`X` flips. The paper does not write out the two cubes of the second case. We take the forward edges
of the face on the dual lattice.
