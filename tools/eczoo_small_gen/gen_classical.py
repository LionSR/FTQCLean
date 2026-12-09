import sys
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
from emit_classical import *
blocks = []
G, n = golayG(); c = classical_cert(G, n)
blocks.append(emit_classical('Golay', 'golay', (23, 12, 7), c,
  'The generator matrix of the cyclic code with generator polynomial '
  '`1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11` (MacWilliams and Sloane, *The Theory of '
  'Error-Correcting Codes*, Chapter 2, Section 6 and Chapter 20): row `i` is `x^i g(x)`.',
  'The binary Golay code `[23, 12, 7]`, the cyclic code with generator polynomial '
  '`1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11` (MacWilliams and Sloane, Chapter 20).'))
G, n = extG(); c = classical_cert(G, n)
blocks.append(emit_classical('ExtendedGolay', 'extended_golay', (24, 12, 8), c,
  'The generator matrix of the Golay code, each row extended by an overall parity bit '
  '(MacWilliams and Sloane, Chapter 2, Section 6).',
  'The extended binary Golay code `[24, 12, 8]`, the Golay code `[23, 12, 7]` extended by an '
  'overall parity bit (MacWilliams and Sloane, Chapter 2, Section 6).'))
H, n, edges = petersenH(); Hc = H[:9]; G = nullspace(Hc, n); c = classical_cert(G, n, Hc)
print(edges)
blocks.append(emit_classical('Petersen', 'petersen', (15, 6, 5), c,
  'A basis of the cycle space of the Petersen graph. The edges are numbered: `i` joins the outer '
  'vertices `i` and `i + 1 (mod 5)`, `5 + i` joins the inner vertices `5 + i` and '
  '`5 + (i + 2 mod 5)`, and `10 + i` joins `i` and `5 + i`.',
  'The `[15, 6, 5]` cycle code of the Petersen graph: the binary vectors on the edges whose '
  'boundary vanishes, checked by the incidence matrix of the first nine vertices (Hakimi and '
  'Bredeson, doi:10.1109/TIT.1968.1054190). Its distance is the girth `5`.'))
G, n = simplex734(); c = classical_cert(G, n)
blocks.append(emit_classical('Simplex734', 'simplex734', (7, 3, 4), c,
  'The generator matrix of the `[7, 3, 4]` simplex code listed by the Error Correction Zoo: its '
  'columns are the seven nonzero vectors of `F₂³`.',
  'The `[7, 3, 4]` simplex code, the dual of the `[7, 4, 3]` Hamming code (MacWilliams and '
  'Sloane, Chapter 1, Section 9).'))
G, n = simplex15(); c = classical_cert(G, n)
blocks.append(emit_classical('Simplex1548', 'simplex_15_4_8', (15, 4, 8), c,
  'The generator matrix whose column `j` is the binary expansion of `j + 1`: the columns are '
  'the fifteen nonzero vectors of `F₂⁴` (MacWilliams and Sloane, Chapter 1, Section 9).',
  'The `[15, 4, 8]` simplex code, the dual of the `[15, 11, 3]` Hamming code (MacWilliams and '
  'Sloane, Chapter 1, Section 9).'))
G, n = rm1_4(); c = classical_cert(G, n)
blocks.append(emit_classical('ReedMuller1658', 'rm_16_5_8', (16, 5, 8), c,
  'The generator matrix of the first-order Reed--Muller code `RM(1, 4)`: the all-ones row and '
  'the four coordinate functions `x_i`, where column `j` is the point of `F₂⁴` with binary '
  'expansion `j` (MacWilliams and Sloane, Chapter 13, Section 3).',
  'The `[16, 5, 8]` first-order Reed--Muller code `RM(1, 4)` (MacWilliams and Sloane, '
  'Chapter 13, Section 3).'))
HEAD = '''/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedClassical

/-!
# Small binary linear codes of the Error Correction Zoo

The Golay code `[23, 12, 7]`, the extended Golay code `[24, 12, 8]`, the Petersen cycle code
`[15, 6, 5]`, the simplex codes `[7, 3, 4]` and `[15, 4, 8]`, and the first-order Reed--Muller
code `[16, 5, 8]`. Each code is the kernel of an explicit parity-check matrix; its parameters
and a generator matrix from the literature are certified by one `decide +kernel` on a
`PackedClassical.Cert`, which enumerates the `2 ^ k` codewords.

Source of the constructions: F. J. MacWilliams and N. J. A. Sloane, *The Theory of
Error-Correcting Codes* (North-Holland, 1977), as cited in each docstring.

## Main definitions

* `Zoo.Golay.code`: `[23, 12, 7]`, Zoo `golay`.
* `Zoo.ExtendedGolay.code`: `[24, 12, 8]`, Zoo `extended_golay`.
* `Zoo.Petersen.code`: `[15, 6, 5]`, Zoo `petersen`.
* `Zoo.Simplex734.code`: `[7, 3, 4]`, Zoo `simplex734`.
* `Zoo.Simplex1548.code`: `[15, 4, 8]`, Zoo `simplex_15_4_8`.
* `Zoo.ReedMuller1658.code`: `[16, 5, 8]`, Zoo `rm_16_5_8`.
-/

open FTQCLean.Cert

namespace Zoo

'''
open('/home/user/FTQCLean/FTQCLean/Codes/Zoo/ClassicalSmall.lean', 'w').write(HEAD + '\n'.join(blocks) + '\nend Zoo\n')
