/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.KrausMap.KrausFamily

/-!
# Finite Kraus families

Re-exports `KrausFamily` and its channel-theoretic API (`single`, `adjoint`, `map`, `effect`,
`IsTP`, `IsTraceNonincreasing`, `trace_map`, `isKrausCPTP_map`) directly from `QICLean`.

Source: Gottesman, Section 1.2.3, Definition 1.1 (p. 10) and the operator-sum representation;
Wolf, *Quantum Channels & Operations*, Theorem 2.1.
-/
