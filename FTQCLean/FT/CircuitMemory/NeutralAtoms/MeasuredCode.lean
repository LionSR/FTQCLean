/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.SurfaceCodes
import FTQCLean.FT.CircuitMemory.NeutralAtoms.PublishedCircuit
import FTQCLean.FT.CircuitMemory.NeutralAtoms.PulseDetectors

/-!
# The code that the published neutral-atom circuits measure

The checks of the circuits of `2506.20661` are products of two `X` and two `Z` operators, `XZZX`, in
the bulk of the array and products of one `X` and one `Z` on its sides. This file shows that every
round measures each of these checks once, that they generate the `XZZX` form of the rotated surface
code, with parameters `[[25, 1, 5]]` for the full array and `[[9, 1, 3]]` for a quadrant, and that
the measured observable is a logical operator of smallest weight of this code.

The `XZZX` code `xzzxSurfaceCode` is the rotated surface code after Hadamard gates on every second
data qubit. Its parameters `[[d ^ 2, 1, d]]` for `d = 2 m + 1` are `xzzxSurfaceCode_numLogical` and
`xzzxSurfaceCode_distance`.

Source: `2506.20661`, Extended Data Fig. 6c; `2009.07851` for the `XZZX` code.

## Main definitions

* `NeutralAtom.AtomSet.checkOp`: the check of an ancilla.
* `NeutralAtom.AtomSet.logicalOp`: the operator of the logical observable.
* `NeutralAtom.AtomSet.qubitOp`: an operator on the qubits of the circuit.

## Main results

* `NeutralAtom.span_checkOp`: **the checks generate the stabilizer of the `XZZX` surface code**.
* `NeutralAtom.round_measures_checks`: **every round measures every check once**.
* `NeutralAtom.observable_isPulledBack`: at the start of every round the measured observable is the
  operator `logicalOp`, up to the sign.
* `NeutralAtom.logicalOp_isLogical`: **the measured observable is a logical operator** whose weight
  is the distance of the code.
* `NeutralAtom.form_logicalOp`: the observables for the two bases anticommute.
-/

open Matrix PulseOp FTQCLean.Cert

namespace NeutralAtom

/-! ### Hadamard gates on a set of qubits -/

section Swap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exchange of the `X` part and the `Z` part of a vector on the qubits of the set `T`. -/
def swapOn (T : Finset ι) : Symp ι F2 →ₗ[F2] Symp ι F2 :=
  LinearMap.funLeft F2 F2 (Sum.elim (fun i => if i ∈ T then Sum.inr i else Sum.inl i)
    fun i => if i ∈ T then Sum.inl i else Sum.inr i)

omit [Fintype ι] in
theorem x_swapOn (T : Finset ι) (v : Symp ι F2) (i : ι) :
    Symp.x (swapOn T v) i = if i ∈ T then Symp.z v i else Symp.x v i := by
  change v (if i ∈ T then Sum.inr i else Sum.inl i) = _
  split_ifs <;> rfl

omit [Fintype ι] in
theorem z_swapOn (T : Finset ι) (v : Symp ι F2) (i : ι) :
    Symp.z (swapOn T v) i = if i ∈ T then Symp.x v i else Symp.z v i := by
  change v (if i ∈ T then Sum.inl i else Sum.inr i) = _
  split_ifs <;> rfl

omit [Fintype ι] in
theorem swapOn_swapOn (T : Finset ι) (v : Symp ι F2) : swapOn T (swapOn T v) = v := by
  refine Symp.ext_xz (funext fun i => ?_) (funext fun i => ?_)
  · rw [x_swapOn, x_swapOn, z_swapOn]
    split_ifs <;> rfl
  · rw [z_swapOn, x_swapOn, z_swapOn]
    split_ifs <;> rfl

theorem form_swapOn (T : Finset ι) (v w : Symp ι F2) :
    Symp.form (swapOn T v) (swapOn T w) = Symp.form v w := by
  simp only [Symp.form_apply, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [x_swapOn, x_swapOn, z_swapOn, z_swapOn]
  split_ifs
  · rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  · rfl

theorem toSymp_hadamardOn (T : Finset ι) (P : Pauli ι) :
    (PauliAut.hadamardOn T P).toSymp = swapOn T P.toSymp := by
  refine Symp.ext_xz (funext fun i => ?_) (funext fun i => ?_)
  · rw [x_swapOn]
    exact (PauliAut.hadamardOn_x_z T P i).1
  · rw [z_swapOn]
    exact (PauliAut.hadamardOn_x_z T P i).2

theorem mem_hat_mapAut_hadamardOn (T : Finset ι) (S : StabCode ι) (v : Symp ι F2) :
    v ∈ (S.mapAut (PauliAut.hadamardOn T)).hat ↔ swapOn T v ∈ S.hat := by
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    change swapOn T (PauliAut.hadamardOn T Q).toSymp ∈ S.hat
    rw [toSymp_hadamardOn, swapOn_swapOn]
    exact StabCode.toSymp_mem_hat hQ
  · rintro ⟨Q, hQ, h⟩
    refine ⟨PauliAut.hadamardOn T Q, ⟨Q, hQ, rfl⟩, ?_⟩
    rw [toSymp_hadamardOn, h, swapOn_swapOn]

theorem mem_dual_hat_mapAut_hadamardOn (T : Finset ι) (S : StabCode ι) (v : Symp ι F2) :
    v ∈ Symp.dual (S.mapAut (PauliAut.hadamardOn T)).hat ↔ swapOn T v ∈ Symp.dual S.hat := by
  rw [Symp.mem_dual, Symp.mem_dual]
  constructor
  · intro h w hw
    rw [← form_swapOn T, swapOn_swapOn]
    exact h _ ((mem_hat_mapAut_hadamardOn T S _).2 (by rwa [swapOn_swapOn]))
  · intro h w hw
    rw [← form_swapOn T]
    exact h _ ((mem_hat_mapAut_hadamardOn T S _).1 hw)

end Swap

/-! ### The stabilizer of the `XZZX` surface code -/

section Code

variable (m : ℕ)

/-- The positions of the data qubits. -/
abbrev Site : Type := Fin (2 * m + 1) × Fin (2 * m + 1)

/-- A vector is in the stabilizer if its two parts are, after the exchange on `oddCheckerboard`. -/
theorem mem_hat_xzzxSurfaceCode (v : Symp (Site m) F2) :
    v ∈ (xzzxSurfaceCode m).hat ↔
      Symp.x (swapOn (oddCheckerboard m) v) ∈ LinearCode.ofGenerator (rotHX m) ∧
        Symp.z (swapOn (oddCheckerboard m) v) ∈ LinearCode.ofGenerator (rotHZ m) := by
  rw [xzzxSurfaceCode, checkerboardH, mem_hat_mapAut_hadamardOn, CSSCode.mem_hat_toStabCode]
  rfl

/-- A vector commutes with the stabilizer if its two parts satisfy the parity checks, after the
exchange on `oddCheckerboard`. -/
theorem mem_dual_hat_xzzxSurfaceCode (v : Symp (Site m) F2) :
    v ∈ Symp.dual (xzzxSurfaceCode m).hat ↔
      rotHZ m *ᵥ Symp.x (swapOn (oddCheckerboard m) v) = 0 ∧
        rotHX m *ᵥ Symp.z (swapOn (oddCheckerboard m) v) = 0 := by
  rw [xzzxSurfaceCode, checkerboardH, mem_dual_hat_mapAut_hadamardOn,
    CSSCode.mem_dual_hat_toStabCode]
  change _ ∈ (LinearCode.ofGenerator (rotHZ m)).dual ∧ _ ∈ (LinearCode.ofGenerator (rotHX m)).dual ↔
    _
  rw [LinearCode.dual_ofGenerator, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    LinearCode.mem_ofCheck]

/-- A family of vectors spans the stabilizer if, after the exchange on `oddCheckerboard`, it
consists of the rows of the two parity-check matrices. -/
theorem span_eq_hat_xzzxSurfaceCode {κ : Type*} (g : κ → Symp (Site m) F2)
    (h : ∀ k, (∃ ρ, swapOn (oddCheckerboard m) (g k) = Symp.mk (rotHX m ρ) 0) ∨
      ∃ ρ, swapOn (oddCheckerboard m) (g k) = Symp.mk 0 (rotHZ m ρ))
    (hX : ∀ ρ, ∃ k, swapOn (oddCheckerboard m) (g k) = Symp.mk (rotHX m ρ) 0)
    (hZ : ∀ ρ, ∃ k, swapOn (oddCheckerboard m) (g k) = Symp.mk 0 (rotHZ m ρ)) :
    Submodule.span F2 (Set.range g) = (xzzxSurfaceCode m).hat := by
  have hadd : ∀ a b a' b' : Site m → F2,
      Symp.mk (a + a') (b + b') = Symp.mk a b + Symp.mk a' b' := fun a b a' b' => by
    funext i; cases i <;> rfl
  have hsmul : ∀ (c : F2) (a b : Site m → F2), Symp.mk (c • a) (c • b) = c • Symp.mk a b :=
    fun c a b => by funext i; cases i <;> rfl
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, mem_hat_xzzxSurfaceCode]
    rcases h k with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩ <;> rw [hρ, Symp.x_mk, Symp.z_mk]
    · exact ⟨LinearCode.row_mem_ofGenerator _ ρ, zero_mem _⟩
    · exact ⟨zero_mem _, LinearCode.row_mem_ofGenerator _ ρ⟩
  · set W := Submodule.span F2 (Set.range g) with hW
    have h1 : ∀ c ∈ LinearCode.ofGenerator (rotHX m),
        swapOn (oddCheckerboard m) (Symp.mk c 0) ∈ W := fun c hc => by
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨ρ, rfl⟩ := hc
        obtain ⟨k, hk⟩ := hX ρ
        change swapOn (oddCheckerboard m) (Symp.mk (rotHX m ρ) 0) ∈ W
        rw [← hk, swapOn_swapOn]
        exact Submodule.subset_span ⟨k, rfl⟩
      | zero =>
        rw [show Symp.mk (0 : Site m → F2) 0 = 0 by funext i; cases i <;> rfl, map_zero]
        exact zero_mem _
      | add a b _ _ ha hb =>
        rw [← add_zero (0 : Site m → F2), hadd, map_add]
        exact add_mem ha hb
      | smul r a _ ha =>
        rw [← smul_zero r, hsmul, map_smul]
        exact Submodule.smul_mem _ _ ha
    have h2 : ∀ c ∈ LinearCode.ofGenerator (rotHZ m),
        swapOn (oddCheckerboard m) (Symp.mk 0 c) ∈ W := fun c hc => by
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨ρ, rfl⟩ := hc
        obtain ⟨k, hk⟩ := hZ ρ
        change swapOn (oddCheckerboard m) (Symp.mk 0 (rotHZ m ρ)) ∈ W
        rw [← hk, swapOn_swapOn]
        exact Submodule.subset_span ⟨k, rfl⟩
      | zero =>
        rw [show Symp.mk (0 : Site m → F2) 0 = 0 by funext i; cases i <;> rfl, map_zero]
        exact zero_mem _
      | add a b _ _ ha hb =>
        rw [← add_zero (0 : Site m → F2), hadd, map_add]
        exact add_mem ha hb
      | smul r a _ ha =>
        rw [← smul_zero r, hsmul, map_smul]
        exact Submodule.smul_mem _ _ ha
    rw [mem_hat_xzzxSurfaceCode] at hv
    have h3 := add_mem (h1 _ hv.1) (h2 _ hv.2)
    rwa [← map_add, ← hadd, add_zero, zero_add, Symp.mk_x_z, swapOn_swapOn] at h3

end Code

/-! ### The checks and the logical observable -/

namespace AtomSet

variable (A : AtomSet)

/-- The distance of the code is `2 m + 1` for this number `m`. -/
def half : AtomSet → ℕ
  | full => 2
  | quadrant _ _ => 1

/-- The data atom at a position. The first coordinate of a position is the column of the array and
the second one is the row. -/
def siteAtom (s : Site A.half) : ℕ := A.data.getD ((2 * A.half + 1) * s.2.val + s.1.val) 0

/-- The product of `X` operators on the data atoms `xs` and `Z` operators on the data atoms `zs`, as
a vector on the positions. -/
def siteOp (xs zs : List ℕ) : Symp (Site A.half) F2 :=
  Symp.mk (fun s => if A.siteAtom s ∈ xs then 1 else 0) fun s => if A.siteAtom s ∈ zs then 1 else 0

/-- The product of `X` operators on the qubits `xs` and `Z` operators on the qubits `zs` of the
circuit, as a vector. -/
def qubitOp (xs zs : List ℕ) : Symp (Fin A.numQubits) F2 :=
  Symp.mk (fun q => if q.val ∈ xs then 1 else 0) fun q => if q.val ∈ zs then 1 else 0

/-- The data atoms with an `X` operator in the check of the ancilla `a`. -/
def checkX (a : ℕ) : List ℕ :=
  (A.support a).filter (if a ∈ evenAncillas then evenData else oddData).contains

/-- The data atoms with a `Z` operator in the check of the ancilla `a`. -/
def checkZ (a : ℕ) : List ℕ :=
  (A.support a).filter (if a ∈ evenAncillas then oddData else evenData).contains

/-- **The check of the ancilla `a`**: a product of `X` operators on one sublattice and of `Z`
operators on the other one. -/
def checkOp (a : ℕ) : Symp (Site A.half) F2 := A.siteOp (A.checkX a) (A.checkZ a)

/-- The data atoms with an `X` operator in the logical observable. -/
def logicalX (b : LogicalBasis) : List ℕ := (A.observableAtoms b).filter b.rotated.contains

/-- The data atoms with a `Z` operator in the logical observable. -/
def logicalZ (b : LogicalBasis) : List ℕ := (A.observableAtoms b).filter (!b.rotated.contains ·)

/-- **The logical observable** as an operator on the data atoms: it alternates between `X` and `Z`
along a row or a column. -/
def logicalOp (b : LogicalBasis) : Symp (Site A.half) F2 := A.siteOp (A.logicalX b) (A.logicalZ b)

end AtomSet

variable (A : AtomSet) (b : LogicalBasis)

/-- Every data atom has exactly one position. -/
theorem siteAtom_bijective :
    Function.Injective A.siteAtom ∧ ∀ a, a ∈ A.data ↔ ∃ s, A.siteAtom s = a := by
  have h1 : (∀ s t, A.siteAtom s = A.siteAtom t → s = t) ∧ (∀ a ∈ A.data, ∃ s, A.siteAtom s = a) ∧
      ∀ s, A.siteAtom s ∈ A.data := by
    rcases A with _ | ⟨_ | _, _ | _⟩ <;> decide +kernel
  exact ⟨fun s t => h1.1 s t, fun a => ⟨h1.2.1 a, fun ⟨s, hs⟩ => hs ▸ h1.2.2 s⟩⟩

/-- **The checks of the published circuits generate the stabilizer of the `XZZX` surface code**: of
the code with parameters `[[25, 1, 5]]` for the full array and `[[9, 1, 3]]` for a quadrant. -/
theorem span_checkOp :
    Submodule.span F2 (Set.range fun k : Fin A.ancillas.length => A.checkOp (A.ancillas.get k)) =
      (xzzxSurfaceCode A.half).hat := by
  apply span_eq_hat_xzzxSurfaceCode <;> rcases A with _ | ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- The logical observables for the two bases anticommute. -/
theorem form_logicalOp : Symp.form (A.logicalOp .X) (A.logicalOp .Z) = 1 := by
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> decide +kernel

theorem logicalOp_mem_dual : A.logicalOp b ∈ Symp.dual (xzzxSurfaceCode A.half).hat := by
  rw [mem_dual_hat_xzzxSurfaceCode]
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> cases b <;> decide +kernel

theorem weight_logicalOp : Symp.weight (A.logicalOp b) = 2 * A.half + 1 := by
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> cases b <;> decide +kernel

/-- **The logical observable is a logical operator.** It commutes with all checks, it is not a
product of checks, and its weight is the distance of the code. -/
theorem logicalOp_isLogical :
    A.logicalOp b ∈ Symp.dual (xzzxSurfaceCode A.half).hat ∧
      A.logicalOp b ∉ (xzzxSurfaceCode A.half).hat ∧
      (Symp.weight (A.logicalOp b) : ℕ∞) = (xzzxSurfaceCode A.half).distance := by
  refine ⟨logicalOp_mem_dual A b, fun h => ?_, ?_⟩
  · cases b with
    | X =>
      have h1 := Symp.mem_dual.1 (logicalOp_mem_dual A .Z) _ h
      rw [form_logicalOp] at h1
      exact one_ne_zero h1
    | Z =>
      have h1 := Symp.mem_dual'.1 (logicalOp_mem_dual A .X) _ h
      rw [form_logicalOp] at h1
      exact one_ne_zero h1
  · rw [weight_logicalOp, xzzxSurfaceCode_distance]
    push_cast
    rfl

/-! ### The operators that the rounds measure -/

/-- Pull products of measured operators back through a circuit, and compare the result with given
operators. -/
theorem isPulledBack_of_eq {n : ℕ} [NeZero n] {rows xs zs : List (List ℕ)} {L : List PulseOp}
    {j : ℕ} (hx : xs.length = rows.length) (hz : zs.length = rows.length)
    (h : (pullBack n rows.length (packFrom rows.length 0 rows) j L).ok = true ∧
      (pullBack n rows.length (packFrom rows.length 0 rows) j L).xs = packFrom rows.length 0 xs ∧
      (pullBack n rows.length (packFrom rows.length 0 rows) j L).zs = packFrom rows.length 0 zs)
    {k : ℕ} (hk : k < rows.length) :
    ∃ s : F2, IsPulledBack (toCircuit n L) j (rows.getD k [])
      (Pauli.signed s (GenPauli.ofSymp (Symp.mk
        (fun q => if q.val ∈ xs.getD k [] then 1 else 0)
        fun q => if q.val ∈ zs.getD k [] then 1 else 0))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := pullBack_sound (n := n) hk (bitAt_packFrom_zero hk) L j h1
  have hxk := bitAt_packFrom_zero (rows := xs) (hx ▸ hk)
  have hzk := bitAt_packFrom_zero (rows := zs) (hz ▸ hk)
  rw [hx] at hxk
  rw [hz] at hzk
  refine ⟨F2.ofNatBit (pullBack n rows.length (packFrom rows.length 0 rows) j L).sign k, ?_⟩
  convert h4 using 1
  ext i
  · simp [PackedRows.pauli, Pauli.signed, h2, hxk]
  · simp [PackedRows.pauli, Pauli.signed, h3, hzk]
  · simp [PackedRows.pauli, Pauli.signed]

/-- **Every round measures every check once.** The outcome of the ancilla `a` in the round `r`
belongs to the measurement of the check of `a`, up to a sign: at the start of the round the measured
operator is the product of this check and of the operator `Z` on the ancilla, which is prepared in
`|0⟩`. -/
theorem round_measures_checks {r : ℕ} (hr : r < 4) {k : ℕ} (hk : k < A.ancillas.length) :
    ∃ s : F2, IsPulledBack (toCircuit A.numQubits (A.roundOps r)) (r * A.ancillas.length)
      [A.qubit r (A.ancillas.getD k 0)]
      (Pauli.signed s (GenPauli.ofSymp (A.qubitOp
        ((A.checkX (A.ancillas.getD k 0)).map (A.qubit r))
        (A.qubit r (A.ancillas.getD k 0) ::
          (A.checkZ (A.ancillas.getD k 0)).map (A.qubit r))))) := by
  have h := isPulledBack_of_eq (n := A.numQubits) (L := A.roundOps r)
    (rows := A.ancillas.map fun a => [A.qubit r a])
    (xs := A.ancillas.map fun a => (A.checkX a).map (A.qubit r))
    (zs := A.ancillas.map fun a => A.qubit r a :: (A.checkZ a).map (A.qubit r))
    (j := r * A.ancillas.length) (by simp) (by simp) (k := k)
    (by
      clear hk k
      revert r
      rcases A with _ | ⟨_ | _, _ | _⟩ <;> decide +kernel) (by simpa using hk)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some, AtomSet.qubitOp] using h

/-- **At the start of every round the logical observable is the same logical operator**, up to a
sign. This operator acts on the data atoms only. For `r = 4` this is the operator after the last
round. -/
theorem observable_isPulledBack {r : ℕ} (hr : r ≤ 4) :
    ∃ s : F2, IsPulledBack (toCircuit A.numQubits (A.opsFrom b r)) (r * A.ancillas.length)
      (A.observable b)
      (Pauli.signed s (GenPauli.ofSymp (A.qubitOp ((A.logicalX b).map (A.qubit 0))
        ((A.logicalZ b).map (A.qubit 0))))) := by
  have h := isPulledBack_of_eq (n := A.numQubits) (L := A.opsFrom b r) (rows := [A.observable b])
    (xs := [(A.logicalX b).map (A.qubit 0)]) (zs := [(A.logicalZ b).map (A.qubit 0)])
    (j := r * A.ancillas.length) rfl rfl (k := 0)
    (by
      replace hr := Nat.lt_succ_of_le hr
      revert r
      rcases A with _ | ⟨_ | _, _ | _⟩ <;> cases b <;> decide +kernel) Nat.zero_lt_one
  exact h

end NeutralAtom
