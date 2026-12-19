/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistCT
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.Universal.LinWord
/-!
# Clifford+`T` words as circuits without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Section 15.1.1: the threshold for fault
tolerance without measurement is stated for circuits over the gates the protocol implements;
a circuit over another finite set of gates is first approximated by a word over `H`, `T`,
`T†` and `CNOT` (Solovay–Kitaev, `HilbertMB.MemTower.FProg.exists_word_approx`).

This file writes such a word as a Clifford+`T` circuit without measurement
(`HilbertMB.MFGad.CTSpec`): every gate of the word is one location, except `T†`, which is
the cube of the phase gate followed by `T`. The outcome distribution of the circuit is the
measurement distribution of the word.

## Main definitions

* `MFGad.kindOf`: the locations of a list, followed by two locations on no wire.
* `MFGad.rgLocs`: the locations of a gate of a word.
* `MFGad.wordCT`: the circuit of a word.

## Main statements

* `MFGad.ideal_wordCT`: the circuit of a word has the measurement distribution of the word.
* `MFGad.card_supp_wordCT_le`: its locations act on at most two wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 15.1.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize

namespace MFGad

variable {W : Type}

/-- **The locations of a list**, in order, followed by locations on no wire: the entry `j`
of the list, or the wait of no qubit. -/
def kindOf (L : List (CTLoc W)) (j : Fin (L.length + 2)) : CTLoc W :=
  L.getD j.val (CTLoc.cl (WLoc.idle ∅))

/-- A location of `kindOf L` is a member of `L` or the wait of no qubit. -/
theorem kindOf_mem_or (L : List (CTLoc W)) (j : Fin (L.length + 2)) :
    kindOf L j ∈ L ∨ kindOf L j = CTLoc.cl (WLoc.idle ∅) :=
  getD_mem_or L j.val _

/-- **The locations of a gate of a Clifford+`T` word**: the Hadamard gate, the gate `T`, the
`CNOT`; for `T†`, the cube of the phase gate followed by `T`. -/
def rgLocs : RGate W → List (CTLoc W)
  | .had j => [CTLoc.cl (WLoc.had j)]
  | .t j => [CTLoc.t j]
  | .tdg j => [CTLoc.cl (WLoc.cphase none j 3), CTLoc.t j]
  | .cx c u _ => [CTLoc.cl (WLoc.cnot c u)]

/-- No location of a gate of a word is a copy. -/
theorem rgLocs_ne_copy {a : RGate W} {k : CTLoc W} (hk : k ∈ rgLocs a) (q c : W) :
    k ≠ CTLoc.cl (WLoc.copy q c) := by
  cases a <;> simp only [rgLocs, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl <;> simp

variable [Fintype W] [DecidableEq W]

/-- The wait of no qubit has a measurement-free gadget. -/
theorem idle_empty_ok (bit : W → Bool) : (CTLoc.cl (WLoc.idle ∅) : CTLoc W).Ok bit :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => nomatch h⟩

/-- The locations of a gate on qubits are well typed. -/
theorem rgLocs_ok {bit : W → Bool} {a : RGate W}
    (ha : ∀ w ∈ MemTower.FProg.gateQs a, bit w = false) {k : CTLoc W} (hk : k ∈ rgLocs a) :
    k.Ok bit := by
  cases a with
  | had j =>
    obtain rfl := List.mem_singleton.1 hk
    exact ⟨ha j (by simp [MemTower.FProg.gateQs]), fun _ _ h => nomatch h⟩
  | t j =>
    obtain rfl := List.mem_singleton.1 hk
    exact ha j (by simp [MemTower.FProg.gateQs])
  | tdg j =>
    rcases List.mem_pair.1 hk with rfl | rfl
    · exact ⟨⟨fun _ h => absurd h (by simp), ha j (by simp [MemTower.FProg.gateQs])⟩,
        fun _ _ h => nomatch h⟩
    · exact ha j (by simp [MemTower.FProg.gateQs])
  | cx c u h =>
    obtain rfl := List.mem_singleton.1 hk
    exact ⟨⟨h, ha c (by simp [MemTower.FProg.gateQs]),
      ha u (by simp [MemTower.FProg.gateQs])⟩,
      fun _ _ h => nomatch h⟩

omit [Fintype W] in
/-- A location of a gate of a word acts on at most two wires. -/
theorem card_supp_rgLocs_le {a : RGate W} {k : CTLoc W} (hk : k ∈ rgLocs a) :
    k.supp.card ≤ 2 := by
  cases a <;> simp only [rgLocs, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl <;> simp [CTLoc.supp, WLoc.supp, Finset.card_le_two]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The locations of a word: those of its gates, in order. -/
def wordLocs (gl : List (RGate ι)) : List (CTLoc ι) :=
  gl.flatMap rgLocs

/-- **The circuit without measurement of a Clifford+`T` word** (Gottesman, Sections 15.1.1,
15.3.1): the wires are the qubits of the word, started in `|0…0⟩`; the locations are those
of the gates of the word, followed by two waits of no qubit; every qubit is read at the end. -/
noncomputable def wordCT (gl : List (RGate ι)) :
    CTSpec ι (wordLocs gl).length (ι → F2) where
  bit _ := false
  kind := kindOf (wordLocs gl)
  ok j := by
    rcases kindOf_mem_or (wordLocs gl) j with h | h
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
      exact rgLocs_ok (fun _ _ => rfl) ha
    · rw [h]
      exact idle_empty_ok _
  fresh j q c h := by
    rcases kindOf_mem_or (wordLocs gl) j with h' | h'
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h'
      exact absurd h (rgLocs_ne_copy ha q c)
    · rw [h'] at h
      simp at h
  input σ := if σ = 0 then 1 else 0
  input_norm := by
    simp [dotProduct, Pi.star_apply]
  read := id

/-- **The locations of the circuit of a word act on at most two wires.** -/
theorem card_supp_wordCT_le (gl : List (RGate ι)) (j : Fin ((wordLocs gl).length + 2)) :
    ((wordCT gl).supp j).card ≤ 2 := by
  change (kindOf (wordLocs gl) j).supp.card ≤ 2
  rcases kindOf_mem_or (wordLocs gl) j with h | h
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
    exact card_supp_rgLocs_le ha
  · rw [h]
    simp [CTLoc.supp, WLoc.supp]

/-- **A gate reading no wire acts by conjugation**: `ρ ↦ U ρ U†`. -/
theorem app_labFam_empty (U ρ : Matrix (W → F2) (W → F2) ℂ) :
    (labFam U ∅).app ρ = U * ρ * Uᴴ := by
  have hs : ∀ s : Lab (∅ : Finset W), s = labOf ∅ 0 := fun s =>
    Subtype.ext (funext fun w => by simp [labOf, s.property w (Finset.notMem_empty w)])
  have : Subsingleton (Lab (∅ : Finset W)) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  change ∑ s : Lab (∅ : Finset W), (U * projOn ∅ s) * ρ * (U * projOn ∅ s)ᴴ = _
  rw [Fintype.sum_subsingleton _ (labOf ∅ 0), projOn_empty, Matrix.mul_one]

omit [Fintype W] [DecidableEq W] in
/-- The product of the first `m + 1` members of a list, the first acting first, is the
member `m` of the list (the identity beyond its end) after the product of the first `m`. -/
theorem prod_reverse_take_add_one {M : Type*} [Monoid M] (l : List M) (m : ℕ) :
    (l.take (m + 1)).reverse.prod = l.getD m 1 * (l.take m).reverse.prod := by
  rw [List.take_add_one]
  by_cases h : m < l.length
  · rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h, Option.toList_some,
      List.reverse_append, List.prod_append, List.reverse_singleton, List.prod_singleton]
  · rw [List.getElem?_eq_none (not_lt.1 h), List.getD_eq_default _ _ (not_lt.1 h)]
    simp

omit [Fintype W] [DecidableEq W] in
/-- Conjugating the outer product `|v⟩⟨v|` by `A` gives the outer product of `A |v⟩` with
itself. -/
theorem mul_vecMulVec_mul_conjTranspose {X : Type} [Fintype X] (A : Matrix X X ℂ) (v : X → ℂ) :
    A * vecMulVec v (star v) * Aᴴ = vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- **The ideal channel of a location of `kindOf L`**, when the locations of `L` are the gates
`labFam V ∅` for the members `V` of `Us`: conjugation by the member `m` of `Us`, or by the
identity beyond the end of `Us`. -/
theorem app_gateN_of_map {n : ℕ} {Out : Type} (X : CTSpec W n Out) (L : List (CTLoc W))
    (hn : n = L.length)
    (hk : ∀ j : Fin (n + 2), X.kind j = L.getD j.val (CTLoc.cl (WLoc.idle ∅)))
    (Us : List (Matrix (W → F2) (W → F2) ℂ)) (hU : L.map CTLoc.fam = Us.map (labFam · ∅))
    (m : ℕ) (ρ : Matrix (W → F2) (W → F2) ℂ) :
    (X.circuit.gateN m).app ρ = Us.getD m 1 * ρ * (Us.getD m 1)ᴴ := by
  unfold ChCircuit.gateN
  split_ifs with h
  · change (X.kind ⟨m, h⟩).fam.app ρ = _
    have e : (X.kind ⟨m, h⟩).fam = labFam (Us.getD m 1) ∅ := by
      rw [hk, ← List.getD_map L _ CTLoc.fam, hU]
      exact List.getD_map Us 1 (labFam · ∅)
    rw [e, app_labFam_empty]
  · have hl : Us.length ≤ m := by
      have := congrArg List.length hU
      simp only [List.length_map] at this
      omega
    rw [KFam.app_one, List.getD_eq_default _ _ hl, Matrix.one_mul, conjTranspose_one,
      Matrix.mul_one]

/-- **The ideal state of a circuit of unitary locations**, for a list of matrices: if the
locations of the list `L` are the gates `labFam V ∅` for the members `V` of `Us`, the ideal
state after all locations of `kindOf L` is the input state moved by the product of `Us`, the
first member acting first. -/
theorem idealState_kindOf_list {n : ℕ} {Out : Type} (X : CTSpec W n Out) (L : List (CTLoc W))
    (hn : n = L.length)
    (hk : ∀ j : Fin (n + 2), X.kind j = L.getD j.val (CTLoc.cl (WLoc.idle ∅)))
    (Us : List (Matrix (W → F2) (W → F2) ℂ)) (hU : L.map CTLoc.fam = Us.map (labFam · ∅)) :
    X.circuit.idealState (n + 2) =
      vecMulVec (Us.reverse.prod *ᵥ X.input) (star (Us.reverse.prod *ᵥ X.input)) := by
  have key : ∀ m, X.circuit.idealState m =
      (Us.take m).reverse.prod * X.circuit.inState * ((Us.take m).reverse.prod)ᴴ := by
    intro m
    induction m with
    | zero => simp [ChCircuit.idealState, KFam.chain, KFam.app_one]
    | succ m ih =>
      rw [ChCircuit.idealState_succ, app_gateN_of_map X L hn hk Us hU, ih,
        prod_reverse_take_add_one, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  have hl : Us.length ≤ n + 2 := by
    have := congrArg List.length hU
    simp only [List.length_map] at this
    omega
  rw [key, List.take_of_length_le hl]
  exact mul_vecMulVec_mul_conjTranspose _ _

/-- **The ideal state of a circuit of unitary locations**: if every location of the list `L`
is a gate reading no wire (`labFam (U i) ∅` for the member `i`), the ideal state after all
locations of `kindOf L` is the input state moved by the product of the `U i`, the first
location acting first. -/
theorem idealState_kindOf {n : ℕ} {Out : Type} (X : CTSpec W n Out) (L : List (CTLoc W))
    (hn : n = L.length)
    (hk : ∀ j : Fin (n + 2), X.kind j = L.getD j.val (CTLoc.cl (WLoc.idle ∅)))
    (U : Fin L.length → Matrix (W → F2) (W → F2) ℂ)
    (hU : ∀ i, (L.get i).fam = labFam (U i) ∅) :
    X.circuit.idealState (n + 2) =
      vecMulVec ((List.ofFn U).reverse.prod *ᵥ X.input)
        (star ((List.ofFn U).reverse.prod *ᵥ X.input)) := by
  refine idealState_kindOf_list X L hn hk (List.ofFn U) ?_
  refine List.ext_get (by simp) fun i h1 _ => ?_
  simpa using hU ⟨i, by simpa using h1⟩

/-- The single-wire operator `e` on the wire `q` is the operator `e` on the qubit `q` of the
register. -/
theorem on1_eq_onSite (q : W) (e : Matrix F2 F2 ℂ) : on1 q e = Qubit.onSite q e := by
  ext σ τ
  rw [CompilingEmbedded.onSite_apply_entry']
  rfl

/-- The Hadamard matrix of the wires is the Hadamard matrix of the circuits. -/
theorem hadM_eq_hadamard : hadM = Qubit.hadamard := by
  ext a b
  simp only [hadM, hb, Qubit.hadamard, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [PauliFrame.ECCircuit.sgn_one, show (1 : F2).val = 1 from rfl]

/-- **The gate `T` is the rotation `R_{π/8}` up to the phase `e^{iπ/8}`.** -/
theorem tM_eq_smul_rot :
    tM = Complex.exp (↑(Real.pi / 8) * Complex.I) • Qubit.rot (Real.pi / 8) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [tM, Qubit.rot, show (1 : F2).val = 1 from rfl, ← Complex.exp_add]
  congr 1
  ring

/-- **The gate `S³ T` is the rotation `R_{-π/8}` up to the phase `e^{-iπ/8}`.** -/
theorem tM_mul_phaseM_three :
    tM * phaseM 3 = Complex.exp (↑(-(Real.pi / 8)) * Complex.I) • Qubit.rot (-(Real.pi / 8)) := by
  have hI : Complex.I ^ (3 : ZMod 4).val = Complex.exp (↑(-(Real.pi / 2)) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ]
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [tM, phaseM, Qubit.rot, hI, show (1 : F2).val = 1 from rfl, ← Complex.exp_add]
  congr 1
  ring

/-- The basis-state matrix of the `CNOT` of the wires is the `CNOT` of the circuits. -/
theorem permM_cnotMap (c u : W) : DepthOne.permM (cnotMap c u) = Clifford.cnot c u := by
  ext σ τ
  simp only [DepthOne.permM_apply, Clifford.cnot, cnotMap, Matrix.of_apply]
  exact if_congr Iff.rfl rfl rfl

/-- **The matrices of the locations of a gate of a word**: the product of the ideal unitaries
of the locations of a gate, the first acting first, is the matrix of the gate up to a phase:
`T = e^{iπ/8} R_{π/8}` and `S³ T = e^{-iπ/8} R_{-π/8}`. -/
theorem exists_rgLocs_prod (a : RGate ι) :
    ∃ (V : List (Matrix (ι → F2) (ι → F2) ℂ)) (μ : ℂ), ‖μ‖ = 1 ∧
      (rgLocs a).map CTLoc.fam = V.map (fun M => labFam M ∅) ∧
      V.reverse.prod = μ • a.mat := by
  cases a with
  | had j =>
    refine ⟨[on1 j hadM], 1, norm_one, rfl, ?_⟩
    simp [RGate.mat, Clifford.hadamard, on1_eq_onSite, hadM_eq_hadamard]
  | t j =>
    refine ⟨[on1 j tM], Complex.exp (↑(Real.pi / 8) * Complex.I),
      Complex.norm_exp_ofReal_mul_I (Real.pi / 8), rfl, ?_⟩
    simp [RGate.mat, Clifford.rot, on1_eq_onSite, tM_eq_smul_rot, Universality.onSite_smul]
  | tdg j =>
    refine ⟨[ctl1 ∅ j fun _ => phaseM 3, on1 j tM],
      Complex.exp (↑(-(Real.pi / 8)) * Complex.I),
      Complex.norm_exp_ofReal_mul_I (-(Real.pi / 8)), by simp [rgLocs, CTLoc.fam, WLoc.fam], ?_⟩
    simp [RGate.mat, Clifford.rot, ← on1_eq_ctl1, on1_eq_onSite, Qubit.onSite_mul,
      tM_mul_phaseM_three, Universality.onSite_smul]
  | cx c u h =>
    refine ⟨[DepthOne.permM (cnotMap c u)], 1, norm_one, rfl, ?_⟩
    simp [RGate.mat, permM_cnotMap]

/-- **The matrices of the locations of a word**: the product of the ideal unitaries of the
locations of a word, the first acting first, is the matrix of the word up to a phase. -/
theorem exists_wordLocs_prod : ∀ gl : List (RGate ι),
    ∃ (Us : List (Matrix (ι → F2) (ι → F2) ℂ)) (μ : ℂ), ‖μ‖ = 1 ∧
      (wordLocs gl).map CTLoc.fam = Us.map (fun M => labFam M ∅) ∧
      Us.reverse.prod = μ • (gl.reverse.map RGate.mat).prod
  | [] => ⟨[], 1, norm_one, rfl, by simp⟩
  | a :: gl => by
    obtain ⟨V, μ₁, hμ₁, hV, hVp⟩ := exists_rgLocs_prod a
    obtain ⟨Us, μ, hμ, hU, hUp⟩ := exists_wordLocs_prod gl
    refine ⟨V ++ Us, μ * μ₁, by rw [norm_mul, hμ, hμ₁, one_mul], ?_, ?_⟩
    · rw [wordLocs, List.flatMap_cons, List.map_append, List.map_append, hV, ← hU]
      rfl
    · rw [List.reverse_append, List.prod_append, hUp, hVp, List.reverse_cons, List.map_append,
        List.prod_append, smul_mul_smul_comm]
      simp

/-- **The circuit of a Clifford+`T` word has the measurement distribution of the word**
(Gottesman, Sections 15.1.1, 15.3.1): its ideal outcome distribution, with exact gates `T`,
is the distribution of the measurement of every qubit after the word is applied to
`|0…0⟩`. -/
theorem ideal_wordCT (gl : List (RGate ι)) :
    (wordCT gl).circuit.ideal = MemTower.FProg.wordLaw gl := by
  obtain ⟨Us, μ, hμ, hU, hUp⟩ := exists_wordLocs_prod gl
  have hs := idealState_kindOf_list (wordCT gl) (wordLocs gl) rfl (fun _ => rfl) Us hU
  have hin : (wordCT gl).input = ⇑(EuclideanSpace.single (0 : ι → F2) (1 : ℂ)) := by
    funext σ
    simp [wordCT, PiLp.single_apply]
  have hr : ∀ x, (wordCT gl).circuit.read x = x := fun _ => rfl
  funext o
  rw [MemTower.FProg.wordLaw, ← born_circuitOut_smul hμ, ← hUp]
  simp only [ChCircuit.ideal, hr, Finset.filter_eq', Finset.mem_univ, ite_true,
    Finset.sum_singleton, hs]
  rw [hin]
  simp only [PiLp.ofLp_single, mulVec_single, MulOpposite.op_one, one_smul, vecMulVec_apply,
    col_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, CompilingBudget.born, CompilingBudget.circuitOut,
    PiLp.continuousLinearEquiv_symm_apply]

end MFGad

end HilbertMB
