/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianShared
import FTQCLean.FT.Generic.KitStabSharing
import FTQCLean.FT.Generic.Lemma157FragileTower
import FTQCLean.FT.Generic.Lemma157Inputs
import FTQCLean.FT.Generic.Lemma157RegisterShare
import FTQCLean.FT.RoutedCP.Rates
import FTQCLean.FT.Universal.WaitedProgram

/-!
# Theorem 15.5 for universal circuits on a stabilizer code with the magic state at every level

Gottesman, Theorem 15.5 with Sections 13.3-13.5 and 15.8.3. A Clifford + `T` word is run as a
program with magic state distillation on qubits, with a wait location on every idle qubit
(`MemTower.FProg.uProgW`, Definition 10.1): after every location of the body of the program, a wait
on every other qubit. The qubits are placed at
places of registers of `k ^ (L + 1)` qubits (`StabKit.towPlace`), several of them in one register,
the raw magic states in registers of their own with at most `a` of them in each, and the circuit on
registers is simulated by the concatenation `StabKit.towK` of a stabilizer code with `k` logical
qubits, in which the magic states are encoded level by level. Under Hamiltonian noise with
`m η = p`:

* one decoder for all inputs maps the fault-path operators to families with the rate
  `p / 2 ^ (L + 1)` at the ordinary locations and `9 c p`, `c` six times the length of a gadget, at
  the injections (`StabKit.exists_dec_tower_magic`, `StabKit.isLocallyBounded_tower_magic`);
* a fault of an injection acts on a whole register; on the fault paths of injections the free places
  of the registers are counted to the bath, and the fault counts as one at every raw magic state of
  the register (`Kit.KSpec.Apart.eq_zero_of_place`);
* the fault paths for which every factory of magic states succeeds after this enlargement have a
  small complement (`StabKit.ampLE_towPlace`), and on the input that the word maps to `|o⟩` they
  give the outcome `o` (`MemTower.FProg.runsIn_uProgW`);
* the input `|0…0⟩` is a superposition of these inputs, with the amplitudes of the state of the
  word, and the noise does not depend on the input (`QHam.statDist_le_of_inputs_of_dec`).

## Main statements

* `StabKit.statDist_tower_magic_le_of_hamModel`: the bound for one Hamiltonian model.
* `StabKit.threshold_hamiltonian_tower_shared_cliffordT`: **Theorem 15.5 for Clifford + `T` words**
  with the code and the magic state at every level.
* `StabKit.threshold_hamiltonian_tower_shared_gateSet`: the same for circuits over a finite gate
  set.
* `StabKit.threshold_hamiltonian_tower_cliffordT`, `StabKit.threshold_hamiltonian_tower_gateSet`:
  the case of raw magic states that are alone in their registers.

**Scope restriction (input):** the register of the ideal circuit starts in the encoded state
`|0…0⟩`, prepared without noise, as in `StabKit.exists_level_statDist_tower_regs`; the ancillas and
the magic states are prepared by gadgets with noise. The circuit ends with the measurement of every
qubit of the register, by gadgets with noise. In `StabKit.threshold_hamiltonian_prep_cliffordT` of
`FTQCLean.FT.Generic.KitStabPrepHam` the input is prepared by gadgets with noise too, from an
arbitrary state of the physical qubits. The restriction concerns
`StabKit.statDist_tower_magic_le_of_hamModel`, `StabKit.exists_level_hamiltonian_tower_of_apart` and
the four theorems `StabKit.threshold_hamiltonian_tower_*`. The program `StabKit.magicSpec`, its good
fault paths `StabKit.magicGood` and the other lemmas of this file carry none; the theorems with a
prepared input (`FTQCLean.FT.Generic.KitStabPrepHam`, `FTQCLean.FT.Generic.KitStabCoherent`) use
them.

The classical control is without noise and the records are kept, which is part of Definition 15.2
and of Definition 10.1. The threshold is not optimized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.3-13.5, 14.3, 15.1.1, 15.8.3, Definition 15.2,
Theorems 13.3 and 15.5, Lemmas 15.6 and 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open QHam QCoh CoherentTower NonMarkovianModel

variable {Lb Rd : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}

/-- The runs through a list of locations do not depend on the part of the final readout that is
shown. -/
theorem LocData.ops_withRd (rdL : Lb → Rd) {V Mm I : Type} [Fintype V] [DecidableEq V]
    (D : LocData A V Mm I) (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
      LocData.ops (A := A.withRd rdL) ⟨D.sh, D.pos, D.sel, D.upd⟩ F v l m = D.ops F v l m
  | [], _ => rfl
  | i :: l, m => congrArg (· * (locSp (D.sh i) (F i) (D.sel i m) (v i)).map
      (liftA (D.pos i)).toLinearMap) (ops_withRd rdL D F v l (D.upd i m (v i)))

/-- The fault runs of a circuit do not depend on the part of the final readout that is shown. -/
theorem KSpec.runSpan_withRd (s : KSpec A Out) (rdL : Lb → Rd) (f : s.M → (s.B → Rd) → Out)
    (Φ : Finset (Fin (s.n + 2))) : (s.withRd rdL f).circ.runSpan Φ = s.circ.runSpan Φ :=
  Submodule.ext fun ξ => forall_congr' fun o => iff_of_eq (congrArg
    (fun U : Submodule ℂ _ => (fun q => ξ (o, q)) ∈ U.map s.circ.onInput)
      (LocData.ops_withRd rdL s.circ.prog.data (· ∈ Φ) (s.circ.visR o) _ s.circ.m0))

end Kit

namespace StabKit

open Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh CoherentTower NonMarkovianModel
  Compile DistillTower CDist

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-! ### Constants -/

omit [DecidableEq ι] in
/-- The gadgets have at least `35` locations, by the crude bound that defines the threshold. -/
theorem thirtyfive_le_wL (S : StabCode ι) (ht : 1 ≤ t) : 35 ≤ wL S t := by
  refine le_trans ?_ (cL_lt_wL S t).le
  have h1 : ∀ d m : ℕ, 8 ≤ lmB t d (m + 1) := fun d m => by
    have h4 : 4 ≤ nR t := Nat.mul_le_mul (Nat.succ_le_succ ht) (Nat.succ_le_succ ht)
    calc 8 = 4 * (1 * 2) := rfl
      _ ≤ _ := Nat.mul_le_mul h4 (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) (by omega))
  have h2 := h1 (Fintype.card ((Fin 2 × Unit) × ι)) (Fintype.card ((Fin 2 × Unit) × Fin S.rank))
  rw [cL, gB]
  omega

omit [DecidableEq ι] in
/-- **Below the threshold of the concatenation the rate of the preparations of the magic state is
one that distillation tolerates**, for coherent faults. -/
theorem magicRate_tower_le (hk : 0 < S.numLogical) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towThreshold S t) : 210 * (9 * (6 * wL S t) * p) ≤ 1 / 2 := by
  have h3 : (35 : ℝ) ≤ wL S t := by exact_mod_cast thirtyfive_le_wL S ht
  have hg := one_le_growth hk
  set a : ℝ := 6 * wL S t with ha
  have h4 : (4 * a) ^ 2 ≤ (4 * a * (S.numLogical : ℝ) ^ 2) ^ (t + 1) :=
    (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hg) 2).trans
      (pow_le_pow_right₀ (by nlinarith) (by omega))
  have h5 : towThreshold S t ≤ 1 / (4 * (4 * a) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h6 := hp.trans h5
  rw [le_div_iff₀ (by positivity)] at h6
  have h7 : 0 ≤ a * p := by positivity
  nlinarith

/-! ### The distance for one Hamiltonian model -/

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The outcome distribution of the simulation by the concatenation with the magic state at every
level** (Gottesman, Theorem 15.5, eqs. (15.97)-(15.104), with Section 13.5). Let `s` be a circuit on
registers of `k ^ L` qubits with injections of raw magic states, whose input is the superposition
`∑ o, c o • u o` of inputs `u o` on which the fault runs on the good fault paths `𝒢` give the
outcome `o`. Let `e` be the total amplitude of the other fault paths for the rate `9 a m η` at the
injections and `m η / 2 ^ L` at the other locations. Then for a Hamiltonian model of the simulation
of `s` by `L` levels with coupling terms of norm at most `η`, at most `m` of them at each location,
and `m η ≤ StabKit.towThreshold S t`, the outcome distribution is within `e (2 + 3 e)` of
`‖c o‖ ^ 2`. -/
theorem statDist_tower_magic_le_of_hamModel (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {L : ℕ} {s : KSpec (towA S.numLogical True L) Out}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : (levSeq (towK hk t True) L s).circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) (hle : m * η ≤ towThreshold S t)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ}
    (he : AmpLE.{w} 𝒢 (fun j => if towInj S.numLogical True L (s.circ.prog.sh j) = true then
      9 * (6 * wL S t) * (m * η) else m * η / 2 ^ L) e)
    {u : Out → (s.B → TowLb S.numLogical L) → ℂ} (hu : ∀ o, star (u o) ⬝ᵥ u o = 1) {c : Out → ℂ}
    (hc : ∑ o, ‖c o‖ ^ 2 = 1) (hin : s.circ.input = ∑ o, c o • u o)
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ (s.circ.withInput (u o) (hu o)).runSpan Φ,
      ∀ p, s.circ.readR p ≠ o → ξ p = 0) {h₀ : H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (levSeq (towK hk t True) L s).circ.readR
      (Mh.evolution (Mh.initI h₀))) (fun o => ‖c o‖ ^ 2) ≤ e * (2 + 3 * e) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_dec_tower_magic hk hd True L s
  exact statDist_le_of_inputs_of_hamModel (s := s) (enc := encSeq (towK hk t True) L s)
    (fun ψ hψ => encSeq_norm (towK hk t True) L s hψ) (encSeq_input (towK hk t True) L s)
    (J := J) (Dec := Dec) hDec Mh hη hm
    (fun Wt hW => isLocallyBounded_tower_magic hk ht True L s (by positivity) hle Wt hW)
    he hu hc hin hG h1

/-! ### Clifford + `T` words -/

section Word

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The program of a Clifford + `T` word with `r` rounds of distillation on the input `|0…0⟩` of
its register, with a wait location on every idle qubit** (Gottesman, Definition 10.1), as a circuit
over the alphabet of the concatenation: after every location of the body of the program a wait on
every other qubit (`MemTower.FProg.uProgW`). The outcomes of the final measurements are kept in the
classical memory. -/
noncomputable def magicSpec (gl : List (RGate κ)) (r : ℕ) :
    KSpec (alph True fun _ => ()) (κ → F2) :=
  (ofQSpec (uProgW gl r ket0 ket0_norm)).withRd (fun _ => ()) fun m _ =>
    (uProgW gl r ket0 ket0_norm).read m 0

/-- The positions of the program with waits that are locations of the program. -/
noncomputable def magicSel (gl : List (RGate κ)) (r : ℕ) (j : Fin ((magicSpec gl r).n + 2)) :
    Bool :=
  waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)) j

/-- **The locations of the program of the word among those of the program with waits.** -/
noncomputable def magicPos (gl : List (RGate κ)) (r : ℕ) :
    Fin ((progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2) ↪
      Fin ((magicSpec gl r).n + 2) :=
  ⟨QSpec.selPos (magicSel gl r)
      (length_filter_waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))),
    QSpec.selPos_injective _ _⟩

/-- The locations of the program are selected. -/
theorem magicSel_magicPos (gl : List (RGate κ)) (r : ℕ) (i) :
    magicSel gl r (magicPos gl r i) = true :=
  QSpec.selPos_spec (magicSel gl r)
    (length_filter_waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))) i

/-- Every selected position is a location of the program. -/
theorem exists_magicPos (gl : List (RGate κ)) (r : ℕ) {j : Fin ((magicSpec gl r).n + 2)}
    (hj : magicSel gl r j = true) : ∃ i, magicPos gl r i = j :=
  QSpec.exists_selPos (magicSel gl r)
    (length_filter_waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))) hj

/-- **The good fault paths of the program with waits**: no fault at a wait inserted in the program,
and the faults at the locations of the program form a good fault path of the program (all at
injections, and no malignant set of a factory). -/
def magicGood (gl : List (RGate κ)) (r : ℕ) : Set (Finset (Fin ((magicSpec gl r).n + 2))) :=
  {Φ | Disjoint Φ (univ.filter fun j => magicSel gl r j = false) ∧
    (univ.filter fun i => magicPos gl r i ∈ Φ) ∈
      goodPaths (ccirc gl.get) (cmag gl.get) (Fac.depth r)}

/-- The faults of a good fault path are at locations of the program. -/
theorem magicSel_of_mem_magicGood (gl : List (RGate κ)) (r : ℕ)
    {Φ : Finset (Fin ((magicSpec gl r).n + 2))} (hΦ : Φ ∈ magicGood gl r) {j} (hj : j ∈ Φ) :
    magicSel gl r j = true := by
  by_contra h
  exact disjoint_left.1 hΦ.1 hj (mem_filter.2 ⟨mem_univ _, by simpa using h⟩)

/-- The injections of the program with waits at the locations of the program. -/
theorem isInj_sh_magicPos (gl : List (RGate κ)) (r : ℕ) (i) :
    isInj ((magicSpec gl r).circ.prog.sh (magicPos gl r i)) = true ↔
      (kindOfList (.inr none) (progKs (wordCirc gl r)
        (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))) i).IsInj := by
  have h1 := isInj_sh_ofQSpec (uProgW gl r ket0 ket0_norm) (magicPos gl r i)
  have h2 := QSpec.kind_selPos _
    (length_filter_waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
    (map_filter_kind_uProgW gl r ket0 ket0_norm) i
  refine (Eq.congr_left h1).trans (decide_eq_true_iff.trans ?_)
  exact (congrArg QK.IsInj h2).to_iff.trans (isInj_unK _ _)

/-- The input of the program that the word maps to `|o⟩`. -/
noncomputable def magicIn (gl : List (RGate κ)) (r : ℕ) (o : κ → F2) : (WQ gl r → F2) → ℂ :=
  regInp (fun i => (Sum.inl (wordReg gl r i) : WQ gl r)) (wordIn gl o)

theorem magicIn_norm (gl : List (RGate κ)) (r : ℕ) (o : κ → F2) :
    star (magicIn gl r o) ⬝ᵥ magicIn gl r o = 1 :=
  regInp_norm (wordRegQ_injective gl r) (wordIn_norm gl o)

/-- The input `|0…0⟩` of the program is a superposition of the inputs `magicIn`. -/
theorem magicSpec_input (gl : List (RGate κ)) (r : ℕ) :
    (magicSpec gl r).circ.input = ∑ o, wordVec gl o • magicIn gl r o :=
  (congrArg (regInp _) (ket0_eq_sum gl)).trans (regInp_sum _ _ _ _)

/-- **On the input that the word maps to `|o⟩` the good fault paths give the outcome `o`.** -/
theorem magicSpec_good (gl : List (RGate κ)) (r : ℕ) (o : κ → F2)
    {Φ : Finset (Fin ((magicSpec gl r).n + 2))}
    (hΦ : Φ ∈ magicGood gl r)
    {ξ : (magicSpec gl r).circ.Rec × ((magicSpec gl r).B → F2) → ℂ}
    (hξ : ξ ∈ ((magicSpec gl r).circ.withInput (magicIn gl r o) (magicIn_norm gl r o)).runSpan Φ)
    (p : (magicSpec gl r).circ.Rec × ((magicSpec gl r).B → F2))
    (hp : (magicSpec gl r).circ.readR p ≠ o) : ξ p = 0 := by
  have h1 : ξ ∈ (ofQSpec (uProgW gl r (wordIn gl o) (wordIn_norm gl o))).circ.runSpan Φ :=
    (KSpec.runSpan_withRd (ofQSpec (uProgW gl r (wordIn gl o) (wordIn_norm gl o))) (fun _ => ())
      (fun m _ => (uProgW gl r (wordIn gl o) (wordIn_norm gl o)).read m 0) Φ).le hξ
  have h2 := slice_mem_of_runsIn (fun _ => injOK_true _)
    (runsIn_uProgW gl r o (fun j hj => magicSel_of_mem_magicGood gl r hΦ hj) hΦ.2) h1 p.1
  exact congrFun (eq_zero_of_mem_outSub h2 hp) p.2

/-- **The total amplitude of the bad fault paths of the program**: with the rate `ω` at the
injections and `q` at the other locations, the waits included, it is at most
`(1 + q) ^ N (1 + malCost r ω) ^ K - 1`, `N` the number of locations and `K` the length of the
word. -/
theorem ampLE_magicSpec (gl : List (RGate κ)) (r : ℕ) {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) :
    AmpLE.{w} (L := Fin ((magicSpec gl r).n + 2)) (magicGood gl r)
      (fun j => if isInj ((magicSpec gl r).circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ ((magicSpec gl r).n + 2) * (1 + malCost r ω) ^ gl.length - 1) := by
  set X : Finset (Fin ((magicSpec gl r).n + 2)) := univ.filter fun j => magicSel gl r j = false
  have hsel : ∀ i, magicSel gl r (magicPos gl r i) = true := magicSel_magicPos gl r
  have hXf : ∀ x ∈ X, ∀ l, magicPos gl r l ≠ x := fun x hx l e => by
    have h := (mem_filter.1 hx).2
    rw [← e, hsel] at h
    simp at h
  have hρ0 : ∀ j, 0 ≤ if isInj ((magicSpec gl r).circ.prog.sh j) = true then ω else q := fun j => by
    split_ifs
    · exact hω
    · exact hq
  have hA := (ampLE_goodPaths.{w} (ccirc gl.get) (cmag gl.get) r hq hω).extend (magicPos gl r) hXf
    hρ0 fun l => if_congr (isInj_sh_magicPos gl r l) rfl rfl
  have hXq : ∀ x ∈ X, (1 + if isInj ((magicSpec gl r).circ.prog.sh x) = true then ω else q) =
      1 + q := fun x hx => by
    obtain ⟨b, hb⟩ := kind_uProgW_of_waitSel gl r ket0 ket0_norm (mem_filter.1 hx).2
    have h1 : isInj ((magicSpec gl r).circ.prog.sh x) = false :=
      (isInj_sh_ofQSpec (uProgW gl r ket0 ket0_norm) x).trans
        (decide_eq_false (by rw [hb]; exact id))
    rw [h1]
    rfl
  have hcard : #X + ((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2) ≤
        (magicSpec gl r).n + 2 := by
    have hd : Disjoint X (univ.map (magicPos gl r)) := disjoint_left.2 fun x hx hm => by
      obtain ⟨l, -, e⟩ := mem_map.1 hm
      exact hXf x hx l e
    have h1 := card_le_univ (X ∪ univ.map (magicPos gl r))
    simp only [card_union_of_disjoint hd, card_map, card_univ, Fintype.card_fin] at h1
    exact h1
  intro V _ _ W hW
  have h0 := malCost_nonneg r hω
  refine (hA V W hW).trans ?_
  rw [prod_congr rfl hXq, prod_const, add_sub_cancel, ← mul_assoc, ← pow_add]
  refine sub_le_sub_right (mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
    (pow_le_pow_right₀ (by linarith) (card_TIdx_le gl.get)) (by positivity) (by positivity)) _

/-- The faults of the good fault paths are at the preparations of the raw magic states. -/
theorem isInj_of_mem_magicGood (gl : List (RGate κ)) (r : ℕ)
    {Φ : Finset (Fin ((magicSpec gl r).n + 2))} (hΦ : Φ ∈ magicGood gl r) {j} (hj : j ∈ Φ) :
    isInj ((magicSpec gl r).circ.prog.sh j) = true := by
  obtain ⟨i, rfl⟩ := exists_magicPos gl r (magicSel_of_mem_magicGood gl r hΦ hj)
  exact (isInj_sh_magicPos gl r i).2 (hΦ.2.1 i (mem_filter.2 ⟨mem_univ _, hj⟩))

/-- The number of qubits of the program, all of which are prepared at its beginning. -/
theorem card_WQ_le (gl : List (RGate κ)) (r : ℕ) :
    Fintype.card (WQ gl r) ≤ (magicSpec gl r).n := by
  change Fintype.card (UQ (wordCirc gl r)) ≤ (waitProgKs (wordCirc gl r) _).length
  rw [waitProgKs, List.length_append, length_resetKs]
  exact Nat.le_add_right _ _

/-- The qubit prepared by a location of the beginning of the program. -/
noncomputable def magicWire (gl : List (RGate κ)) (r : ℕ) (j : Fin ((magicSpec gl r).n + 2)) :
    (magicSpec gl r).B :=
  progWire gl r j

/-- The program begins with a preparation of every qubit. -/
theorem blk_magicSpec (gl : List (RGate κ)) (r : ℕ) {j : Fin ((magicSpec gl r).n + 2)}
    (hj : j.val < Fintype.card (WQ gl r)) :
    (magicSpec gl r).circ.prog.blk j = {magicWire gl r j} := by
  have hl : j.val < (univ : Finset (WQ gl r)).toList.length := by simpa using hj
  have h1 : (magicSpec gl r).circ.prog.blk j = ((uProgW gl r ket0 ket0_norm).kind j).supp :=
    congrFun (blk_ofQSpec (uProgW gl r ket0 ket0_norm)) j
  have h2 : kindOfList (.inr none) (waitProgKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))) j = resetK ((leafSet (ccirc gl.get)
        (cmag gl.get) (Fac.depth r)).map ⟨Sum.inl, Sum.inl_injective⟩)
          (univ : Finset (WQ gl r)).toList[j.val] :=
    kindOfList_resetKs (Q := UQ (wordCirc gl r)) _ _ _ hl
  have h3 : ∀ (R : Finset (WQ gl r)) (a : QK (WQ gl r)), (unK R a).supp = a.supp := by
    intro R a
    cases a with
    | prep q =>
      rw [unK_prep]
      split_ifs <;> rfl
    | _ => rfl
  rw [h1, magicWire, progWire_eq gl r hl]
  exact (h3 _ _).trans ((congrArg QK.supp h2).trans (FProg.supp_resetK _ _))

/-- The preparations of the raw magic states are at the beginning of the program. -/
theorem lt_card_of_isInj (gl : List (RGate κ)) (r : ℕ) {j : Fin ((magicSpec gl r).n + 2)}
    (hj : isInj ((magicSpec gl r).circ.prog.sh j) = true) : j.val < Fintype.card (WQ gl r) := by
  have h1 := isInj_sh_ofQSpec (uProgW gl r ket0 ket0_norm) j
  have h2 := (isInj_unK _ _).1 (decide_eq_true_iff.1 ((Eq.congr_left h1).mp hj))
  exact lt_card_of_isInj_waitProgKs _ _ h2

/-- The locations of the beginning of the program act on different qubits. -/
theorem disjoint_blk_magicSpec (gl : List (RGate κ)) (r : ℕ) (i j : Fin ((magicSpec gl r).n + 2))
    (hi : i.val < Fintype.card (WQ gl r)) (hj : j.val < Fintype.card (WQ gl r)) (hij : i ≠ j) :
    Disjoint ((magicSpec gl r).circ.prog.blk i) ((magicSpec gl r).circ.prog.blk j) := by
  rw [blk_magicSpec gl r hi, blk_magicSpec gl r hj, disjoint_singleton]
  exact fun h => hij (Fin.ext (progWire_inj gl r hi hj h))

/-- **The raw magic states that share a register with those of a fault path.** -/
theorem reach_magicSpec (gl : List (RGate κ)) (r : ℕ) {V lam : Type} [DecidableEq V]
    {e : (magicSpec gl r).B ↪ V × lam} {Φ : Finset (Fin ((magicSpec gl r).n + 2))}
    (h1 : ∀ i ∈ Φ, isInj ((magicSpec gl r).circ.prog.sh i) = true) :
    (magicSpec gl r).reach e isInj Φ = univ.filter fun j => j ∈ Φ ∨
      isInj ((magicSpec gl r).circ.prog.sh j) = true ∧ ∃ i ∈ Φ,
        isInj ((magicSpec gl r).circ.prog.sh i) = true ∧
          (e (magicWire gl r i)).1 = (e (magicWire gl r j)).1 := by
  have h2 : ∀ i, isInj ((magicSpec gl r).circ.prog.sh i) = true →
      (magicSpec gl r).circ.prog.blk i = {magicWire gl r i} := fun i hi =>
    blk_magicSpec gl r (lt_card_of_isInj gl r hi)
  refine filter_congr fun j _ => ?_
  constructor
  · rintro ⟨hj, i, hi, b, hb, b', hb', h⟩
    rw [h2 j hj, mem_singleton] at hb
    rw [h2 i (h1 i hi), mem_singleton] at hb'
    subst hb hb'
    exact .inr ⟨hj, i, hi, h1 i hi, h.symm⟩
  · rintro (hj | ⟨hj, i, hi, hi', h⟩)
    · have h3 := h2 j (h1 j hj) ▸ mem_singleton_self (magicWire gl r j)
      exact ⟨h1 j hj, j, hj, _, h3, _, h3, rfl⟩
    · exact ⟨hj, i, hi, _, h2 j hj ▸ mem_singleton_self _, _,
        h2 i hi' ▸ mem_singleton_self _, h.symm⟩

/-- **On registers, on the input that the word maps to `|o⟩`, the fault paths that are good after
every fault is spread over the raw magic states in its register give the outcome `o`**, if the raw
magic states are apart from the other qubits. -/
theorem towPlace_good (gl : List (RGate κ)) (r : ℕ) {k L : ℕ} {V : Type} [Fintype V]
    [DecidableEq V] {e : (magicSpec gl r).B ↪ V × Lam k L} {m : ℕ}
    (he : (magicSpec gl r).Apart e isInj m) (o : κ → F2)
    {Φ : Finset (Fin ((magicSpec gl r).n + 2))}
    (hΦ : (univ.filter fun j => j ∈ Φ ∨ isInj ((magicSpec gl r).circ.prog.sh j) = true ∧ ∃ i ∈ Φ,
      isInj ((magicSpec gl r).circ.prog.sh i) = true ∧
        (e (magicWire gl r i)).1 = (e (magicWire gl r j)).1) ∈ magicGood gl r)
    {ξ : (towPlace (magicSpec gl r) L e).circ.Rec ×
      ((towPlace (magicSpec gl r) L e).B → TowLb k (L + 1)) → ℂ}
    (hξ : ξ ∈ ((towPlace (magicSpec gl r) L e).circ.withInput (placeInput e (magicIn gl r o))
      (placeInput_norm e (magicIn_norm gl r o))).runSpan Φ)
    (p : (towPlace (magicSpec gl r) L e).circ.Rec ×
      ((towPlace (magicSpec gl r) L e).B → TowLb k (L + 1)))
    (hp : (towPlace (magicSpec gl r) L e).circ.readR p ≠ o) : ξ p = 0 := by
  have h1 : ∀ i ∈ Φ, isInj ((magicSpec gl r).circ.prog.sh i) = true := fun i hi =>
    isInj_of_mem_magicGood gl r hΦ (mem_filter.2 ⟨mem_univ i, .inl hi⟩)
  exact he.eq_zero_of_place (a := Fintype.card (WQ gl r)) (fun i => lt_card_of_isInj gl r)
    (fun i hi => ⟨_, blk_magicSpec gl r (lt_card_of_isInj gl r hi)⟩) (disjoint_blk_magicSpec gl r)
    h1 (magicIn_norm gl r o)
    (fun ξ hξ p hp => magicSpec_good gl r o hΦ ((reach_magicSpec gl r (e := e) h1) ▸ hξ) p hp)
    hξ p hp

/-- **The total amplitude of the fault paths of the program that are bad after every fault is spread
over the raw magic states in its register**, if at most `m` raw magic states share a register and
`(1 + ω) ^ m ≤ 1 + ω' ^ m`. -/
theorem ampLE_towPlace (gl : List (RGate κ)) (r : ℕ) {k L : ℕ} {V : Type} [DecidableEq V]
    {e : (magicSpec gl r).B ↪ V × Lam k L} {m : ℕ}
    (he : (magicSpec gl r).Apart e isInj m) {q ω ω' : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (h0 : 0 ≤ ω')
    (h1 : ω' ≤ 1) (h : (1 + ω) ^ m ≤ 1 + ω' ^ m) :
    AmpLE.{w} (L := Fin ((magicSpec gl r).n + 2))
      {Φ | (univ.filter fun j => j ∈ Φ ∨ isInj ((magicSpec gl r).circ.prog.sh j) = true ∧
        ∃ i ∈ Φ, isInj ((magicSpec gl r).circ.prog.sh i) = true ∧
          (e (magicWire gl r i)).1 = (e (magicWire gl r j)).1) ∈ magicGood gl r}
      (fun j => if isInj ((magicSpec gl r).circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ ((magicSpec gl r).n + 2) * (1 + malCost r ω') ^ gl.length - 1) := by
  have h3 : ∀ i, isInj ((magicSpec gl r).circ.prog.sh i) = true →
      #{j | isInj ((magicSpec gl r).circ.prog.sh j) = true ∧
        (e (magicWire gl r j)).1 = (e (magicWire gl r i)).1} ≤ m := by
    intro i hi
    have h2 : magicWire gl r i ∈ (magicSpec gl r).circ.prog.blk i :=
      blk_magicSpec gl r (lt_card_of_isInj gl r hi) ▸ mem_singleton_self _
    refine (card_le_card_of_injOn (magicWire gl r) (fun j hj => ?_)
      fun j hj j' hj' hjj => ?_).trans (he i hi _ h2).1
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.2⟩
    · exact Fin.ext (progWire_inj gl r (lt_card_of_isInj gl r (mem_filter.1 hj).2.1)
        (lt_card_of_isInj gl r (mem_filter.1 hj').2.1) hjj)
  convert (ampLE_magicSpec.{w} gl r hq h0).shared
    (fun j => isInj ((magicSpec gl r).circ.prog.sh j))
    (fun j => (e (magicWire gl r j)).1) h3 hq hω h0 h1 h

/-- **Rounds and levels for a given precision** (Gottesman, Theorem 15.5 with Section 13.4), for the
rate `ω` at the preparations of the raw magic states and `N r` other locations in the program with
`r` rounds. -/
theorem exists_rounds_levels {p ω : ℝ} (hp0 : 0 ≤ p) (hω0 : 0 ≤ ω) (hω : 210 * ω ≤ 1 / 2)
    (k : ℕ) (N : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∃ e : ℝ, e * (2 + 3 * e) ≤ ε ∧
      (1 + p / 2 ^ (L + 1)) ^ N r * (1 + malCost r ω) ^ k - 1 = e := by
  set δ : ℝ := min ε 1 / 16 with hδ
  have hδ0 : 0 < δ := div_pos (lt_min hε one_pos) (by norm_num)
  have hδ1 : 16 * δ ≤ 1 := by rw [hδ]; linarith [min_le_right ε 1]
  have hδε : 16 * δ ≤ ε := by rw [hδ]; linarith [min_le_left ε 1]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k * malCost r ω ≤ δ / 2 := by
    have h1 : Filter.Tendsto (fun r : ℕ => (k : ℝ) * (1 / 2) ^ r) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (k : ℝ)
    obtain ⟨r, h2⟩ := (h1.eventually_le_const (half_pos hδ0)).exists
    refine ⟨r, (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h2⟩
    have h3 : (210 * ω) ^ 2 ^ r ≤ (1 / 2 : ℝ) ^ r :=
      (pow_le_pow_left₀ (by positivity) hω _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)
    have h4 : (0 : ℝ) ≤ (210 * ω) ^ 2 ^ r := by positivity
    linarith [malCost_le r hω0 (by linarith)]
  obtain ⟨L₀, hL₀⟩ := exists_level_mul_le (N r) p (half_pos hδ0)
  refine ⟨r, L₀, fun L hL => ⟨_, ?_, rfl⟩⟩
  have hc : 0 ≤ p / 2 ^ (L + 1) := by positivity
  have hY := malCost_nonneg r hω0
  have he : (1 + p / 2 ^ (L + 1)) ^ N r * (1 + malCost r ω) ^ k - 1 ≤ 2 * δ :=
    one_add_pow_mul_sub_one_le hc hY (by linarith [hL₀ L hL]) (by linarith)
  have he0 : 0 ≤ (1 + p / 2 ^ (L + 1)) ^ N r * (1 + malCost r ω) ^ k - 1 :=
    sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_pow₀ (by linarith)))
  generalize (1 + p / 2 ^ (L + 1)) ^ N r * (1 + malCost r ω) ^ k - 1 = e at he he0
  nlinarith

/-- **Theorem 15.5 with raw magic states that share registers, for a given rate `ω'`** (Gottesman,
Theorem 15.5 with Sections 13.3-13.5): the statement of
`StabKit.threshold_hamiltonian_tower_shared_cliffordT` for every rate `ω' ≤ 1 / 420` with
`(1 + ω) ^ a ≤ 1 + ω' ^ a`, `ω` the rate at the preparations of the raw magic states and `a` the
number of raw magic states in one register. -/
theorem exists_level_hamiltonian_tower_of_apart (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hle : m * η ≤ towThreshold S t) {a : ℕ} {ω' : ℝ} (h0 : 0 ≤ ω') (h1 : 210 * ω' ≤ 1 / 2)
    (ha : (1 + 9 * (6 * wL S t) * (m * η)) ^ a ≤ 1 + ω' ^ a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
      (b : (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.Rec)
      (Mh : HamNoise.HamModel (HamNoise.kitData
        (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) H n),
      Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {β : Type} (ρ : BathMixture H β),
        statDist (ρ.law fun h => outDistQ
          (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.readR
            (Mh.evolution (tensV (HamNoise.kitInput
              (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) h)))
          (wordLaw gl) ≤ ε := by
  have hp0 : 0 ≤ m * η := by positivity
  obtain ⟨r, L₀, h⟩ := exists_rounds_levels hp0 h0 h1 gl.length
    (fun r => (magicSpec gl r).n + 2) hε
  refine ⟨r, L₀, fun L hL V _ _ e he H _ _ _ n b Mh hM hη hm β ρ =>
    HamNoise.statDist_law_le_of_isRegular (fun Mh hη hm => ρ.statDist_law_le fun h₀ h2 => ?_)
      hM hη hm⟩
  obtain ⟨x, hx, hxe⟩ := h L hL
  have hA := ampLE_towPlace.{w} gl r he (q := m * η / 2 ^ (L + 1))
    (ω := 9 * (6 * wL S t) * (m * η)) (by positivity) (by positivity) h0
    (by linarith) ha
  rw [hxe] at hA
  have h3 : (towPlace (magicSpec gl r) L e).circ.input =
      ∑ o, wordVec gl o • placeInput e (magicIn gl r o) :=
    (congrArg (placeInput e) (magicSpec_input gl r)).trans
      ((map_sum (placeInput e) _ _).trans (sum_congr rfl fun o _ => map_smul (placeInput e) _ _))
  have h4 := statDist_tower_magic_le_of_hamModel hk hd ht (s := towPlace (magicSpec gl r) L e) Mh
    hη hm hle hA (fun o => placeInput_norm e (magicIn_norm gl r o)) (sum_norm_wordVec_sq gl) h3
    (fun o Φ hΦ ξ hξ p hp => towPlace_good gl r he o hΦ hξ p hp) h2
  rw [show (fun o => ‖wordVec gl o‖ ^ 2) = wordLaw gl from funext (norm_wordVec_sq gl)] at h4
  exact h4.trans hx

/-- **The threshold theorem for Hamiltonian noise and Clifford + `T` words, with the magic state at
every level** (Gottesman, Theorem 15.5 with Sections 13.3-13.5). Let `S` be a stabilizer code with a
logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let `m η ≤ StabKit.towThreshold S t`.
For every Clifford + `T` word and every `ε > 0` there is a number of rounds of distillation such
that, from some level of concatenation on, for every placement of the qubits of the program at
logical qubits of blocks of the highest level in which the raw magic states are alone in their
blocks, for every Hamiltonian model of Definition 15.2 on the data of the simulation, with terms
integrable in time, a bath on any Hilbert space, coupling terms of norm at most `η` and at most `m`
of them at each location, and for every mixed state of the bath, the outcome distribution is within
`ε` of the measurement distribution of the word applied to `|0…0⟩`. All gadgets are subject to the
noise, those of the magic states and of the final measurement included. -/
theorem threshold_hamiltonian_tower_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ towThreshold S t)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
      (b : (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.Rec)
      (Mh : HamNoise.HamModel (HamNoise.kitData
        (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) H n),
      Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {β : Type} (ρ : BathMixture H β),
        statDist (ρ.law fun h => outDistQ
          (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.readR
            (Mh.evolution (tensV (HamNoise.kitInput
              (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) h)))
          (wordLaw gl) ≤ ε := by
  have hp0 : 0 ≤ m * η := by positivity
  obtain ⟨r, L₀, h⟩ := exists_level_hamiltonian_tower_of_apart.{w} hk hd ht hη0 hle (a := 1)
    (by positivity) (magicRate_tower_le hk ht hp0 hle) (by rw [pow_one, pow_one]) gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => h L hL V e
    (he.apart fun i hi => ⟨_, blk_magicSpec gl r (lt_card_of_isInj gl r hi)⟩)⟩

/-- **The threshold theorem for Hamiltonian noise and circuits over a finite gate set, with the
magic state at every level** (Gottesman, Theorem 15.5 with Sections 13.3-13.5, 15.1.1 and
Theorem 15.1): under the hypotheses of `StabKit.threshold_hamiltonian_tower_cliffordT`, for every
finite family of unitary gates, every circuit `c` of gates of the family and every `ε > 0` there are
a word over `H`, `T`, `T†` and `CNOT`, a number of rounds and a number of levels from which on the
outcome distribution of the simulation of the program of the word is within `ε` of the measurement
distribution of `c` on `|0…0⟩`. -/
theorem threshold_hamiltonian_tower_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
      (b : (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.Rec)
      (Mh : HamNoise.HamModel (HamNoise.kitData
        (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) H n),
      Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {β : Type} (ρ : BathMixture H β),
        statDist (ρ.law fun h => outDistQ
          (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.readR
            (Mh.evolution (tensV (HamNoise.kitInput
              (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) h)))
          (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_hamiltonian_tower_cliffordT hk hd ht hη0 hle gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he H _ _ _ n b Mh hM hη hm β ρ =>
    hgl _ (h L hL V e he H b Mh hM hη hm ρ)⟩

/-! ### Raw magic states that share registers -/

/-- **The threshold theorem for Hamiltonian noise and Clifford + `T` words with raw magic states
that share registers** (Gottesman, Theorem 15.5 with Sections 13.3-13.5). Let `S` be a stabilizer
code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let `m η` be at most
`StabKit.shareThreshold S t a`. The statement is that of
`StabKit.threshold_hamiltonian_tower_cliffordT` for all placements of the qubits of the program at
logical qubits of blocks of the highest level in which the blocks of the raw magic states hold no
other qubit and at most `a` raw magic states each, of the same factory or of different ones. A fault
of a preparation acts on the whole block, so that all its raw magic states can fail together; for
this reason the threshold depends on `a`. -/
theorem threshold_hamiltonian_tower_shared_cliffordT (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m a : ℕ}
    (hle : m * η ≤ shareThreshold S t a) (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
      (b : (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.Rec)
      (Mh : HamNoise.HamModel (HamNoise.kitData
        (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) H n),
      Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {β : Type} (ρ : BathMixture H β),
        statDist (ρ.law fun h => outDistQ
          (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.readR
            (Mh.evolution (tensV (HamNoise.kitInput
              (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) h)))
          (wordLaw gl) ≤ ε :=
  exists_level_hamiltonian_tower_of_apart.{w} hk hd ht hη0 (hle.trans (min_le_left _ _))
    (by norm_num) (by norm_num) (shareRate_le (by positivity) hle) gl hε

/-- **The threshold theorem for Hamiltonian noise and circuits over a finite gate set with raw magic
states that share registers** (Gottesman, Theorem 15.5 with Sections 13.3-13.5, 15.1.1 and
Theorem 15.1): the statement of `StabKit.threshold_hamiltonian_tower_gateSet` for the placements and
the threshold of `StabKit.threshold_hamiltonian_tower_shared_cliffordT`. -/
theorem threshold_hamiltonian_tower_shared_gateSet (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m a : ℕ}
    (hle : m * η ≤ shareThreshold S t a)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
      (b : (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.Rec)
      (Mh : HamNoise.HamModel (HamNoise.kitData
        (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) H n),
      Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {β : Type} (ρ : BathMixture H β),
        statDist (ρ.law fun h => outDistQ
          (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ.readR
            (Mh.evolution (tensV (HamNoise.kitInput
              (levSeq (towK hk t True) (L + 1) (towPlace (magicSpec gl r) L e)).circ b) h)))
          (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_hamiltonian_tower_shared_cliffordT hk hd ht hη0 hle gl
    (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he H _ _ _ n b Mh hM hη hm β ρ =>
    hgl _ (h L hL V e he H b Mh hM hη hm ρ)⟩

end Word

end StabKit

end HilbertMB
