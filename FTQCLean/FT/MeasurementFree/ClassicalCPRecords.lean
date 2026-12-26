/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.ClassicalRepetition
import FTQCLean.FT.MeasurementFree.ClassicalSupport

/-!
# Figures 15.4 and 15.5 and majority error correction under CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 15.3.1, pp. 287–289. `FTQCLean.FT.MeasurementFree.ClassicalRepetition` proves the
properties of the classical circuits of the section (the conversion of repeated syndrome
outcomes to a repetition code of Figure 15.4, the decoders of Figure 15.5 reading the outcome
bits through their own copies, majority error correction of the repetition code) in the model
where a faulty gate writes arbitrary values on its bits. Here the same circuits are quantum
circuits: the bits are qubits in an arbitrary state, entangled with each other and with a
system `E` (the quantum data they were copied from and the environment of the noise); a gate
at a position outside the fault path acts classically on the configurations, with any operator
on `E` for each configuration; a gate at a position of the fault path is an arbitrary operator
on its qubits and `E`.

Every Kraus operator of such a circuit is along the relation "the final configuration is the
result of a faulty run of the classical model from the initial configuration, with at most as
many faults as positions in the fault path" (`ClassicalFT.along_run`). So the statements of the
classical model hold operator by operator, for every input state: `consensus_cp` (Figure 15.4),
`decoder_cp` (Figure 15.5), `ec_cp` (majority error correction).

## Main definitions

* `ClassicalFT.StepRel`: the transitions of the gate at a position under a fault path.

## Main statements

* `ClassicalFT.exists_run_of_reach`, `ClassicalFT.along_run`.
* `ClassicalFT.consensus_cp`, `ClassicalFT.decoder_cp`, `ClassicalFT.ec_cp`.
-/

open Finset ClassicalCP

namespace ClassicalFT

/-- The register of Figures 15.4 and 15.5 is finite. -/
instance SynReg.instFintype (m s r : ℕ) : Fintype (SynReg m s r) :=
  Fintype.ofSurjective
    (fun x : Fin m ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin r) => match x with
      | .inl k => SynReg.meas k
      | .inr (.inl p) => SynReg.scr p.1 p.2
      | .inr (.inr p) => SynReg.syn p.1 p.2)
    (by
      rintro (k | ⟨j, k⟩ | ⟨j, q⟩)
      exacts [⟨.inl k, rfl⟩, ⟨.inr (.inl (j, k)), rfl⟩, ⟨.inr (.inr (j, q)), rfl⟩])

/-- The register of the repetition code is finite. -/
instance Reg.instFintype (B : Type) [Fintype B] [DecidableEq B] (n : ℕ) : Fintype (Reg B n) :=
  Fintype.ofSurjective
    (fun x : (B × Fin n) ⊕ (B × Fin n × Fin n) ⊕ (B × Fin n) => match x with
      | .inl p => Reg.data p.1 p.2
      | .inr (.inl p) => Reg.scr p.1 p.2.1 p.2.2
      | .inr (.inr p) => Reg.out p.1 p.2)
    (by
      rintro (⟨b, j⟩ | ⟨b, j, k⟩ | ⟨b, j⟩)
      exacts [⟨.inl (b, j), rfl⟩, ⟨.inr (.inl (b, j, k)), rfl⟩, ⟨.inr (.inr (b, j)), rfl⟩])

variable {ι E I : Type}

/-- **The transitions of the gate at a position under the fault path `Φ`**: the action of the
gate, or, at a position of `Φ`, any change of the bits of the gate. -/
def StepRel (Φ : Finset ℕ) (x : CGate ι × ℕ) (z z' : ι → ZMod 2) : Prop :=
  if x.2 ∈ Φ then ∀ i, i ∉ x.1.supp → z' i = z i else z' = x.1.act z

/-- A chain of transitions of the gates of a circuit at the positions `n, n + 1, …` is a faulty
run with at most as many faults as positions of `Φ` from `n` on. -/
theorem exists_run_of_reach_from [DecidableEq ι] (c : List (CGate ι)) (Φ : Finset ℕ) (n : ℕ)
    {z z' : ι → ZMod 2} (h : Reach (StepRel Φ) (c.zipIdx n) z z') :
    ∃ L : List (FStep ι), L.map Prod.fst = c ∧ nfaults L ≤ #(Φ.filter (n ≤ ·)) ∧
      run L z = z' := by
  induction c generalizing n z with
  | nil => exact ⟨[], rfl, Nat.zero_le _, h.symm⟩
  | cons g c ih =>
    obtain ⟨u, hu, hr⟩ := h
    obtain ⟨L, hL, hn, hrun⟩ := ih (n + 1) hr
    have hsub : Φ.filter (n + 1 ≤ ·) ⊆ Φ.filter (n ≤ ·) :=
      monotone_filter_right _ fun _ _ => Nat.le_of_succ_le
    unfold StepRel at hu
    split_ifs at hu with hΦ
    · refine ⟨(g, some u) :: L, by simp [hL], ?_, ?_⟩
      · have hlt : Φ.filter (n + 1 ≤ ·) ⊂ Φ.filter (n ≤ ·) :=
          ssubset_of_subset_of_ne hsub fun he => by
            have : n ∈ Φ.filter (n + 1 ≤ ·) := he ▸ mem_filter.mpr ⟨hΦ, le_rfl⟩
            exact absurd (mem_filter.mp this).2 (Nat.lt_irrefl n)
        rw [nfaults_cons]
        simpa using Nat.succ_le_of_lt (lt_of_le_of_lt hn (card_lt_card hlt))
      · rw [run_cons]
        convert hrun using 2
        funext i
        by_cases hi : i ∈ g.supp
        · simp [applyStep, CGate.faultAct, hi]
        · simp [applyStep, CGate.faultAct, hi, hu i hi]
    · refine ⟨(g, none) :: L, by simp [hL], ?_, ?_⟩
      · rw [nfaults_cons]
        simpa using hn.trans (card_le_card hsub)
      · rw [run_cons, applyStep_none, ← hu, hrun]

/-- **Chains of transitions are faulty runs**: a chain of transitions of the gates of a circuit
under the fault path `Φ` is a faulty run of the circuit with at most `#Φ` faults. -/
theorem exists_run_of_reach [DecidableEq ι] (c : List (CGate ι)) (Φ : Finset ℕ)
    {z z' : ι → ZMod 2} (h : Reach (StepRel Φ) c.zipIdx z z') :
    ∃ L : List (FStep ι), L.map Prod.fst = c ∧ nfaults L ≤ #Φ ∧ run L z = z' := by
  obtain ⟨L, hL, hn, hrun⟩ := exists_run_of_reach_from c Φ 0 h
  exact ⟨L, hL, hn.trans (card_filter_le _ _), hrun⟩

/-- **The Kraus operators of a circuit of classical gates with CP faults**: every product of
Kraus operators of the gates, those outside the fault path acting classically on the
configurations and those of the fault path arbitrary on their bits and on `E`, is along the
faulty runs of the classical model with at most `#Φ` faults. -/
theorem along_run [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (c : List (CGate ι)) (Φ : Finset ℕ) {op : CGate ι × ℕ → I → Op (ι → ZMod 2) E}
    (hop : ∀ x ∈ c.zipIdx, ∀ k, Along (StepRel Φ x) (op x k)) {K : Op (ι → ZMod 2) E}
    (hK : KProd op c.zipIdx K) :
    Along (fun z z' => ∃ L : List (FStep ι), L.map Prod.fst = c ∧ nfaults L ≤ #Φ ∧
      run L z = z') K :=
  (hK.along hop).mono fun _ _ h => exists_run_of_reach c Φ h

section Figures

variable {m s r : ℕ} [Fintype E] [DecidableEq E]

/-- **Figure 15.4 under CP faults** (Gottesman, Section 15.3.1, pp. 287–288). The consensus
syndrome `f` of the outcome bits is computed `s` times by bounded gates with CP faults on the
fault path `Φ`. For every Kraus operator of the circuit, every initial configuration `z` and
every final configuration `z'` of a nonzero block: if `f` does not change when at most `D`
outcome bits change and the outcome bits of `z` differ from `o` in at most `D - #Φ` places,
then all copies of the syndrome in `z'` are `f o` except at most `#Φ` of them. The outcome bits
may be in any superposition and entangled with the data. -/
theorem consensus_cp (f : (Fin m → ZMod 2) → Fin r → ZMod 2) (Φ : Finset ℕ)
    {op : CGate (SynReg m s r) × ℕ → I → Op (SynReg m s r → ZMod 2) E}
    (hop : ∀ x ∈ (consensusCircuit f).zipIdx, ∀ k, Along (StepRel Φ x) (op x k))
    {K : Op (SynReg m s r → ZMod 2) E} (hK : KProd op (consensusCircuit f).zipIdx K) :
    Along (fun z z' => ∀ (o : Fin m → ZMod 2) (D : ℕ),
      (∀ o' : Fin m → ZMod 2, #(univ.filter fun k => o' k ≠ o k) ≤ D → f o' = f o) →
      #(univ.filter fun k => z (.meas k) ≠ o k) + #Φ ≤ D →
      ∃ S : Finset (Fin s), #S ≤ #Φ ∧ ∀ j ∉ S, ∀ q, z' (.syn j q) = f o q) K := by
  refine (along_run _ Φ hop hK).mono ?_
  rintro z z' ⟨L, hL, hn, rfl⟩ o D hrob hD
  obtain ⟨S, hS, hS'⟩ := consensus_run f hL o hrob z (by omega)
  exact ⟨S, hS.trans hn, hS'⟩

/-- **Figure 15.5, classical part, under CP faults** (Gottesman, Section 15.3.1, pp. 288–289).
The decoders `f j` of the outcome bits are computed one after the other by bounded gates, each
reading the outcome bits through its own copies, with CP faults on the fault path `Φ`. For
every Kraus operator, every initial configuration `z` and every final configuration `z'` of a
nonzero block there are a set `U` of outcome bits and a set `J` of decoders, together no more
than `#Φ`, such that every decoder outside `J` has written `f j w` for a view `w` of the
outcome bits of `z` that is right outside `U`. -/
theorem decoder_cp (f : Fin s → (Fin m → ZMod 2) → Fin r → ZMod 2) (hr : 0 < r)
    (Φ : Finset ℕ) {op : CGate (SynReg m s r) × ℕ → I → Op (SynReg m s r → ZMod 2) E}
    (hop : ∀ x ∈ (decoderCircuit f).zipIdx, ∀ k, Along (StepRel Φ x) (op x k))
    {K : Op (SynReg m s r → ZMod 2) E} (hK : KProd op (decoderCircuit f).zipIdx K) :
    Along (fun z z' => ∃ U : Finset (Fin m), ∃ J : Finset (Fin s), #U + #J ≤ #Φ ∧
      ∀ j ∉ J, ∃ w : Fin m → ZMod 2, (∀ k ∉ U, w k = z (.meas k)) ∧
        ∀ q, z' (.syn j q) = f j w q) K := by
  refine (along_run _ Φ hop hK).mono ?_
  rintro z z' ⟨L, hL, hn, rfl⟩
  obtain ⟨U, J, hUJ, h⟩ := decoder_view f hr hL z
  exact ⟨U, J, hUJ.trans hn, h⟩

end Figures

/-- **Majority error correction of the repetition code under CP faults** (Gottesman,
Section 15.3.1, p. 287). For every Kraus operator of the error correction of all blocks with CP
faults on the fault path `Φ`, every initial configuration `z` and every final configuration
`z'` of a nonzero block: if every block of `z` has at most `e` copies differing from `v` and
`2 (e + #Φ) < n`, then in `z'` all copies of all blocks hold `v` except for a set of at most
`#Φ` copies. -/
theorem ec_cp {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} [Fintype E] [DecidableEq E]
    (Φ : Finset ℕ) {op : CGate (Reg B n) × ℕ → I → Op (Reg B n → ZMod 2) E}
    (hop : ∀ x ∈ (ec : List (CGate (Reg B n))).zipIdx, ∀ k, Along (StepRel Φ x) (op x k))
    {K : Op (Reg B n → ZMod 2) E} (hK : KProd op (ec : List (CGate (Reg B n))).zipIdx K) :
    Along (fun z z' => ∀ v : B → ZMod 2,
      (∀ b, 2 * (#(univ.filter fun j => z (.data b j) ≠ v b) + #Φ) < n) →
      ∃ S : Finset (Fin n), #S ≤ #Φ ∧ ∀ b, ∀ j ∉ S, z' (.data b j) = v b) K := by
  refine (along_run _ Φ hop hK).mono ?_
  rintro z z' ⟨L, hL, hn, rfl⟩ v hz
  obtain ⟨S, hS, hS'⟩ := ec_run hL v z fun b => by have := hz b; omega
  exact ⟨S, hS.trans hn, hS'⟩

end ClassicalFT
