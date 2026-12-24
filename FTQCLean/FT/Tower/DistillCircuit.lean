/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicTower
import FTQCLean.Codes.Quantum.DistillationCorrect

/-!
# The 15-to-1 distillation-by-correction gadget as a concrete circuit with feed-forward

This file turns `DistillCorrect` (deterministic 15-to-1 distillation by correction, a Hilbert-space
Kraus family) into a concrete circuit of the Clifford tower class (`STower.Circuit`,
`MTower.FCircuit`): physical preparations, Hadamard gates, `CNOT`s, `Z` measurements, and phase
gates `S`, `S†` chosen on the record (Gottesman, Sections 13.2–13.4). It computes the Kraus
operator of every branch exactly, and proves at the level of the circuit that the gadget outputs
exactly the magic state `|T⟩` when one of its 15 input magic states is arbitrarily bad and its
teleportation correction is chosen on an arbitrary (possibly flipped) record bit.

## The circuit

The qubits (`DQ R`) are the 15 qubits of the code block of the `[[15, 1, 3]]` code, the 15
magic-state inputs, a five-qubit information register (`info 0` is the output, `info (k+1)`
carries the syndrome bit `k`) and an environment `R`. The magic qubits are never prepared: they
are inputs (prepared by an earlier part of a circuit, possibly badly). The program (`prog`, twelve
stages `st0`–`st11`) is:

0–2. prepare the code block and the information register in `|0⟩`, Hadamard gates on the
  information register;
3. the encoder: `CNOT`s from the information qubit `i` to the code qubits `p` with `gen i p`
  (the rows of `1` and of the Hamming matrix), giving `∑_v |v⟩|c(v)⟩`;
4–6. compressed gate teleportation of `T^{⊗ 15}`: transversal `CNOT` from the code block into
  the magic states, `Z` measurement of the magic states (record `b`), and the phase gate `S` on
  the code qubit `p` when the record of `p` is `1` (a feed-forward flag, `phF`);
7. the transversal `S†`;
8–10. the decoder (the encoder again), Hadamard gates and `Z` measurements on the syndrome qubits
  (the measurement of the four `X`-stabilizer generators, record `s`);
11. the Pauli correction: `Z = S²` on the output when `s ≠ 0` (`zeta`). On the logical qubit the
  correction `Z_{corr s}` of `DistillCorrect.kraus` is the logical `Z^{[s ≠ 0]}`.

## Main results

* `gadget_apply` (**the Kraus operator of every branch on every basis state**): for Pauli-free
  faults (arbitrary record flips allowed), every branch `m` and gates chosen on any record `r`,
  the amplitude of the basis state `σ` in `K_m ψ` is `0` unless the magic states are on `b`, the
  code block on `0` and the syndrome qubits on `s`, and is then an explicit sum over the
  `X`-stabilizer part of the codewords of the output bit.
* `kr_prog_mulVec` (**the gadget is Protocol 13.2 with correction**): that amplitude is, up to a
  phase, the amplitude of the output of `DistillCorrect.kraus b s`, the Kraus operator of the
  protocol, on the state of the magic qubits (`corrInput_of_rec`; a wrong teleportation record is a
  phase error on its magic state, `corrInput`). `kr_prog_output`: when the protocol outputs `|T⟩`,
  so does the gadget.
* `gadget_output_T` (**correctness at `t = 1`, circuit level**): if the 15 input magic states are
  `T^{⊗ 15} χ` with `χ` depending on the magic register only through one magic state `j` (an
  arbitrary bad magic state, arbitrarily entangled with the rest), the teleportation corrections
  of the other 14 are chosen on their true records and the final correction on the true event
  `s ≠ 0`, then for every branch the output qubit is exactly `|T⟩` in a product with the rest:
  `K_m ψ (σ, 1) ⟨0|T⟩ = K_m ψ (σ, 0) ⟨1|T⟩`. This is the circuit form of
  `DistillCorrect.sum_ketBra_kraus_of_local` (one bad magic state) and of
  `DistillCorrect.krausFlip_mulVec_of_local` (one flipped teleportation record) at once.
* `gadget_perfect_ne_zero`: on perfect magic states the gadget does not vanish (non-vacuity).
* `circ`, `causal_circ`, `fcirc`, `krausOf_fcirc`: the gadget is an `MTower.FCircuit` with causal
  feed-forward (the correction of the magic state `p` reads its measurement, the output
  correction reads the syndrome), whose reflagged Kraus operators are those computed here.

Generic tools: `skprod_layerE` (a layer of single-qubit locations acts by a product kernel),
`skprod_cnots` (a layer of `CNOT`s whose controls are not targets shifts the basis states),
`layer_prep`, `layer_diag`.

## Restrictions

* The faults inside the gadget are Pauli-free here (`NoPauli`): record flips anywhere, no Pauli
  errors on the qubits. A Pauli fault inside the gadget (as opposed to a bad magic input or a
  flipped record) is not treated in this file.
* The statement is per branch and per basis state of the other qubits (exact proportionality to
  `|T⟩`); the Born-level statement summed over records is not derived here.
* The gadget is not yet inserted into the concatenated tower (`MTower.ilevel`): the level
  reduction with magic states prepared inside the tower is not proved.
-/

open Matrix Finset

namespace DistillCircuit

open CSSTower HTower STower ATower MTower

/-! ### Programs as products of Kraus operators -/

section Generic

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem foldl_kmul (k : L × Op Q → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × Op Q))
    (M : Matrix (Q → F2) (Q → F2) ℂ) :
    P.foldl (fun M x => k x * M) M = P.foldl (fun M x => k x * M) 1 * M := by
  induction P generalizing M with
  | nil => simp
  | cons y P ih =>
    simp only [List.foldl_cons]
    rw [ih (k y * M), ih (k y * 1), Matrix.mul_one, Matrix.mul_assoc]

variable (β had ph dg : L → Bool) (F : L → Fault)

theorem skprod_cons (x : L × Op Q) (P : List (L × Op Q)) (m : L → Bool) :
    skprod β had ph dg F (x :: P) m =
      skprod β had ph dg F P m *
        skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) := by
  unfold skprod
  rw [List.foldl_cons, foldl_kmul (fun x => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2
    (F x.1) (m x.1)), Matrix.mul_one]

theorem skprod_append (P P' : List (L × Op Q)) (m : L → Bool) :
    skprod β had ph dg F (P ++ P') m = skprod β had ph dg F P' m * skprod β had ph dg F P m := by
  unfold skprod
  rw [List.foldl_append, foldl_kmul (fun x => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2
    (F x.1) (m x.1))]

theorem skprod_nil (m : L → Bool) : skprod β had ph dg F ([] : List (L × Op Q)) m = 1 := rfl

/-- A program containing a location with the Kraus operator `0` on the branch has the Kraus
operator `0`. -/
theorem skprod_eq_zero_of_mem {P : List (L × Op Q)} {x : L × Op Q} (hx : x ∈ P) (m : L → Bool)
    (h0 : skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) = 0) :
    skprod β had ph dg F P m = 0 := by
  obtain ⟨P1, P2, rfl⟩ := List.append_of_mem hx
  rw [skprod_append, skprod_cons, h0]
  simp

theorem skprod_cons_mulVec (x : L × Op Q) (P : List (L × Op Q)) (m : L → Bool)
    (v : (Q → F2) → ℂ) :
    skprod β had ph dg F (x :: P) m *ᵥ v = skprod β had ph dg F P m *ᵥ
      (skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) *ᵥ v) := by
  rw [skprod_cons, Matrix.mulVec_mulVec]

theorem skprod_append_mulVec (P P' : List (L × Op Q)) (m : L → Bool) (v : (Q → F2) → ℂ) :
    skprod β had ph dg F (P ++ P') m *ᵥ v =
      skprod β had ph dg F P' m *ᵥ (skprod β had ph dg F P m *ᵥ v) := by
  rw [skprod_append, Matrix.mulVec_mulVec]

end Generic

/-! ### Locations acting on one qubit -/

section OneQubit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A fault with no Pauli part**: it may flip the recorded bit, nothing else. -/
def NoPauli (f : Fault) : Prop := f.1.1 = (false, false) ∧ f.2.1 = (false, false)

theorem noPauli_zero : NoPauli (0 : Fault) := ⟨rfl, rfl⟩

theorem pmat_fault_noPauli (op : Op Q) {f : Fault} (hf : NoPauli f) :
    pmat (toF (faultX op f)) (toF (faultZ op f)) = 1 := by
  obtain ⟨⟨⟨x1, x2⟩, rx⟩, ⟨⟨z1, z2⟩, rz⟩⟩ := f
  obtain ⟨h1, h2⟩ := hf
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  have h0 : ∀ q : Q, Pi.single q false = (0 : Q → Bool) := fun q => Pi.single_zero q
  have ht : toF (0 : Q → Bool) = 0 := rfl
  cases op <;> simp only [faultX, faultZ, h0, add_zero, ht] <;> exact map_one _

/-- **A matrix acting on the qubit `q` by the kernel `k`**:
`(K v) s = ∑ₐ k (s q) a v(s[q ↦ a])`. -/
def ActsBy (K : Matrix (Q → F2) (Q → F2) ℂ) (q : Q) (k : F2 → F2 → ℂ) : Prop :=
  ∀ v s, (K *ᵥ v) s = ∑ a, k (s q) a * v (Function.update s q a)

theorem onSite_mulVec_apply (q : Q) (K : Matrix F2 F2 ℂ) (v : (Q → F2) → ℂ) (s : Q → F2) :
    (Qubit.onSite q K *ᵥ v) s = ∑ a, K (s q) a * v (Function.update s q a) := by
  have hK : ∀ u, Qubit.onSite q K s u =
      ∑ a, if u = Function.update s q a then K (s q) a else 0 := by
    intro u
    rw [Qubit.onSite_apply]
    rw [Finset.sum_eq_single (u q)]
    · have hiff : (∀ i, ¬ i = q → s i = u i) ↔ u = Function.update s q (u q) := by
        constructor
        · intro h
          funext i
          by_cases hi : i = q
          · subst hi; simp
          · simp [hi, h i hi]
        · intro h i hi
          rw [h]
          simp [hi]
      split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hiff.1 h1) h2 |
        exact absurd (hiff.2 h2) h1
    · intro a _ ha
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd (by simp) ha
    · simp
  simp only [Matrix.mulVec, dotProduct, hK, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem actsBy_onSite (q : Q) (K : Matrix F2 F2 ℂ) :
    ActsBy (Qubit.onSite q K) q fun x a => K x a :=
  onSite_mulVec_apply q K

theorem actsBy_zero (q : Q) : ActsBy (0 : Matrix (Q → F2) (Q → F2) ℂ) q fun _ _ => 0 := by
  intro v s
  simp

theorem actsBy_one (q : Q) :
    ActsBy (1 : Matrix (Q → F2) (Q → F2) ℂ) q fun x a => if a = x then 1 else 0 := by
  intro v s
  simp

theorem actsBy_measZ (q : Q) (b : F2) :
    ActsBy (Pauli.measProj (Pauli.Z q) b) q fun x a => if a = x ∧ x = b then 1 else 0 := by
  intro v s
  rw [GateTeleportation.measProj_Z_eq_diagonal, Matrix.mulVec_diagonal]
  simp only [ite_and]
  rw [Finset.sum_eq_single (s q)]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem actsBy_prepZ (q : Q) (c : Bool) :
    ActsBy (pmat (toF (Pi.single q c)) 0 * Pauli.measProj (Pauli.Z q) (bf c)) q
      fun x a => if x = 0 ∧ a = bf c then 1 else 0 := by
  intro v s
  have hp : ∀ w : (Q → F2) → ℂ, (pmat (toF (Pi.single q c)) 0 *ᵥ w) s =
      w (s + toF (Pi.single q c)) := by
    intro w
    simp only [Matrix.mulVec, dotProduct, pmat_apply]
    rw [Finset.sum_eq_single (s + toF (Pi.single q c))]
    · have h1 : s = s + toF (Pi.single q c) + toF (Pi.single q c) := by
        rw [add_assoc, F2.vec_add_self, add_zero]
      split_ifs
      simp [sg]
    · intro u _ hu
      have h1 : ¬ s = u + toF (Pi.single q c) := fun h => hu (by
        rw [h, add_assoc, F2.vec_add_self, add_zero])
      simp [h1]
    · simp
  rw [← Matrix.mulVec_mulVec, hp, GateTeleportation.measProj_Z_eq_diagonal,
    Matrix.mulVec_diagonal]
  have he : toF (Pi.single q c) = Pi.single q (bf c) := by
    funext i
    by_cases hi : i = q
    · subst hi; simp [toF]
    · simp [toF, hi, bf]
  rw [he]
  simp only [Pi.add_apply, Pi.single_eq_same, ite_and]
  rw [Finset.sum_eq_single (bf c)]
  · by_cases hs : s q = 0
    · have hu : s + Pi.single q (bf c) = Function.update s q (bf c) := by
        funext i
        by_cases hi : i = q
        · subst hi; simp [hs]
        · simp [hi]
      simp [hs, hu]
    · have : ¬ s q + bf c = bf c := fun h => hs (by simpa using h)
      simp [hs, this]
  · intro a _ ha
    simp [ha]
  · simp

/-- The single-qubit phase gate `S` (`d = false`) or `S†` (`d = true`). -/
noncomputable def sg1 (d : Bool) : Matrix F2 F2 ℂ :=
  if d then (Qubit.rot (Real.pi / 4))ᴴ else Qubit.rot (Real.pi / 4)

theorem sgate_eq_onSite (d : Bool) (q : Q) : sgate d q = Qubit.onSite q (sg1 d) := by
  cases d
  · rfl
  · simp [sgate, sg1, Clifford.phaseGate, Clifford.rot, Qubit.onSite_conjTranspose]

theorem sg1_offDiag (d : Bool) {x a : F2} (h : a ≠ x) : sg1 d x a = 0 := by
  cases d <;> simp [sg1, Qubit.rot, Matrix.diagonal_apply_ne _ (Ne.symm h),
    Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h]

/-- The phase of `S` or `S†` on the basis state `x`. -/
noncomputable def sph (d : Bool) (x : F2) : ℂ := sg1 d x x

theorem actsBy_sgate (d : Bool) (q : Q) :
    ActsBy (sgate d q) q fun x a => if a = x then sph d x else 0 := by
  intro v s
  rw [sgate_eq_onSite, onSite_mulVec_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = s q
  · subst h; simp [sph]
  · simp [sg1_offDiag d h, h]

theorem actsBy_hadamard (q : Q) :
    ActsBy (Clifford.hadamard q) q fun x a => Qubit.hadamard x a :=
  onSite_mulVec_apply q _

theorem actsBy_ite {K : Matrix (Q → F2) (Q → F2) ℂ} {q : Q} {k : F2 → F2 → ℂ} (h : ActsBy K q k)
    (m : Bool) :
    ActsBy (if m then 0 else K) q fun x a => if m then 0 else k x a := by
  cases m
  · simpa using h
  · simpa using actsBy_zero q

variable {β h p d : Bool} {f : Fault}

theorem skraus_wait_ph (hf : NoPauli f) (q : Q) (m : Bool) :
    skraus β h true d (.wait q) f m = if m then 0 else sgate d q := by
  simp [skraus, pmat_fault_noPauli _ hf]

theorem skraus_wait_had (hf : NoPauli f) (q : Q) (m : Bool) :
    skraus β true false d (.wait q) f m = if m then 0 else Clifford.hadamard q := by
  simp [skraus, hkraus, baseH, pmat_fault_noPauli _ hf]

theorem skraus_wait_plain (hf : NoPauli f) (q : Q) (m : Bool) :
    skraus β false false d (.wait q) f m = if m then 0 else 1 := by
  simp [skraus, hkraus, baseH, baseKraus, pmat_fault_noPauli _ hf]

theorem skraus_cnot (hf : NoPauli f) (a c : Q) (hac : a ≠ c) (m : Bool) :
    skraus false h p d (.cnot a c hac) f m = if m then 0 else Clifford.cnot a c := by
  simp [skraus, hkraus, baseH, baseKraus, pmat_fault_noPauli _ hf]

theorem skraus_measZ (hf : NoPauli f) (q : Q) (m : Bool) :
    skraus false h p d (.meas q) f m = Pauli.measProj (Pauli.Z q) (bf m) := by
  simp [skraus, hkraus, baseH, baseKraus, pmat_fault_noPauli _ hf]

theorem skraus_prepZ (hf : NoPauli f) (q : Q) (m : Bool) :
    skraus false h p d (.prep q) f m =
      pmat (toF (Pi.single q m)) 0 * Pauli.measProj (Pauli.Z q) (bf m) := by
  simp [skraus, hkraus, baseH, baseKraus, pmat_fault_noPauli _ hf]

end OneQubit

/-! ### Layers of single-qubit locations -/

section Layers

variable {Q L : Type} [DecidableEq Q]

theorem extend_cons {n : ℕ} {g : Fin (n + 1) → Q} (hg : Function.Injective g) (a : F2)
    (t : Fin n → F2) (s : Q → F2) :
    Function.update (Function.extend (g ∘ Fin.succ) t s) (g 0) a =
      Function.extend g (Fin.cons a t) s := by
  have hgs : Function.Injective (g ∘ Fin.succ) := hg.comp (Fin.succ_injective n)
  funext q
  by_cases h0 : q = g 0
  · subst h0
    rw [Function.update_self, hg.extend_apply]
    rfl
  · rw [Function.update_of_ne h0]
    by_cases hr : ∃ i, (g ∘ Fin.succ) i = q
    · obtain ⟨i, rfl⟩ := hr
      rw [hgs.extend_apply, Function.comp_apply, hg.extend_apply]
      simp
    · have hr' : ¬ ∃ i, g i = q := by
        rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0 rfl
        · exact hr ⟨j, rfl⟩
      rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

variable [Fintype Q]

/-- **A layer of single-qubit locations on distinct qubits**: if the location `i` acts on the
qubit `g i` by the kernel `k i`, the layer acts by the product kernel. -/
theorem skprod_layer {n : ℕ} (β had ph dg : L → Bool) (F : L → Fault) (m : L → Bool)
    (lab : Fin n → L) (op : Fin n → Op Q) (g : Fin n → Q) (hg : Function.Injective g)
    (k : Fin n → F2 → F2 → ℂ)
    (hk : ∀ i, ActsBy (skraus (β (lab i)) (had (lab i)) (ph (lab i)) (dg (lab i)) (op i)
      (F (lab i)) (m (lab i))) (g i) (k i))
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (skprod β had ph dg F ((List.finRange n).map fun i => (lab i, op i)) m *ᵥ v) s =
      ∑ t : Fin n → F2, (∏ i, k i (s (g i)) (t i)) * v (Function.extend g t s) := by
  induction n generalizing v s with
  | zero =>
    rw [List.finRange_zero, List.map_nil, skprod_nil, Matrix.one_mulVec, Finset.univ_unique,
      Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1
    funext q
    exact (Function.extend_apply' _ _ _ (by rintro ⟨i, _⟩; exact i.elim0)).symm
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, skprod_cons_mulVec]
    have e : ((fun i => (lab i, op i)) ∘ Fin.succ) =
        fun i : Fin n => ((lab ∘ Fin.succ) i, (op ∘ Fin.succ) i) := rfl
    rw [e]
    have hgs : Function.Injective (g ∘ Fin.succ) := hg.comp (Fin.succ_injective n)
    rw [ih (lab ∘ Fin.succ) (op ∘ Fin.succ) (g ∘ Fin.succ) hgs (k ∘ Fin.succ)
      (fun i => hk i.succ)]
    have hk0 := hk 0
    unfold ActsBy at hk0
    simp_rw [hk0]
    have h0 : ∀ t : Fin n → F2, Function.extend (g ∘ Fin.succ) t s (g 0) = s (g 0) := by
      intro t
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i (hg hi)
    simp_rw [h0, extend_cons hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← (Fin.consEquiv fun _ => F2).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Function.comp_apply]
    ring

omit [Fintype Q] [DecidableEq Q] in
theorem extend_comp_equiv {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) {g : ι → Q}
    (hg : Function.Injective g) (y : ι → F2) (s : Q → F2) :
    Function.extend (g ∘ e) (y ∘ e) s = Function.extend g y s := by
  funext q
  by_cases h : ∃ j, g j = q
  · obtain ⟨j, rfl⟩ := h
    rw [hg.extend_apply, show g j = (g ∘ e) (e.symm j) by simp,
      (hg.comp e.injective).extend_apply]
    simp
  · have h' : ¬ ∃ i, (g ∘ e) i = q := fun ⟨i, hi⟩ => h ⟨e i, hi⟩
    rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h']

/-- A layer of locations indexed by a finite type, listed along the enumeration `e`. -/
def layerL {n : ℕ} {ι : Type*} (e : Fin n ≃ ι) (lab : ι → L) (op : ι → Op Q) : List (L × Op Q) :=
  (List.finRange n).map fun i => (lab (e i), op (e i))

/-- **A layer of single-qubit locations, indexed by a finite type**: `skprod_layer` along an
enumeration `e` of the index type. -/
theorem skprod_layerE {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin n ≃ ι)
    (β had ph dg : L → Bool) (F : L → Fault) (m : L → Bool) (lab : ι → L) (op : ι → Op Q)
    (g : ι → Q) (hg : Function.Injective g) (k : ι → F2 → F2 → ℂ)
    (hk : ∀ j, ActsBy (skraus (β (lab j)) (had (lab j)) (ph (lab j)) (dg (lab j)) (op j)
      (F (lab j)) (m (lab j))) (g j) (k j))
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (skprod β had ph dg F (layerL e lab op) m *ᵥ v) s =
      ∑ y : ι → F2, (∏ j, k j (s (g j)) (y j)) * v (Function.extend g y s) := by
  rw [layerL, show ((List.finRange n).map fun i => (lab (e i), op (e i))) =
      (List.finRange n).map fun i => ((lab ∘ e) i, (op ∘ e) i) from rfl,
    skprod_layer β had ph dg F m (lab ∘ e) (op ∘ e) (g ∘ e) (hg.comp e.injective) (k ∘ e)
      (fun i => hk (e i))]
  rw [← (e.arrowCongr (Equiv.refl F2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : (e.arrowCongr (Equiv.refl F2)).symm y = y ∘ e := by
    funext i; simp
  rw [hy, extend_comp_equiv e hg]
  congr 1
  exact Fintype.prod_equiv e _ _ fun i => rfl

omit [Fintype Q] [DecidableEq Q] in
theorem extend_self {ι : Type*} {g : ι → Q} (hg : Function.Injective g) (s : Q → F2) :
    Function.extend g (fun i => s (g i)) s = s := by
  funext q
  by_cases h : ∃ i, g i = q
  · obtain ⟨i, rfl⟩ := h
    rw [hg.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]

omit [Fintype Q] [DecidableEq Q] in
/-- A layer of diagonal locations multiplies by the product of their phases. -/
theorem layer_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → Q} (hg : Function.Injective g)
    (δ : ι → F2 → ℂ)
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    ∑ t : ι → F2, (∏ i, (if t i = s (g i) then δ i (s (g i)) else 0)) *
      v (Function.extend g t s) = (∏ i, δ i (s (g i))) * v s := by
  rw [Finset.sum_eq_single (fun i => s (g i))]
  · simp only [↓reduceIte, extend_self hg]
  · intro t _ ht
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ s (g i) := by
      by_contra hc
      push Not at hc
      exact ht (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · simp

omit [Fintype Q] [DecidableEq Q] in
/-- A layer of preparations of `|0⟩`, on the branch `c`, resets the qubits. -/
theorem layer_prep {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → Q}
    (c : ι → F2) (v : (Q → F2) → ℂ) (s : Q → F2) :
    ∑ t : ι → F2, (∏ i, (if s (g i) = 0 ∧ t i = c i then (1 : ℂ) else 0)) *
      v (Function.extend g t s) =
        if ∀ i, s (g i) = 0 then v (Function.extend g c s) else 0 := by
  rw [Finset.sum_eq_single c]
  · split_ifs with h
    · simp [h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · intro t _ ht
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ c i := by
      by_contra hc
      push Not at hc
      exact ht (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · simp

end Layers

/-! ### Layers of `CNOT`s -/

section Cnots

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The change of a basis state by a location acting as a `CNOT`: the control bit is added to
the target; `0` for the other locations. -/
def cshift : Op Q → (Q → F2) → (Q → F2)
  | .cnot a c _, s => Pi.single c (s a)
  | _, _ => 0

/-- The total change of a basis state by a list of `CNOT`s whose controls are not targets. -/
def cshiftL (P : List (L × Op Q)) (s : Q → F2) : Q → F2 := (P.map fun x => cshift x.2 s).sum

omit [Fintype Q] in
theorem cshiftL_cons (x : L × Op Q) (P : List (L × Op Q)) (s : Q → F2) :
    cshiftL (x :: P) s = cshift x.2 s + cshiftL P s := by
  simp [cshiftL]

/-- The targets of a list of `CNOT`s are not controls of its `CNOT`s. -/
def CtrlOK (P : List (L × Op Q)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ s u : Q → F2, cshift x.2 (s + cshift y.2 u) = cshift x.2 s

omit [Fintype Q] in
omit [Fintype Q] in
theorem cshiftL_append (P P' : List (L × Op Q)) (s : Q → F2) :
    cshiftL (P ++ P') s = cshiftL P s + cshiftL P' s := by
  simp [cshiftL]

omit [Fintype Q] in
theorem cshiftL_flatMap {α : Type*} (l : List α) (f : α → List (L × Op Q)) (s : Q → F2) :
    cshiftL (l.flatMap f) s = (l.map fun a => cshiftL (f a) s).sum := by
  induction l with
  | nil => simp [cshiftL]
  | cons a l ih => rw [List.flatMap_cons, cshiftL_append, ih, List.map_cons, List.sum_cons]

omit [Fintype Q] in
theorem cshiftL_finRange {n : ℕ} (h : Fin n → L × Op Q) (s : Q → F2) :
    cshiftL ((List.finRange n).map h) s = ∑ i, cshift (h i).2 s := by
  rw [cshiftL, List.map_map, Fin.sum_univ_def]
  rfl

omit [Fintype Q] in
theorem cshift_add_cshiftL {P P' : List (L × Op Q)} (h : ∀ x ∈ P, ∀ y ∈ P', ∀ s u : Q → F2,
    cshift x.2 (s + cshift y.2 u) = cshift x.2 s) (x : L × Op Q) (hx : x ∈ P) (s u : Q → F2) :
    cshift x.2 (s + cshiftL P' u) = cshift x.2 s := by
  induction P' generalizing s with
  | nil => simp [cshiftL]
  | cons y P' ih =>
    rw [cshiftL_cons, add_comm (cshift y.2 u), ← add_assoc,
      h x hx y List.mem_cons_self, ih (fun x hx y hy => h x hx y (List.mem_cons_of_mem _ hy))]

theorem actsBy_cnot_shift {a c : Q} (hac : a ≠ c) (v : (Q → F2) → ℂ) (s : Q → F2) :
    (Clifford.cnot a c *ᵥ v) s = v (s + cshift (.cnot a c hac) s) := by
  rw [GateTeleportation.cnot_mulVec_apply hac]
  congr 1
  funext i
  by_cases hi : i = c
  · subst hi; simp [cshift, add_comm]
  · simp [cshift, hi]

/-- **A layer of `CNOT`s whose controls are not targets** acts on basis states by adding the
control bits to the targets. -/
theorem skprod_cnots (β had ph dg : L → Bool) (F : L → Fault) (m : L → Bool)
    (P : List (L × Op Q))
    (hloc : ∀ x ∈ P, β x.1 = false ∧ had x.1 = false ∧ ph x.1 = false ∧ m x.1 = false ∧
      NoPauli (F x.1) ∧ ((∃ a c h, x.2 = .cnot a c h) ∨ ∃ q, x.2 = .wait q))
    (hP : CtrlOK P) (v : (Q → F2) → ℂ) (s : Q → F2) :
    (skprod β had ph dg F P m *ᵥ v) s = v (s + cshiftL P s) := by
  induction P generalizing v s with
  | nil => simp [skprod_nil, cshiftL]
  | cons x P ih =>
    rw [skprod_cons_mulVec, ih (fun y hy => hloc y (List.mem_cons_of_mem _ hy))
      (fun y hy z hz => hP y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))]
    obtain ⟨hb, hh, hp, hm, hf, hop⟩ := hloc x List.mem_cons_self
    have hx : cshift x.2 (s + cshiftL P s) = cshift x.2 s :=
      cshift_add_cshiftL (P := [x]) (fun x' hx' y hy => by
        rw [List.mem_singleton.mp hx']
        exact hP x List.mem_cons_self y (List.mem_cons_of_mem _ hy)) x
        List.mem_cons_self s s
    rcases hop with ⟨a, c, hac, he⟩ | ⟨q, he⟩
    · rw [hb, hh, hp, hm, he, skraus_cnot hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [actsBy_cnot_shift hac, ← he, hx, cshiftL_cons]
      congr 1
      abel
    · rw [hb, hh, hp, hm, he, skraus_wait_plain hf]
      simp [cshiftL_cons, he, cshift]

end Cnots

/-! ### The gadget -/

open DistillCorrect QRM15 DistillationHilbert GateTeleportation MagicTwirl

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- **The qubits of the distillation gadget**, next to an environment `R`: the fifteen qubits of
the code block of the `[[15, 1, 3]]` code (`code p`), the fifteen magic states (`mag p`), the
five qubits of the information register (`info 0` is the logical qubit, which carries the
output; `info (k + 1)` carries the syndrome bit `k`), and the qubits of the environment. -/
inductive DQ (R : Type) where
  | code (p : Q15)
  | mag (p : Q15)
  | info (i : Fin 5)
  | env (r : R)
  deriving DecidableEq, Fintype

/-- **The locations of the gadget**, stage by stage. -/
inductive DL where
  | prepC (p : Q15)
  | prepI (i : Fin 5)
  | hadI (i : Fin 5)
  | fan (i : Fin 5) (p : Q15)
  | tel (p : Q15)
  | mz (p : Q15)
  | sc (p : Q15)
  | sd (p : Q15)
  | unfan (i : Fin 5) (p : Q15)
  | hadT (k : Fin 4)
  | ms (k : Fin 4)
  | zc (k : Fin 2)
  deriving DecidableEq, Fintype

/-- **The generator matrix of the code `C_X + ⟨1⟩` of the logical `X̄`-cosets**: the row `0`
is the all-ones word (the logical `X̄`), the row `k + 1` is the row `k` of the Hamming matrix
(an `X`-stabilizer generator). -/
def gen (i : Fin 5) (p : Q15) : Bool := Fin.cases true (fun k => decide (p.val k = 1)) i

/-- **The codeword of the information word `v`**: `v₀ 1 + ∑ₖ vₖ₊₁ hₖ`, the sum of the rows of
`gen` selected by `v`. -/
def cw (v : Fin 5 → F2) : Q15 → F2 := fun p => ∑ i, if gen i p then v i else 0

/-- The enumeration `pt` of the qubits of the code block. -/
noncomputable def ptE : Fin 15 ≃ Q15 := Equiv.ofBijective pt pt_bijective

theorem sum_pt {M : Type*} [AddCommMonoid M] (f : Q15 → M) : ∑ k : Fin 15, f (ptE k) = ∑ p, f p :=
  ptE.sum_comp f

variable {R : Type}

/-- The location of the encoder joining the information qubit `i` to the code qubit `p`: a
`CNOT` if `gen i p`, a wait otherwise. -/
def fanOp (i : Fin 5) (p : Q15) : Op (DQ R) :=
  if gen i p then .cnot (.info i) (.code p) (by simp) else .wait (.code p)

/-- The fan-out stages 3 and 8 with the labels `lab`. -/
noncomputable def fanL (lab : Fin 5 → Q15 → DL) : List (DL × Op (DQ R)) :=
  (List.finRange 5).flatMap fun i => (List.finRange 15).map fun k =>
    (lab i (ptE k), fanOp i (ptE k))

/-- Stage 0: prepare the code qubits in `|0⟩`. -/
noncomputable def st0 : List (DL × Op (DQ R)) := layerL ptE DL.prepC fun p => .prep (.code p)

/-- Stage 1: prepare the information qubits in `|0⟩`. -/
def st1 : List (DL × Op (DQ R)) := layerL (Equiv.refl _) DL.prepI fun i => .prep (.info i)

/-- Stage 2: Hadamard gates on the information qubits. -/
def st2 : List (DL × Op (DQ R)) := layerL (Equiv.refl _) DL.hadI fun i => .wait (.info i)

/-- Stage 3: the encoder, `CNOT`s from the information qubits to the code qubits. -/
noncomputable def st3 : List (DL × Op (DQ R)) := fanL DL.fan

/-- Stage 4: the teleportation `CNOT`s from the code qubits into the magic states. -/
noncomputable def st4 : List (DL × Op (DQ R)) :=
  layerL ptE DL.tel fun p => .cnot (.code p) (.mag p) (by simp)

/-- Stage 5: the `Z` measurements of the magic states (the record `b`). -/
noncomputable def st5 : List (DL × Op (DQ R)) := layerL ptE DL.mz fun p => .meas (.mag p)

/-- Stage 6: the teleportation corrections, `S` on the code qubit `p` when `b p = 1`. -/
noncomputable def st6 : List (DL × Op (DQ R)) := layerL ptE DL.sc fun p => .wait (.code p)

/-- Stage 7: the transversal `S†`. -/
noncomputable def st7 : List (DL × Op (DQ R)) := layerL ptE DL.sd fun p => .wait (.code p)

/-- Stage 8: the decoder, the encoder run again. -/
noncomputable def st8 : List (DL × Op (DQ R)) := fanL DL.unfan

/-- Stage 9: Hadamard gates on the syndrome qubits. -/
def st9 : List (DL × Op (DQ R)) := layerL (Equiv.refl _) DL.hadT fun k => .wait (.info k.succ)

/-- Stage 10: the `Z` measurements of the syndrome qubits (the syndrome `s`). -/
def st10 : List (DL × Op (DQ R)) := layerL (Equiv.refl _) DL.ms fun k => .meas (.info k.succ)

/-- Stage 11: the correction `Z = S²` on the logical qubit, chosen by the syndrome. -/
def st11 : List (DL × Op (DQ R)) :=
  (List.finRange 2).map fun k => (.zc k, .wait (.info 0))

/-- The stages of the gadget. -/
noncomputable def stage : Fin 12 → List (DL × Op (DQ R)) :=
  ![st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]

/-- **The program of the gadget.** -/
noncomputable def prog : List (DL × Op (DQ R)) :=
  st0 ++ st1 ++ st2 ++ st3 ++ st4 ++ st5 ++ st6 ++ st7 ++ st8 ++ st9 ++ st10 ++ st11

/-- The stage of a location (its time step). -/
def rk : DL → ℕ
  | .prepC _ => 0
  | .prepI _ => 1
  | .hadI _ => 2
  | .fan _ _ => 3
  | .tel _ => 4
  | .mz _ => 5
  | .sc _ => 6
  | .sd _ => 7
  | .unfan _ _ => 8
  | .hadT _ => 9
  | .ms _ => 10
  | .zc _ => 11

theorem rk_of_mem_stage (i : Fin 12) : ∀ x ∈ (stage i : List (DL × Op (DQ R))), rk x.1 = i := by
  fin_cases i <;>
    simp [stage, st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, rk, fanL, layerL,
      List.mem_flatMap]
  aesop

/-! ### The registers -/

/-- The code block of a basis state. -/
def codeOf (σ : DQ R → F2) : Q15 → F2 := fun p => σ (.code p)

/-- The information register of a basis state. -/
def infoOf (σ : DQ R → F2) : Fin 5 → F2 := fun i => σ (.info i)

/-- The magic-state register of a basis state. -/
def magOf (σ : DQ R → F2) : Q15 → F2 := fun p => σ (.mag p)

/-- The syndrome qubits of a basis state. -/
def synOf (σ : DQ R → F2) : Fin 4 → F2 := fun k => σ (.info k.succ)

/-- Replace the code block by `y`. -/
def setCode (y : Q15 → F2) (σ : DQ R → F2) : DQ R → F2
  | .code p => y p
  | q => σ q

/-- Replace the information register by `y`. -/
def setInfo (y : Fin 5 → F2) (σ : DQ R → F2) : DQ R → F2
  | .info i => y i
  | q => σ q

/-- Replace the syndrome qubits by `y`. -/
def setSyn (y : Fin 4 → F2) (σ : DQ R → F2) : DQ R → F2
  | .info i => Fin.cases (σ (.info 0)) y i
  | q => σ q

/-- The shift `y` of the code block. -/
def codeShift (y : Q15 → F2) : DQ R → F2
  | .code p => y p
  | _ => 0

/-- The shift `y` of the magic-state register. -/
def magShift (y : Q15 → F2) : DQ R → F2
  | .mag p => y p
  | _ => 0

theorem code_injective : Function.Injective (DQ.code : Q15 → DQ R) := fun _ _ h => DQ.code.inj h

theorem info_injective : Function.Injective (DQ.info : Fin 5 → DQ R) :=
  fun _ _ h => DQ.info.inj h

theorem mag_injective : Function.Injective (DQ.mag : Q15 → DQ R) := fun _ _ h => DQ.mag.inj h

theorem syn_injective : Function.Injective (fun k : Fin 4 => (DQ.info k.succ : DQ R)) :=
  fun _ _ h => Fin.succ_injective _ (DQ.info.inj h)

theorem extend_code (y : Q15 → F2) (σ : DQ R → F2) :
    Function.extend DQ.code y σ = setCode y σ := by
  funext q
  cases q with
  | code p => exact code_injective.extend_apply y σ p
  | _ => exact Function.extend_apply' _ _ _ (by simp)

theorem extend_info (y : Fin 5 → F2) (σ : DQ R → F2) :
    Function.extend DQ.info y σ = setInfo y σ := by
  funext q
  cases q with
  | info i => exact info_injective.extend_apply y σ i
  | _ => exact Function.extend_apply' _ _ _ (by simp)

theorem extend_syn (y : Fin 4 → F2) (σ : DQ R → F2) :
    Function.extend (fun k : Fin 4 => (DQ.info k.succ : DQ R)) y σ = setSyn y σ := by
  funext q
  cases q with
  | info i =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact Function.extend_apply' _ _ _ (by simp [Fin.succ_ne_zero])
    · exact syn_injective.extend_apply y σ k
  | _ => exact Function.extend_apply' _ _ _ (by simp)

/-! ### The flags -/

/-- The Hadamard flags: the Hadamard gates of the stages 2 and 9. -/
def hadF : DL → Bool
  | .hadI _ => true
  | .hadT _ => true
  | _ => false

/-- The dagger flags: the transversal `S†` of the stage 7. -/
def dgF : DL → Bool
  | .sd _ => true
  | _ => false

/-- The syndrome read from a record. -/
def synR (r : DL → Bool) : Fin 4 → F2 := fun k => bf (r (.ms k))

/-- **The phase flags on the record `r`**: the teleportation correction `S` on the code qubit
`p` when the record of the magic state `p` is `1`, the transversal `S†`, and the correction
`Z = S²` on the output when the syndrome is not `0`. -/
def phF (r : DL → Bool) : DL → Bool
  | .sc p => r (.mz p)
  | .sd _ => true
  | .zc _ => decide (synR r ≠ 0)
  | _ => false

/-- The locations with a record: the preparations and the measurements. -/
def recL : DL → Bool
  | .prepC _ => true
  | .prepI _ => true
  | .mz _ => true
  | .ms _ => true
  | _ => false

/-- A branch of the Kraus decomposition with a nonzero Kraus operator: the gates have the
outcome `0`. -/
def Valid (m : DL → Bool) : Prop := ∀ l, recL l = false → m l = false

variable [Fintype R] [DecidableEq R]

/-- **The Kraus operator of a part `P` of the gadget** with the faults `F`, the branch `m` and
the flags of the record `r`. -/
noncomputable def kr (F : DL → Fault) (r m : DL → Bool) (P : List (DL × Op (DQ R))) :
    Matrix (DQ R → F2) (DQ R → F2) ℂ :=
  skprod (fun _ => false) hadF (phF r) dgF F P m

/-! ### The `CNOT` stages -/

omit [Fintype R] in
theorem cshift_fanOp (i : Fin 5) (p : Q15) (σ : DQ R → F2) :
    cshift (fanOp i p) σ = if gen i p then Pi.single (DQ.code p) (σ (.info i)) else 0 := by
  unfold fanOp
  split_ifs <;> rfl

omit [Fintype R] in
theorem cshift_fanOp_info (i i' : Fin 5) (p : Q15) (σ : DQ R → F2) :
    cshift (fanOp i p) σ (.info i') = 0 := by
  rw [cshift_fanOp]
  split_ifs <;> simp

omit [Fintype R] in
theorem cshiftL_fanL (lab : Fin 5 → Q15 → DL) (σ : DQ R → F2) :
    cshiftL (fanL lab) σ = codeShift (cw (infoOf σ)) := by
  rw [fanL, cshiftL_flatMap]
  simp_rw [cshiftL_finRange]
  rw [← Fin.sum_univ_def]
  funext q
  simp only [Finset.sum_apply, cshift_fanOp]
  cases q with
  | code p =>
    simp only [codeShift, cw, infoOf]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (sum_pt (fun p' => (if gen i p' then Pi.single (DQ.code p') (σ (.info i)) else 0 :
      DQ R → F2) (DQ.code p))).trans ?_
    simp only [ite_apply, Pi.single_apply, DQ.code.injEq, Pi.zero_apply]
    rw [Finset.sum_eq_single p (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  | _ => simp [codeShift, ite_apply]

omit [Fintype R] in
theorem ctrlOK_fanL (lab : Fin 5 → Q15 → DL) : CtrlOK (fanL (R := R) lab) := by
  intro x hx y hy s u
  simp only [fanL, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx hy
  obtain ⟨i, k, rfl⟩ := hx
  obtain ⟨i', k', rfl⟩ := hy
  rw [cshift_fanOp i (ptE k) (s + _), cshift_fanOp i (ptE k) s, Pi.add_apply, cshift_fanOp_info,
    add_zero]

omit [Fintype R] in
theorem cshiftL_st4 (σ : DQ R → F2) : cshiftL (st4 (R := R)) σ = magShift (codeOf σ) := by
  rw [st4, layerL, cshiftL_finRange]
  funext q
  simp only [Finset.sum_apply, cshift]
  refine (sum_pt (fun p => (Pi.single (DQ.mag p) (σ (.code p)) : DQ R → F2) q)).trans ?_
  cases q with
  | mag p => simp [magShift, codeOf, Pi.single_apply]
  | _ => simp [magShift]

omit [Fintype R] in
theorem ctrlOK_st4 : CtrlOK (st4 (R := R)) := by
  intro x hx y hy s u
  simp only [st4, layerL, List.mem_map, List.mem_finRange, true_and] at hx hy
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨k', rfl⟩ := hy
  simp [cshift]

/-! ### The stages, one by one -/

theorem actsBy_diag_apply {Q : Type} [Fintype Q] [DecidableEq Q] {K : Matrix (Q → F2) (Q → F2) ℂ}
    {q : Q} {δ : F2 → ℂ} (h : ActsBy K q fun x a => if a = x then δ x else 0)
    (w : (Q → F2) → ℂ) (σ : Q → F2) : (K *ᵥ w) σ = δ (σ q) * w σ := by
  rw [h]
  simp [Function.update_eq_self]

section Stages

variable (F : DL → Fault) (r m : DL → Bool)

theorem ev0 (hF : ∀ l, NoPauli (F l)) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st0 *ᵥ v) σ =
      if ∀ p, σ (.code p) = 0 then v (setCode (fun p => bf (m (.prepC p))) σ) else 0 := by
  unfold kr st0
  have hk : ∀ p, ActsBy (skraus false false false false (.prep (.code p) : Op (DQ R))
      (F (DL.prepC p)) (m (DL.prepC p))) (DQ.code p)
      (fun x a => if x = 0 ∧ a = bf (m (.prepC p)) then 1 else 0) := fun p => by
    rw [skraus_prepZ (hF _)]; exact actsBy_prepZ _ _
  rw [skprod_layerE (Q := DQ R) ptE (fun _ => false) hadF (phF r) dgF F m
    DL.prepC (fun p => .prep (.code p)) DQ.code code_injective _ hk v σ, layer_prep, extend_code]

theorem ev1 (hF : ∀ l, NoPauli (F l)) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st1 *ᵥ v) σ =
      if ∀ i, σ (.info i) = 0 then v (setInfo (fun i => bf (m (.prepI i))) σ) else 0 := by
  unfold kr st1
  have hk : ∀ i, ActsBy (skraus false false false false (.prep (.info i) : Op (DQ R))
      (F (DL.prepI i)) (m (DL.prepI i))) (DQ.info i)
      (fun x a => if x = 0 ∧ a = bf (m (.prepI i)) then 1 else 0) := fun i => by
    rw [skraus_prepZ (hF _)]; exact actsBy_prepZ _ _
  rw [skprod_layerE (Q := DQ R) (Equiv.refl (Fin 5)) (fun _ => false) hadF (phF r) dgF F m
    DL.prepI (fun i => .prep (.info i)) DQ.info info_injective _ hk v σ, layer_prep, extend_info]
  split_ifs <;> rfl

theorem ev2 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st2 *ᵥ v) σ =
      ∑ y : Fin 5 → F2, (∏ i, Qubit.hadamard (σ (.info i)) (y i)) * v (setInfo y σ) := by
  unfold kr st2
  have hk : ∀ i, ActsBy (skraus false true false false (.wait (.info i) : Op (DQ R))
      (F (DL.hadI i)) (m (DL.hadI i))) (DQ.info i) (fun x a => Qubit.hadamard x a) := fun i => by
    rw [skraus_wait_had (hF _), hm _ rfl]
    simpa using actsBy_hadamard _
  rw [skprod_layerE (Q := DQ R) (Equiv.refl (Fin 5)) (fun _ => false) hadF (phF r) dgF F m
    DL.hadI (fun i => .wait (.info i)) DQ.info info_injective _ hk v σ]
  simp only [extend_info]

theorem ev_fanL (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (lab : Fin 5 → Q15 → DL)
    (hlab : ∀ i p, hadF (lab i p) = false ∧ phF r (lab i p) = false ∧ recL (lab i p) = false)
    (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m (fanL lab) *ᵥ v) σ = v (σ + codeShift (cw (infoOf σ))) := by
  unfold kr
  rw [skprod_cnots _ _ _ _ F m _ ?_ (ctrlOK_fanL lab), cshiftL_fanL]
  intro x hx
  simp only [fanL, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨i, k, rfl⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hlab i (ptE k)
  refine ⟨rfl, h1, h2, hm _ h3, hF _, ?_⟩
  unfold fanOp
  split_ifs
  · exact Or.inl ⟨_, _, by simp, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem ev4 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st4 *ᵥ v) σ = v (σ + magShift (codeOf σ)) := by
  unfold kr
  rw [skprod_cnots _ _ _ _ F m _ ?_ ctrlOK_st4, cshiftL_st4]
  intro x hx
  simp only [st4, layerL, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨k, rfl⟩ := hx
  exact ⟨rfl, rfl, rfl, hm _ rfl, hF _, Or.inl ⟨_, _, _, rfl⟩⟩

theorem ev5 (hF : ∀ l, NoPauli (F l)) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st5 *ᵥ v) σ =
      if ∀ p, σ (.mag p) = bf (m (.mz p)) then v σ else 0 := by
  unfold kr st5
  have hk : ∀ p, ActsBy (skraus false false false false (.meas (.mag p) : Op (DQ R))
      (F (DL.mz p)) (m (DL.mz p))) (DQ.mag p)
      (fun x a => if a = x then (if x = bf (m (.mz p)) then 1 else 0) else 0) := fun p => by
    rw [skraus_measZ (hF _)]
    simpa [ite_and] using actsBy_measZ (DQ.mag p : DQ R) (bf (m (.mz p)))
  rw [skprod_layerE (Q := DQ R) ptE (fun _ => false) hadF (phF r) dgF F m
    DL.mz (fun p => .meas (.mag p)) DQ.mag mag_injective _ hk v σ]
  refine (layer_diag (δ := fun p x => if x = bf (m (.mz p)) then (1 : ℂ) else 0) mag_injective
    v σ).trans ?_
  rw [Finset.prod_boole]
  simp

theorem ev6 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st6 *ᵥ v) σ =
      (∏ p, if r (.mz p) then sph false (σ (.code p)) else 1) * v σ := by
  unfold kr st6
  have hk : ∀ p, ActsBy (skraus false false (r (.mz p)) false (.wait (.code p) : Op (DQ R))
      (F (DL.sc p)) (m (DL.sc p))) (DQ.code p)
      (fun x a => if a = x then (if r (.mz p) then sph false x else 1) else 0) := fun p => by
    cases r (.mz p)
    · rw [skraus_wait_plain (hF _), hm _ rfl]
      simpa using actsBy_one (DQ.code p : DQ R)
    · rw [skraus_wait_ph (hF _), hm _ rfl]
      simpa using actsBy_sgate false (DQ.code p : DQ R)
  rw [skprod_layerE (Q := DQ R) ptE (fun _ => false) hadF (phF r) dgF F m
    DL.sc (fun p => .wait (.code p)) DQ.code code_injective _ hk v σ]
  exact layer_diag (δ := fun p x => if r (.mz p) then sph false x else 1) code_injective v σ

theorem ev7 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st7 *ᵥ v) σ = (∏ p, sph true (σ (.code p))) * v σ := by
  unfold kr st7
  have hk : ∀ p, ActsBy (skraus false false true true (.wait (.code p) : Op (DQ R))
      (F (DL.sd p)) (m (DL.sd p))) (DQ.code p)
      (fun x a => if a = x then sph true x else 0) := fun p => by
    rw [skraus_wait_ph (hF _), hm _ rfl]
    simpa using actsBy_sgate true (DQ.code p : DQ R)
  rw [skprod_layerE (Q := DQ R) ptE (fun _ => false) hadF (phF r) dgF F m
    DL.sd (fun p => .wait (.code p)) DQ.code code_injective _ hk v σ, layer_diag code_injective]

theorem ev9 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st9 *ᵥ v) σ =
      ∑ y : Fin 4 → F2, (∏ k, Qubit.hadamard (σ (.info k.succ)) (y k)) * v (setSyn y σ) := by
  unfold kr st9
  have hk : ∀ k : Fin 4, ActsBy (skraus false true false false (.wait (.info k.succ) : Op (DQ R))
      (F (DL.hadT k)) (m (DL.hadT k))) (DQ.info k.succ) (fun x a => Qubit.hadamard x a) :=
    fun k => by
      rw [skraus_wait_had (hF _), hm _ rfl]
      simpa using actsBy_hadamard _
  rw [skprod_layerE (Q := DQ R) (Equiv.refl (Fin 4)) (fun _ => false) hadF (phF r) dgF F m
    DL.hadT (fun k => .wait (.info k.succ)) (fun k => DQ.info k.succ) syn_injective _ hk v σ]
  simp only [extend_syn]

theorem ev10 (hF : ∀ l, NoPauli (F l)) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st10 *ᵥ v) σ =
      if ∀ k, σ (.info k.succ) = bf (m (.ms k)) then v σ else 0 := by
  unfold kr st10
  have hk : ∀ k : Fin 4, ActsBy (skraus false false false false (.meas (.info k.succ) : Op (DQ R))
      (F (DL.ms k)) (m (DL.ms k))) (DQ.info k.succ)
      (fun x a => if a = x then (if x = bf (m (.ms k)) then 1 else 0) else 0) := fun k => by
    rw [skraus_measZ (hF _)]
    simpa [ite_and] using actsBy_measZ (DQ.info k.succ : DQ R) (bf (m (.ms k)))
  rw [skprod_layerE (Q := DQ R) (Equiv.refl (Fin 4)) (fun _ => false) hadF (phF r) dgF F m
    DL.ms (fun k => .meas (.info k.succ)) (fun k => DQ.info k.succ) syn_injective _ hk v σ]
  refine (layer_diag (δ := fun k x => if x = bf (m (.ms k)) then (1 : ℂ) else 0) syn_injective
    v σ).trans ?_
  rw [Finset.prod_boole]
  simp

/-- The correction of the output: `S²` when the syndrome of the record is not `0`. -/
noncomputable def zeta (r : DL → Bool) (x : F2) : ℂ :=
  if synR r ≠ 0 then sph false x * sph false x else 1

theorem ev11 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (v : (DQ R → F2) → ℂ) (σ : DQ R → F2) :
    (kr F r m st11 *ᵥ v) σ = zeta r (σ (.info 0)) * v σ := by
  have hk : ∀ k : Fin 2, ActsBy (skraus false (hadF (.zc k)) (phF r (.zc k)) (dgF (.zc k))
      (.wait (.info 0) : Op (DQ R)) (F (.zc k)) (m (.zc k))) (.info 0)
      fun x a => if a = x then (if synR r ≠ 0 then sph false x else 1) else 0 := by
    intro k
    simp only [hadF, phF, dgF]
    by_cases hs : synR r ≠ 0
    · rw [decide_eq_true hs, skraus_wait_ph (hF _), hm _ rfl]
      simpa [hs] using actsBy_sgate false (DQ.info 0 : DQ R)
    · rw [decide_eq_false hs, skraus_wait_plain (hF _), hm _ rfl]
      simpa [hs] using actsBy_one (DQ.info 0 : DQ R)
  unfold kr
  rw [st11, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, Fin.succ_zero_eq_one]
  rw [skprod_cons_mulVec, skprod_cons_mulVec, skprod_nil, Matrix.one_mulVec,
    actsBy_diag_apply (hk 1), actsBy_diag_apply (hk 0), zeta]
  split_ifs <;> ring

end Stages

/-! ### The gadget on a basis state -/

section Registers

omit [Fintype R] [DecidableEq R]

@[simp] theorem setCode_code (y : Q15 → F2) (σ : DQ R → F2) (p : Q15) :
    setCode y σ (.code p) = y p := rfl
@[simp] theorem setCode_info (y : Q15 → F2) (σ : DQ R → F2) (i : Fin 5) :
    setCode y σ (.info i) = σ (.info i) := rfl
@[simp] theorem setCode_mag (y : Q15 → F2) (σ : DQ R → F2) (p : Q15) :
    setCode y σ (.mag p) = σ (.mag p) := rfl
@[simp] theorem setCode_env (y : Q15 → F2) (σ : DQ R → F2) (e : R) :
    setCode y σ (.env e) = σ (.env e) := rfl
@[simp] theorem setInfo_code (y : Fin 5 → F2) (σ : DQ R → F2) (p : Q15) :
    setInfo y σ (.code p) = σ (.code p) := rfl
@[simp] theorem setInfo_info (y : Fin 5 → F2) (σ : DQ R → F2) (i : Fin 5) :
    setInfo y σ (.info i) = y i := rfl
@[simp] theorem setInfo_mag (y : Fin 5 → F2) (σ : DQ R → F2) (p : Q15) :
    setInfo y σ (.mag p) = σ (.mag p) := rfl
@[simp] theorem setInfo_env (y : Fin 5 → F2) (σ : DQ R → F2) (e : R) :
    setInfo y σ (.env e) = σ (.env e) := rfl
@[simp] theorem setSyn_code (y : Fin 4 → F2) (σ : DQ R → F2) (p : Q15) :
    setSyn y σ (.code p) = σ (.code p) := rfl
@[simp] theorem setSyn_info_zero (y : Fin 4 → F2) (σ : DQ R → F2) :
    setSyn y σ (.info 0) = σ (.info 0) := rfl
@[simp] theorem setSyn_info_succ (y : Fin 4 → F2) (σ : DQ R → F2) (k : Fin 4) :
    setSyn y σ (.info k.succ) = y k := rfl
@[simp] theorem setSyn_mag (y : Fin 4 → F2) (σ : DQ R → F2) (p : Q15) :
    setSyn y σ (.mag p) = σ (.mag p) := rfl
@[simp] theorem setSyn_env (y : Fin 4 → F2) (σ : DQ R → F2) (e : R) :
    setSyn y σ (.env e) = σ (.env e) := rfl
@[simp] theorem codeShift_code (y : Q15 → F2) (p : Q15) : codeShift (R := R) y (.code p) = y p :=
  rfl
@[simp] theorem codeShift_info (y : Q15 → F2) (i : Fin 5) : codeShift (R := R) y (.info i) = 0 :=
  rfl
@[simp] theorem codeShift_mag (y : Q15 → F2) (p : Q15) : codeShift (R := R) y (.mag p) = 0 := rfl
@[simp] theorem codeShift_env (y : Q15 → F2) (e : R) : codeShift (R := R) y (.env e) = 0 := rfl
@[simp] theorem magShift_code (y : Q15 → F2) (p : Q15) : magShift (R := R) y (.code p) = 0 := rfl
@[simp] theorem magShift_info (y : Q15 → F2) (i : Fin 5) : magShift (R := R) y (.info i) = 0 :=
  rfl
@[simp] theorem magShift_mag (y : Q15 → F2) (p : Q15) : magShift (R := R) y (.mag p) = y p := rfl
@[simp] theorem magShift_env (y : Q15 → F2) (e : R) : magShift (R := R) y (.env e) = 0 := rfl

theorem infoOf_setSyn (y : Fin 4 → F2) (σ : DQ R → F2) :
    infoOf (setSyn y σ) = Fin.cons (σ (.info 0)) y := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [infoOf]

theorem F2_add_eq_zero_iff {a b : F2} : a + b = 0 ↔ a = b := by
  revert a b
  decide

end Registers

/-- **The input amplitude seen by the gadget**: the input `ψ` with the code block and the
information register on the records of their preparations. -/
noncomputable def Ψ (ψ : (DQ R → F2) → ℂ) (m : DL → Bool) (σ : DQ R → F2) : ℂ :=
  ψ (setCode (fun p => bf (m (.prepC p))) (setInfo (fun i => bf (m (.prepI i))) σ))

omit [Fintype R] [DecidableEq R] in
theorem Ψ_congr (ψ : (DQ R → F2) → ℂ) (m : DL → Bool) {σ σ' : DQ R → F2}
    (hmag : ∀ p, σ (.mag p) = σ' (.mag p)) (henv : ∀ e, σ (.env e) = σ' (.env e)) :
    Ψ ψ m σ = Ψ ψ m σ' := by
  unfold Ψ
  congr 1
  funext q
  cases q <;> simp [hmag, henv]

/-- The phases of the teleportation corrections and of the transversal `S†` on the code word
`x`. -/
noncomputable def cph (r : DL → Bool) (x : Q15 → F2) : ℂ :=
  ∏ p, (if r (.mz p) then sph false (x p) else 1) * sph true (x p)

/-- The normalization of the Hadamard gates on the information register. -/
noncomputable def c5 : ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 5

theorem hadamard_zero (x : F2) : Qubit.hadamard x 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [Qubit.hadamard]

section Gadget

variable (F : DL → Fault) (r m : DL → Bool) (ψ : (DQ R → F2) → ℂ)

/-- The state after the stages `0, …, k - 1`. -/
noncomputable def V : ℕ → (DQ R → F2) → ℂ
  | 0 => ψ
  | k + 1 => if h : k < 12 then kr F r m (stage ⟨k, h⟩) *ᵥ V k else V k

theorem V_succ (k : ℕ) (h : k < 12) :
    V F r m ψ (k + 1) = kr F r m (stage ⟨k, h⟩) *ᵥ V F r m ψ k := by
  simp [V, h]

theorem V3 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 3 σ = if ∀ p, σ (.code p) = 0 then c5 * Ψ ψ m σ else 0 := by
  simp only [V, show (2 : ℕ) < 12 by norm_num, show (1 : ℕ) < 12 by norm_num,
    show (0 : ℕ) < 12 by norm_num, dite_true]
  change (kr F r m st2 *ᵥ (kr F r m st1 *ᵥ (kr F r m st0 *ᵥ ψ))) σ = _
  rw [ev2 F r m hF hm]
  simp_rw [ev1 F r m hF, ev0 F r m hF]
  rw [Finset.sum_eq_single 0]
  · simp only [setInfo_info, Pi.zero_apply, implies_true, ↓reduceIte, setInfo_code, hadamard_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases h : ∀ p, σ (.code p) = 0
    · simp only [h, implies_true, ↓reduceIte, c5]
      congr 1
      exact Ψ_congr ψ m (σ := setInfo 0 σ) (fun p => rfl) (fun e => rfl)
    · simp only [h, ↓reduceIte, mul_zero]
  · intro y _ hy
    have : ¬ ∀ i, y i = 0 := fun h => hy (funext h)
    simp [this]
  · simp

theorem V4 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 4 σ = if ∀ p, σ (.code p) = cw (infoOf σ) p then c5 * Ψ ψ m σ else 0 := by
  rw [V_succ F r m ψ 3 (by norm_num)]
  change (kr F r m (fanL DL.fan) *ᵥ _) σ = _
  rw [ev_fanL F r m hF hm DL.fan (fun _ _ => ⟨rfl, rfl, rfl⟩), V3 F r m ψ hF hm]
  simp only [Pi.add_apply, codeShift_code, F2_add_eq_zero_iff]
  rw [Ψ_congr ψ m (σ' := σ) (by simp) (by simp)]

omit [Fintype R] [DecidableEq R] in
theorem infoOf_add_magShift (σ : DQ R → F2) (y : Q15 → F2) :
    infoOf (σ + magShift y) = infoOf σ := by
  funext i
  simp [infoOf]

theorem V5 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 5 σ = if ∀ p, σ (.code p) = cw (infoOf σ) p then
      c5 * Ψ ψ m (σ + magShift (codeOf σ)) else 0 := by
  rw [V_succ F r m ψ 4 (by norm_num)]
  change (kr F r m st4 *ᵥ _) σ = _
  rw [ev4 F r m hF hm, V4 F r m ψ hF hm, infoOf_add_magShift]
  simp

theorem V6 (hF : ∀ l, NoPauli (F l)) (σ : DQ R → F2) :
    V F r m ψ 6 σ = if ∀ p, σ (.mag p) = bf (m (.mz p)) then V F r m ψ 5 σ else 0 := by
  rw [V_succ F r m ψ 5 (by norm_num)]
  exact ev5 F r m hF _ σ

theorem V8 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 8 σ = cph r (codeOf σ) * V F r m ψ 6 σ := by
  rw [V_succ F r m ψ 7 (by norm_num)]
  change (kr F r m st7 *ᵥ _) σ = _
  rw [ev7 F r m hF hm, V_succ F r m ψ 6 (by norm_num)]
  change _ * (kr F r m st6 *ᵥ _) σ = _
  rw [ev6 F r m hF hm, cph, Finset.prod_mul_distrib]
  simp only [codeOf]
  ring

theorem V9 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 9 σ = if (∀ p, σ (.mag p) = bf (m (.mz p))) ∧ ∀ p, σ (.code p) = 0 then
      c5 * cph r (cw (infoOf σ)) * Ψ ψ m (σ + magShift (cw (infoOf σ))) else 0 := by
  rw [V_succ F r m ψ 8 (by norm_num)]
  change (kr F r m (fanL DL.unfan) *ᵥ _) σ = _
  rw [ev_fanL F r m hF hm DL.unfan (fun _ _ => ⟨rfl, rfl, rfl⟩), V8 F r m ψ hF hm,
    V6 F r m ψ hF, V5 F r m ψ hF hm]
  have hinfo : infoOf (σ + codeShift (cw (infoOf σ))) = infoOf σ := by
    funext i
    simp [infoOf]
  rw [hinfo]
  by_cases h1 : ∀ p, σ (.mag p) = bf (m (.mz p))
  · by_cases h2 : ∀ p, σ (.code p) = 0
    · have hc : codeOf (σ + codeShift (cw (infoOf σ))) = cw (infoOf σ) := by
        funext p
        simp [codeOf, h2]
      simp only [Pi.add_apply, codeShift_mag, add_zero, h1, implies_true, codeShift_code, h2,
        zero_add, ↓reduceIte, true_and, hc]
      rw [Ψ_congr ψ m (σ' := σ + magShift (cw (infoOf σ))) (by simp) (by simp)]
      ring
    · have h2' : ¬ ∀ p, σ (.code p) + cw (infoOf σ) p = cw (infoOf σ) p := by
        simpa using h2
      simp only [Pi.add_apply, codeShift_mag, add_zero, codeShift_code, h2', ↓reduceIte,
        mul_zero, ite_self, h2, and_false]
  · simp only [Pi.add_apply, codeShift_mag, add_zero, h1, ↓reduceIte, mul_zero, false_and]

theorem V11 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 11 σ = if ∀ k, σ (.info k.succ) = bf (m (.ms k)) then
      ∑ y : Fin 4 → F2, (∏ k, Qubit.hadamard (σ (.info k.succ)) (y k)) *
        V F r m ψ 9 (setSyn y σ) else 0 := by
  rw [V_succ F r m ψ 10 (by norm_num)]
  change (kr F r m st10 *ᵥ _) σ = _
  rw [ev10 F r m hF, V_succ F r m ψ 9 (by norm_num)]
  change (if _ then (kr F r m st9 *ᵥ _) σ else 0) = _
  rw [ev9 F r m hF hm]

theorem V12 (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    V F r m ψ 12 σ = zeta r (σ (.info 0)) * V F r m ψ 11 σ := by
  rw [V_succ F r m ψ 11 (by norm_num)]
  exact ev11 F r m hF hm _ σ

theorem kr_prog : kr F r m prog *ᵥ ψ = V F r m ψ 12 := by
  simp only [prog, kr, skprod_append_mulVec]
  rfl

/-- **The gadget on a basis state.** For the Pauli-free faults `F`, a branch `m` with nonzero
Kraus operator and the flags of any record `r`, the amplitude of the basis state `σ` in the image
of the input `ψ` is `0` unless the magic states are on the teleportation record `b`, the code
block is reset to `0` and the syndrome qubits are on the syndrome record `s`; then it is
`ζ_r(σ_out) 2^{-5/2} ∑_y ∏ₖ H(sₖ, yₖ) cph_r(c(σ_out, y)) Ψ(σ + c(σ_out, y))`: a sum over the
`X`-stabilizer part `y` of the codewords `c(σ_out, y)` with the logical bit `σ_out` of the
output qubit, of the phases of the teleportation corrections and of the transversal `S†` on the
code word, times the input amplitude with the magic states shifted by the code word. -/
theorem gadget_apply (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    (kr F r m prog *ᵥ ψ) σ =
      if (∀ p, σ (.mag p) = bf (m (.mz p))) ∧ (∀ p, σ (.code p) = 0) ∧
          ∀ k, σ (.info k.succ) = bf (m (.ms k)) then
        zeta r (σ (.info 0)) * c5 * ∑ y : Fin 4 → F2,
          (∏ k, Qubit.hadamard (bf (m (.ms k))) (y k)) *
            (cph r (cw (Fin.cons (σ (.info 0)) y)) *
              Ψ ψ m (σ + magShift (cw (Fin.cons (σ (.info 0)) y))))
      else 0 := by
  rw [kr_prog, V12 F r m ψ hF hm, V11 F r m ψ hF hm]
  simp_rw [V9 F r m ψ hF hm, infoOf_setSyn]
  by_cases h3 : ∀ k, σ (.info k.succ) = bf (m (.ms k))
  · by_cases h12 : (∀ p, σ (.mag p) = bf (m (.mz p))) ∧ ∀ p, σ (.code p) = 0
    · simp only [h3, h12.1, h12.2, setSyn_mag, setSyn_code, implies_true, and_self,
        ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Ψ_congr ψ m (σ' := σ + magShift (cw (Fin.cons (σ (.info 0)) y))) (by simp) (by simp)]
      ring
    · simp only [setSyn_mag, setSyn_code, h12, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        ite_self]
      exact (ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ h12).symm
  · simp only [h3, ↓reduceIte, mul_zero, and_false]

end Gadget

/-! ### The phases -/

/-- `ω₈ = e^{iπ/8}`: all the phases of the gadget are powers of `ω₈`. -/
noncomputable def w8 : ℂ := Complex.exp (Real.pi / 8 * Complex.I)

theorem w8_pow_16 : w8 ^ 16 = 1 := by
  rw [w8, ← Complex.exp_natCast_mul,
    show ((16 : ℕ) : ℂ) * (Real.pi / 8 * Complex.I) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem w8_pow_mod (n : ℕ) : w8 ^ n = w8 ^ (n % 16) := by
  conv_lhs => rw [← Nat.div_add_mod n 16, pow_add, pow_mul, w8_pow_16, one_pow, one_mul]

theorem w8_ne_zero : w8 ≠ 0 := Complex.exp_ne_zero _

theorem exp_eq_w8_pow {θ : ℂ} (n : ℕ) (k : ℤ)
    (h : θ = n * (Real.pi / 8 * Complex.I) + k * (2 * Real.pi * Complex.I)) :
    Complex.exp θ = w8 ^ n := by
  rw [w8, ← Complex.exp_natCast_mul, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The exponent of a phase of the gadget. -/
def ex (x : F2) (n0 n1 : ℕ) : ℕ := if x = 0 then n0 else n1

theorem val_zero2 : (0 : F2).val = 0 := rfl

theorem val_one2 : (1 : F2).val = 1 := rfl

theorem ex_zero (n0 n1 : ℕ) : ex 0 n0 n1 = n0 := rfl

theorem ex_one (n0 n1 : ℕ) : ex 1 n0 n1 = n1 := rfl

theorem F2_cases (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gT_eq (x : F2) : gT x = w8 ^ ex x 15 1 := by
  rw [gT, rot_apply_self]
  rcases F2_cases x with rfl | rfl
  · exact exp_eq_w8_pow 15 (-1) (by rw [val_zero2]; push_cast; ring)
  · exact exp_eq_w8_pow 1 0 (by rw [val_one2]; push_cast; ring)

theorem sphF_eq (x : F2) : sph false x = w8 ^ ex x 14 2 := by
  change Qubit.rot (Real.pi / 4) x x = _
  rw [rot_apply_self]
  rcases F2_cases x with rfl | rfl
  · exact exp_eq_w8_pow 14 (-1) (by rw [val_zero2]; push_cast; ring)
  · exact exp_eq_w8_pow 2 0 (by rw [val_one2]; push_cast; ring)

theorem sphT_eq (x : F2) : sph true x = w8 ^ ex x 2 14 := by
  change (Qubit.rot (Real.pi / 4))ᴴ x x = _
  rw [rot_conjTranspose, rot_apply_self]
  rcases F2_cases x with rfl | rfl
  · exact exp_eq_w8_pow 2 0 (by rw [val_zero2]; push_cast; ring)
  · exact exp_eq_w8_pow 14 (-1) (by rw [val_one2]; push_cast; ring)

/-- The phase `S† T` of a perfect teleported magic state after the transversal `S†`. -/
noncomputable def gS (x : F2) : ℂ := sph true x * gT x

theorem gS_eq (x : F2) : gS x = w8 ^ ex x 1 15 := by
  rw [gS, sphT_eq, gT_eq, ← pow_add, w8_pow_mod]
  rcases F2_cases x with rfl | rfl <;> rfl

/-- **The teleportation correction**: on the record `c` of the teleportation measurement, the
correction `S^c` followed by `S†` turns the teleported phase `T(c + x)` into `S† T(x)`. -/
theorem corr_phase (c : Bool) (x : F2) :
    (if c then sph false x else 1) * sph true x * gT (bf c + x) = gS x := by
  cases c
  · simp [bf, gS]
  · simp only [↓reduceIte, gS, sphF_eq, sphT_eq, gT_eq, ← pow_add]
    rw [w8_pow_mod, w8_pow_mod (_ + _)]
    rcases F2_cases x with rfl | rfl <;> rfl

theorem w8_pow_8 : w8 ^ 8 = -1 := by
  rw [w8, ← Complex.exp_natCast_mul,
    show ((8 : ℕ) : ℂ) * (Real.pi / 8 * Complex.I) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-! ### Finite checks on the code -/

theorem sum_ex_cw : ∀ v : Fin 5 → F2, (∑ p : Q15, ex (cw v p) 1 15) % 16 = ex (v 0) 15 1 := by
  decide +kernel

theorem prod_neg_one_pow : ∀ s y : Fin 4 → F2,
    ∏ k, (-1 : ℤ) ^ ((s k).val * (y k).val) = (-1 : ℤ) ^ ((s ⬝ᵥ y).val) := by
  decide +kernel

/-- The codeword of the information word `(a, y)` on the qubit `p`: `a + p · y`. -/
theorem cw_cons : ∀ (a : F2) (y : Fin 4 → F2) (p : Q15), cw (Fin.cons a y) p = a + p.val ⬝ᵥ y := by
  decide +kernel

/-- **The phases of a perfect teleported magic state on a codeword**: `∏_p S† T (c_p) = T(a)`
for the codeword `c` of the logical bit `a`: the transversal `S† T` is the logical `T`. -/
theorem prod_gS_cw (v : Fin 5 → F2) : ∏ p, gS (cw v p) = gT (v 0) := by
  simp_rw [gS_eq]
  rw [Finset.prod_pow_eq_pow_sum, w8_pow_mod, sum_ex_cw, gT_eq]

theorem hadamard_apply' (a b : F2) :
    Qubit.hadamard a b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (a.val * b.val) := by
  simp [Qubit.hadamard]

theorem prod_hadamard (s y : Fin 4 → F2) :
    ∏ k, Qubit.hadamard (s k) (y k) = (4 : ℂ)⁻¹ * (-1 : ℂ) ^ ((s ⬝ᵥ y).val) := by
  simp_rw [hadamard_apply']
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
    rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h4]
  congr 1
  exact_mod_cast prod_neg_one_pow s y

theorem magicStateT_apply (a : F2) : magicStateT a = gT a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [magicStateT, gT, Qubit.rot, Matrix.mulVec_diagonal, ketPlus]

/-! ### The gadget is Protocol 13.2 with correction -/

section Protocol

variable (F : DL → Fault) (r m : DL → Bool) (ψ : (DQ R → F2) → ℂ)

theorem gT_ne_zero (a : F2) : gT a ≠ 0 := by
  rw [gT_eq]
  exact pow_ne_zero _ w8_ne_zero

/-- The record of the teleportation measurements. -/
def telR (r : DL → Bool) : Q15 → F2 := fun p => bf (r (.mz p))

/-- The input basis state of the gadget with the magic qubits on `z`: the code block and the
information register are on the records of their preparations. -/
def inputOf (m : DL → Bool) (σ : DQ R → F2) (z : Q15 → F2) : DQ R → F2
  | .code p => bf (m (.prepC p))
  | .info i => bf (m (.prepI i))
  | .mag p => z p
  | .env e => σ (.env e)

/-- **The input of the protocol**: the amplitudes of the magic states at the basis state `σ` of the
other qubits. A teleportation correction chosen on a wrong record bit (`r ≠ m`) is a phase error of
its magic state. -/
noncomputable def corrInput (σ : DQ R → F2) : (Q15 → F2) → ℂ :=
  Clifford.transversalT Q15 *ᵥ fun z =>
    (∏ p, (gT (z p + telR m p + telR r p))⁻¹) * ψ (inputOf m σ z)

/-- The phase of the correction `S² = -i Z` of the gadget relative to `Z`. -/
noncomputable def corrPhase (s : Fin 4 → F2) : ℂ := if s = 0 then 1 else -w8 ^ 4

theorem cw_cons_eq (a : F2) (y : Fin 4 → F2) : cw (Fin.cons a y) = a • 1 + stab y := by
  funext p
  rw [cw_cons, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, dotProduct_comm]
  rfl

/-- The phases of the gadget on a codeword: the logical `T`, and the inverse phases of the magic
states at the record of the corrections. -/
theorem cph_cw (r : DL → Bool) (v : Fin 5 → F2) :
    cph r (cw v) = gT (v 0) * ∏ p, (gT (cw v p + telR r p))⁻¹ := by
  rw [← prod_gS_cw, cph, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← corr_phase (r (.mz p)) (cw v p), add_comm (cw v p), telR,
    mul_inv_cancel_right₀ (gT_ne_zero _)]

theorem zeta_eq {r m : DL → Bool} (hs : synR r = 0 ↔ synR m = 0) (a : F2) :
    zeta r a = corrPhase (synR m) * (-1 : ℂ) ^ (DistillCorrect.corr (synR m) ⬝ᵥ (a • 1)).val := by
  by_cases h0 : synR m = 0
  · rw [show DistillCorrect.corr (synR m) = 0 by rw [DistillCorrect.corr, dite_eq_left h0]]
    simp [zeta, corrPhase, hs.2 h0, h0]
  · have hc : DistillCorrect.corr (synR m) ⬝ᵥ (a • 1) = a := by
      rw [DistillCorrect.corr, dite_eq_right h0, single_one_dotProduct, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, mul_one]
    simp only [zeta, corrPhase, mt hs.1 h0, h0, hc, ne_eq, not_false_eq_true, ↓reduceIte, sphF_eq]
    rcases F2_cases a with rfl | rfl
    · rw [ex_zero, ← pow_add, show 14 + 14 = 8 + 8 + 8 + 4 by rfl]
      simp only [pow_add, w8_pow_8, val_zero2, pow_zero]
      ring
    · rw [ex_one, ← pow_add, val_one2]
      ring

/-- The Kraus operator of the gadget through that of Protocol 13.2 with correction
(`DistillCorrect.kraus`), whatever records `r` choose the corrections; `zeta r` is the correction of
the output, and the sign the correction inside the protocol. -/
theorem kr_prog_mulVec_zeta (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (σ : DQ R → F2) :
    (kr F r m prog *ᵥ ψ) σ =
      if (∀ p, σ (.mag p) = telR m p) ∧ (∀ p, σ (.code p) = 0) ∧
          ∀ k, σ (.info k.succ) = synR m k then
        zeta r (σ (.info 0)) *
          (-1 : ℂ) ^ (DistillCorrect.corr (synR m) ⬝ᵥ (σ (.info 0) • 1)).val *
            (DistillCorrect.kraus (telR m) (synR m) *ᵥ corrInput r m ψ σ) (σ (.info 0))
      else 0 := by
  rw [gadget_apply F r m ψ hF hm]
  refine ite_congr rfl (fun hc => ?_) fun _ => rfl
  have hΨ : ∀ x : Q15 → F2, Ψ ψ m (σ + magShift x) = ψ (inputOf m σ (x + telR m)) := by
    intro x
    unfold Ψ
    congr 1
    funext q
    cases q <;> simp [inputOf, hc.1, telR, add_comm]
  have hc5 : c5 * (4 : ℂ)⁻¹ = (16 : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [c5]
    linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (4 : ℂ)⁻¹ *
      ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 + (2 : ℂ)⁻¹)) * h2
  rw [corrInput, kraus_mulVec_transversalT_apply, magicStateT_apply]
  have hsum : ∑ y : Fin 4 → F2, (∏ k, Qubit.hadamard (bf (m (.ms k))) (y k)) *
      (cph r (cw (Fin.cons (σ (.info 0)) y)) *
        Ψ ψ m (σ + magShift (cw (Fin.cons (σ (.info 0)) y)))) =
      (4 : ℂ)⁻¹ * gT (σ (.info 0)) * ∑ y, (-1 : ℂ) ^ (y ⬝ᵥ synR m).val *
        ((∏ p, (gT ((σ (.info 0) • 1 + stab y + telR m) p + telR m p + telR r p))⁻¹) *
          ψ (inputOf m σ (σ (.info 0) • 1 + stab y + telR m))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp : ∀ p, (cw (Fin.cons (σ (.info 0)) y) + telR m) p + telR m p =
        cw (Fin.cons (σ (.info 0)) y) p := fun p => by
      rw [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [prod_hadamard (fun k => bf (m (.ms k))), hΨ, cph_cw, Fin.cons_zero, dotProduct_comm]
    simp only [← cw_cons_eq, hp]
    change (4 : ℂ)⁻¹ * (-1 : ℂ) ^ (y ⬝ᵥ synR m).val * _ = _
    ring
  have hsq : ((-1 : ℂ) ^ (DistillCorrect.corr (synR m) ⬝ᵥ (σ (.info 0) • 1)).val) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsum]
  set S := ∑ y, (-1 : ℂ) ^ (y ⬝ᵥ synR m).val *
    ((∏ p, (gT ((σ (.info 0) • 1 + stab y + telR m) p + telR m p + telR r p))⁻¹) *
      ψ (inputOf m σ (σ (.info 0) • 1 + stab y + telR m)))
  linear_combination (zeta r (σ (.info 0)) * gT (σ (.info 0)) * S) * hc5 -
    (zeta r (σ (.info 0)) * gT (σ (.info 0)) * S * (16 : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hsq

/-- **The Kraus operator of the gadget is that of Protocol 13.2 with correction**
(`DistillCorrect.kraus`): on the branch `m` with the teleportation record `b` and the syndrome
record `s`, the measured qubits are on the record, the code block is reset to `0`, and the output
qubit is the output of the Kraus operator of the outcomes `(b, s)`, up to the phase of `s`. The
records `r` choose the corrections: the correction of the output has to be triggered on the right
event, and the teleportation corrections change the input by `corrInput`. -/
theorem kr_prog_mulVec (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (hs : synR r = 0 ↔ synR m = 0)
    (σ : DQ R → F2) :
    (kr F r m prog *ᵥ ψ) σ =
      if (∀ p, σ (.mag p) = telR m p) ∧ (∀ p, σ (.code p) = 0) ∧
          ∀ k, σ (.info k.succ) = synR m k then
        corrPhase (synR m) *
          (DistillCorrect.kraus (telR m) (synR m) *ᵥ corrInput r m ψ σ) (σ (.info 0))
      else 0 := by
  rw [kr_prog_mulVec_zeta F r m ψ hF hm, zeta_eq hs]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [mul_assoc (corrPhase _), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

omit [Fintype R] [DecidableEq R] in
/-- With the teleportation corrections on the true record, the input of the protocol is the state of
the magic qubits. -/
theorem corrInput_of_rec (hr : ∀ p, r (.mz p) = m (.mz p)) (σ : DQ R → F2) :
    corrInput r m ψ σ = fun z => ψ (inputOf m σ z) := by
  funext z
  have h : ∀ p, z p + telR m p + telR r p = z p := fun p => by
    rw [telR, telR, hr, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [corrInput, transversalT_eq_prod, Matrix.mulVec_diagonal, h, ← mul_assoc,
    ← Finset.prod_mul_distrib, mul_inv_cancel₀ (gT_ne_zero _), Finset.prod_const_one, one_mul]

/-- If the protocol outputs `|T⟩` on the input `corrInput`, the gadget puts its output qubit in the
state `|T⟩`, in a product with the rest. -/
theorem kr_prog_output (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (hs : synR r = 0 ↔ synR m = 0)
    (σ : DQ R → F2) (h : ∃ c : ℂ,
      DistillCorrect.kraus (telR m) (synR m) *ᵥ corrInput r m ψ σ = c • magicStateT) :
    (kr F r m prog *ᵥ ψ) (Function.update σ (.info 0) 1) * magicStateT 0 =
      (kr F r m prog *ᵥ ψ) (Function.update σ (.info 0) 0) * magicStateT 1 := by
  obtain ⟨c, hc⟩ := h
  have hin : ∀ a, corrInput r m ψ (Function.update σ (.info 0) a) = corrInput r m ψ σ := fun a => by
    have : inputOf m (Function.update σ (.info 0) a) = inputOf m σ := by
      funext z q
      cases q <;> simp [inputOf]
    rw [corrInput, corrInput, this]
  rw [kr_prog_mulVec F r m ψ hF hm hs, kr_prog_mulVec F r m ψ hF hm hs, hin, hin, hc]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    DQ.info.injEq, Fin.succ_ne_zero, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
  exact ite_congr rfl (fun _ => by ring) fun _ => rfl

/-- **The distillation gadget outputs exactly `|T⟩` with one bad magic state and one wrong
teleportation correction (circuit level, Gottesman Section 13.4 at `t = 1`).**

The input `ψ` on all the qubits of the gadget has its 15 magic states of the form
`T^{⊗ 15} χ`, where `χ` depends on the magic-state register only through the magic state `j`
(`hχ`): the 14 other magic states are perfect `|T⟩`s and the magic state `j` is an arbitrary
state, possibly entangled with everything else (the code block, the information register,
the environment). The Pauli-free faults `F` include arbitrary flips of the records. The
teleportation correction of every magic state `p ≠ j` is chosen on its true outcome (`hr`),
the one of `j` on an arbitrary record bit, and the final `Z`-correction is triggered on the
right event (`hs`). Then for every branch `m` and every basis state `σ` of the other qubits,
the amplitudes of the output qubit are in the ratio of `|T⟩`:
`K_m ψ (σ, out = 1) · ⟨0|T⟩ = K_m ψ (σ, out = 0) · ⟨1|T⟩`. That is, the output qubit is
exactly in the state `|T⟩`, in a product with the rest. -/
theorem gadget_output_T (hF : ∀ l, NoPauli (F l)) (hm : Valid m) (j : Q15)
    (χ : (DQ R → F2) → ℂ)
    (hψ : ∀ τ, ψ τ = (∏ p, gT (τ (.mag p))) * χ τ)
    (hχ : ∀ τ (y : Q15 → F2), y j = 0 → χ (τ + magShift y) = χ τ)
    (hr : ∀ p, p ≠ j → r (.mz p) = m (.mz p))
    (hs : synR r = 0 ↔ synR m = 0) (σ : DQ R → F2) :
    (kr F r m prog *ᵥ ψ) (Function.update σ (.info 0) 1) * magicStateT 0 =
      (kr F r m prog *ᵥ ψ) (Function.update σ (.info 0) 0) * magicStateT 1 := by
  have hξ : ∀ y y' : Q15 → F2, (∀ p ∈ ({j} : Finset Q15), y p = y' p) →
      (∏ p, (gT (y p + telR m p + telR r p))⁻¹) * ψ (inputOf m σ y) =
        (∏ p, (gT (y' p + telR m p + telR r p))⁻¹) * ψ (inputOf m σ y') := by
    intro y y' h
    have hj : y j = y' j := h j (Finset.mem_singleton_self j)
    have hχy : χ (inputOf m σ y) = χ (inputOf m σ y') := by
      rw [← hχ (inputOf m σ y') (y - y') (by simp [hj])]
      congr 1
      funext q
      cases q <;> simp [inputOf]
    rw [hψ, hψ, hχy, ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine congrArg (· * _) (Finset.prod_congr rfl fun p _ => ?_)
    by_cases hp : p = j
    · rw [hp, inputOf, inputOf, hj]
    · have h1 : ∀ x : F2, x + telR m p + telR r p = x := fun x => by
        rw [telR, telR, hr p hp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [h1, h1, inputOf, inputOf, inv_mul_cancel₀ (gT_ne_zero _), inv_mul_cancel₀ (gT_ne_zero _)]
  refine kr_prog_output F r m ψ hF hm hs σ ?_
  rw [corrInput]
  exact kraus_mulVec_of_local (telR m) (synR m) (Finset.card_singleton j).le hξ

end Protocol

/-! ### The gadget as a circuit with causal feed-forward -/

section Circ

/-- The labels of the program, in order. -/
noncomputable def labs : List DL :=
  (List.finRange 15).map (fun k => DL.prepC (ptE k)) ++ (List.finRange 5).map DL.prepI ++
    (List.finRange 5).map DL.hadI ++
    (List.finRange 5).flatMap (fun i => (List.finRange 15).map fun k => DL.fan i (ptE k)) ++
    (List.finRange 15).map (fun k => DL.tel (ptE k)) ++
    (List.finRange 15).map (fun k => DL.mz (ptE k)) ++
    (List.finRange 15).map (fun k => DL.sc (ptE k)) ++
    (List.finRange 15).map (fun k => DL.sd (ptE k)) ++
    (List.finRange 5).flatMap (fun i => (List.finRange 15).map fun k => DL.unfan i (ptE k)) ++
    (List.finRange 4).map DL.hadT ++ (List.finRange 4).map DL.ms ++ (List.finRange 2).map DL.zc

omit [Fintype R] [DecidableEq R] in
theorem map_fst_prog : (prog : List (DL × Op (DQ R))).map Prod.fst = labs := by
  simp only [prog, st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, layerL, fanL,
    List.map_append, List.map_map, List.map_flatMap, labs]
  rfl

set_option maxRecDepth 20000 in
theorem labs_nodup : labs.Nodup := by
  decide +kernel

theorem mem_labs (l : DL) : l ∈ labs := by
  have h : ∀ p : Q15, ∃ k, ptE k = p := ptE.surjective
  cases l <;> simp [labs, List.mem_flatMap, h]

set_option maxRecDepth 20000 in
theorem labs_sorted : labs.Pairwise fun a b => rk a ≤ rk b := by
  decide +kernel

omit [Fintype R] [DecidableEq R] in
theorem prog_sorted :
    (prog : List (DL × Op (DQ R))).Pairwise fun x y => rk x.1 ≤ rk y.1 := by
  rw [← List.pairwise_map (f := Prod.fst) (R := fun a b => rk a ≤ rk b), map_fst_prog]
  exact labs_sorted

/-- **The distillation gadget as a Clifford circuit** (`STower.Circuit`) on the qubits `DQ R`,
with the syndrome record as its classical output. Its phase flags are those of the all-`0`
record; the feed-forward on the record is `fcirc`. -/
noncomputable def circ : STower.Circuit (Fin 4 → F2) where
  Q := DQ R
  L := DL
  prog := prog
  nodup := by rw [map_fst_prog]; exact labs_nodup
  complete := fun l => by rw [map_fst_prog]; exact mem_labs l
  basis := fun _ => false
  readout := synR
  had := hadF
  ph := phF fun _ => false
  dg := dgF

/-- **The flags of the gadget are causal**: the teleportation correction of the magic state `p`
reads the record of its measurement (stage 5 before stage 6), the `Z`-correction reads the
syndrome (stage 10 before stage 11). -/
theorem causal_circ : Causal (circ (R := R)) (fun _ => hadF) phF rk where
  sorted := prog_sorted
  flags ρ ρ' l h := by
    refine ⟨rfl, ?_⟩
    cases l with
    | sc p => exact h (.mz p) (by simp [rk])
    | zc k =>
      have hs : synR ρ = synR ρ' := funext fun k' => by
        simp only [synR]
        rw [h (.ms k') (by simp [rk])]
      simp only [phF, hs]
    | _ => rfl

/-- **The distillation gadget as a circuit with causal feed-forward** (`MTower.FCircuit`): the
magic qubits are never prepared, they are inputs. -/
noncomputable def fcirc : MTower.FCircuit (Fin 4 → F2) where
  C := circ (R := R)
  had := fun _ => hadF
  ph := phF
  rk := rk
  causal := causal_circ

/-- The Kraus operator of the branch `m` of the gadget with its gates chosen on the record `r`
is the one computed in this file. -/
theorem krausOf_fcirc (F : DL → Fault) (r m : DL → Bool) :
    (reflag (fcirc (R := R)).C ((fcirc (R := R)).had r) ((fcirc (R := R)).ph r) synR).krausOf F m =
      kr F r m prog := rfl

end Circ

/-! ### A concrete instance -/

/-- **The perfect gadget does not vanish**: on perfect magic states, with no faults and all the
records `0`, the amplitude of the all-`0` basis state is `2^{-5/2} · 4 · T(0) ≠ 0`. In
particular the hypotheses of `gadget_output_T` are satisfiable with a nonzero output. -/
theorem gadget_perfect_ne_zero (F : DL → Fault) (hF : ∀ l, NoPauli (F l)) :
    (kr F (fun _ => false) (fun _ => false) prog *ᵥ
      fun τ : DQ R → F2 => ∏ p, gT (τ (.mag p))) (fun _ => 0) ≠ 0 := by
  set m : DL → Bool := fun _ => false
  have hin : (fun z : Q15 → F2 => ∏ p, gT (inputOf (R := R) m (fun _ => 0) z (.mag p))) =
      Clifford.transversalT Q15 *ᵥ fun _ => 1 := by
    funext z
    rw [transversalT_eq_prod, Matrix.mulVec_diagonal, mul_one]
    rfl
  rw [kr_prog_mulVec F m m _ hF (fun _ _ => rfl) Iff.rfl, corrInput_of_rec m m _ fun _ => rfl, hin,
    ite_eq_left ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, kraus_mulVec_transversalT_apply]
  have hs : synR m = 0 := rfl
  have hc : DistillCorrect.corr 0 = 0 := dite_eq_left rfl
  simp [hs, hc, corrPhase, magicStateT_apply, gT_ne_zero]

end DistillCircuit
