/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveLocal
import FTQCLean.FT.Tower.MagicTower

/-!
# A local threshold for Clifford + `T` circuits with encoded magic states

Gottesman, Sections 15.2.2–15.2.3, for the circuits of `MTower`
(`FTQCLean.FT.Tower.MagicTower`): Clifford circuits with causal classical feed-forward on an
input density matrix (magic states on the magic qubits), the `T` gates being injections with an
outcome-controlled `S`. This file builds the local tower of such a circuit: every level `k + 1`
is `FT` of the level `k` (gates chosen on the decoded logical record, the input encoded once
more), with its waits on idle ancillas prepared, placed on reused sites of a line and converted
to two lines of nearest-neighbour qubits.

## What is new compared to `QLocal` and `ULocal`

1. **Inputs on sites** (`transport`). A level of `MTower` carries an input density matrix on its
   qubits, and qubits are placed on reused sites: the data qubits sit on their own sites (the
   occupancy `o₀`), the other qubits share sites with qubits of other gadgets and are prepared
   before they are used. The input of the converted level is the input on the occupants, read on
   their sites, with `|0⟩` on the free sites (`transport σ o₀ ρ = ∑_y K_y ρ K_yᴴ`, the Kraus
   operators `K_y` tracing out the qubits that are not occupants). It is a density matrix
   (`isDensity_transport`), and the expectation of every Pauli operator supported on the
   occupants is that of the Pauli operator read on the sites (`trace_transport_pmat4`).
2. **The Born rule of the conversion on an input** (`bornLawI_conv`): since the Heisenberg
   evolution of the converted circuit is that of the circuit read on the sites
   (`QLocal.sback_progOf`) and is supported on the occupants, the Fourier transform of the
   converted record distribution is that of the circuit (`fhat_recDistI_conv`); with the frame
   lemma for inputs (`MTower.recDistI_shift`) and the frames of the converted circuit
   (`QLocal.exists_frec_conv`) the Pauli faults of a block act as faults of its location.
3. **Waits on idle ancillas** (`fixWith`). `FT(C)` has waits on idle ancilla qubits that are never
   prepared; on reused sites such a wait would act on another qubit. They are turned into
   preparations, keeping the waits on the input-carrying data blocks (`fixP` relative to the data
   qubits `dataF`): this changes no probability on any input (`recDistI_fixWith`, from
   `STower.sback_fixP`), and the resulting circuit acts on the occupants of its sites from the
   data occupancy (`occOK_fixFT`).

## Results

* `MLocal.mtower_statDist_le` (**the local threshold theorem for Clifford + `T` circuits with
  encoded magic states**): under every adversarial local stochastic Pauli noise of rate
  `p ≤ p_loc = 1 / (C(810, 2) A²)` on level `l` (fault patterns that may depend on the logical
  record), the outcome distribution of the local tower is within `T p_loc (p / p_loc) ^ (2 ^ l)` of
  the ideal one. No level reduction is assumed: they are `MTower.ilevelReduction` refined by the
  conversion.
* `MLocal.localize_magic_statDist_le`, `MLocal.localize_magic_toleratesRate`: for every
  Clifford circuit with causal feed-forward on an input density matrix (`MTower.FCircuit`),
  laid out on two lines, every rate `p < 1 / 708971684445` is tolerated, with the physical
  controller of `MTower`; the ideal distribution is `MTower.FCircuit.adaptLaw`.
  `MLocal.isNN_mtower`: every `CNOT` of every level acts on nearest neighbours of two lines.
* `MLocal.tInj_localize`: non-vacuity, the `T` injection `MTower.tInj` (outcome `0` with
  probability `(2 + √2)/4`, impossible for Clifford circuits on stabilizer inputs) under the local
  tower at the rate `10⁻¹²`.

## Restrictions

As `MTower`: the magic states enter as a noiseless input, encoded `l` times (and placed on the
data sites of the lines); no fault-tolerant magic-state preparation is built. Pauli faults
(adversarial local stochastic noise, possibly depending on the logical record), the Steane code,
sequential circuits (only space locality is enforced), two lines of qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Sections 13.2, 14.2–14.7 and 15.2.1–15.2.3, Theorem 10.4.
-/

open Finset Matrix STower CSSTower HTower ATower MTower QLocal LocalBitTower ULocal

open scoped ComplexOrder

namespace MLocal

/-! ### Inputs on sites -/

section Transport

variable {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]

/-- A qubit occupies its site. -/
abbrev Occ (σ : Q → P) (o : P → Option Q) (q : Q) : Prop :=
  o (σ q) = some q

/-- The values of a basis vector of the qubits read on the sites (`0` on a free site). -/
def pushF (o : P → Option Q) (u : Q → F2) (p : P) : F2 :=
  (o p).elim 0 u

omit [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] in
theorem pushF_add (o : P → Option Q) (u v : Q → F2) :
    pushF o (u + v) = pushF o u + pushF o v := by
  funext p
  change (o p).elim 0 (u + v) = (o p).elim 0 u + (o p).elim 0 v
  rcases o p with _ | q
  · simp
  · rfl

omit [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] in
theorem pushF_of_occ {σ : Q → P} {o : P → Option Q} {q : Q} (h : Occ σ o q) (u : Q → F2) :
    pushF o u (σ q) = u q := by
  simp [pushF, h]

omit [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] in
theorem toF_pushV (o : P → Option Q) (u : Q → Bool) : toF (pushV o u) = pushF o (toF u) := by
  funext p
  unfold pushF toF pushV
  rcases o p with _ | q
  · rfl
  · rfl

/-- **The Kraus operators of the transport**: `K_y |u⟩ = |u read on the sites⟩` if `u` takes the
values `y` on the qubits that are not occupants, `0` otherwise. -/
noncomputable def tKraus (σ : Q → P) (o : P → Option Q) (y : {q // ¬ Occ σ o q} → F2) :
    Matrix (P → F2) (Q → F2) ℂ :=
  Matrix.of fun s u => if ∀ q : {q // ¬ Occ σ o q}, u q = y q then
    (if s = pushF o u then 1 else 0) else 0

/-- **The input moved to the sites**: the occupants carry the input, the qubits that are not
occupants are traced out, the free sites are in `|0⟩`. -/
noncomputable def transport (σ : Q → P) (o : P → Option Q) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (P → F2) (P → F2) ℂ :=
  ∑ y, tKraus σ o y * ρ * (tKraus σ o y)ᴴ

variable {σ : Q → P} {o : P → Option Q}

theorem conj_tKraus_apply (M : Matrix (P → F2) (P → F2) ℂ) (y : {q // ¬ Occ σ o q} → F2)
    (u u' : Q → F2) :
    ((tKraus σ o y)ᴴ * M * tKraus σ o y) u u' =
      if (∀ q : {q // ¬ Occ σ o q}, u q = y q) ∧ ∀ q : {q // ¬ Occ σ o q}, u' q = y q then
        M (pushF o u) (pushF o u') else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (pushF o u')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (pushF o u)]
    · simp only [conjTranspose_apply, tKraus, Matrix.of_apply]
      by_cases h1 : ∀ q : {q // ¬ Occ σ o q}, u q = y q <;>
        by_cases h2 : ∀ q : {q // ¬ Occ σ o q}, u' q = y q <;> simp [h1, h2, -Subtype.forall]
    · intro t _ ht
      simp [conjTranspose_apply, tKraus, ht]
    · simp
  · intro s _ hs
    simp [tKraus, hs]
  · simp

theorem sum_conj_tKraus_apply (M : Matrix (P → F2) (P → F2) ℂ) (u u' : Q → F2) :
    (∑ y, (tKraus σ o y)ᴴ * M * tKraus σ o y) u u' =
      if ∀ q : {q // ¬ Occ σ o q}, u q = u' q then M (pushF o u) (pushF o u') else 0 := by
  rw [Matrix.sum_apply]
  simp only [conj_tKraus_apply]
  rw [Finset.sum_eq_single (fun q : {q // ¬ Occ σ o q} => u q)]
  · by_cases h : ∀ q : {q // ¬ Occ σ o q}, u q = u' q
    · rw [ite_eq_left ⟨fun _ => rfl, fun q => (h q).symm⟩, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨-, h2⟩
      exact h fun q => (h2 q).symm
  · intro y _ hy
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    exact hy (funext fun q => (h1 q).symm)
  · simp

omit [DecidableEq P] in
/-- **Double counting on the sites**: summing over the sites the value of their occupants is
summing over the occupants. -/
theorem sum_elim_eq (hWF : WF σ o) (g : Q → F2) :
    ∑ p, (o p).elim 0 g = ∑ q, if Occ σ o q then g q else 0 := by
  have h1 : ∀ p, (o p).elim 0 g = ∑ q, if o p = some q then g q else 0 := by
    intro p
    rcases o p with _ | q₀
    · simp
    · simp
  have h2 : ∀ q, (∑ p, if o p = some q then g q else 0) = if Occ σ o q then g q else 0 := by
    intro q
    rw [Finset.sum_eq_single (σ q)]
    · intro p _ hp
      rw [ite_eq_right]
      intro h
      exact hp (hWF p q h).symm
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => h2 q

omit [DecidableEq Q] [DecidableEq P] in
theorem dot_pushF (hWF : WF σ o) {b : Q → F2} (hb : ∀ q, ¬ Occ σ o q → b q = 0) (v : Q → F2) :
    pushF o b ⬝ᵥ pushF o v = b ⬝ᵥ v := by
  classical
  unfold dotProduct
  have e : ∀ p, pushF o b p * pushF o v p = (o p).elim 0 fun q => b q * v q := by
    intro p
    unfold pushF
    rcases o p with _ | q
    · simp
    · rfl
  simp only [e]
  rw [sum_elim_eq hWF]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · rw [hb q h, zero_mul]

/-- **Pauli operators supported on the occupants, read on the sites, conjugated back by the
transport, are the Pauli operators.** -/
theorem sum_conj_tKraus_pmat (hWF : WF σ o) {a b : Q → F2} (ha : ∀ q, ¬ Occ σ o q → a q = 0)
    (hb : ∀ q, ¬ Occ σ o q → b q = 0) :
    ∑ y, (tKraus σ o y)ᴴ * pmat (pushF o a) (pushF o b) * tKraus σ o y = pmat a b := by
  ext u u'
  rw [sum_conj_tKraus_apply, pmat_apply, pmat_apply, dot_pushF hWF hb]
  by_cases h : u = u' + a
  · have h1 : ∀ q : {q // ¬ Occ σ o q}, u q = u' q := fun q => by
      rw [h, Pi.add_apply, ha q q.property, add_zero]
    have h2 : pushF o u = pushF o u' + pushF o a := by rw [h, pushF_add]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · refine absurd (funext fun q => ?_) h
      by_cases hq : Occ σ o q
      · have := congrFun h2 (σ q)
        rwa [Pi.add_apply, pushF_of_occ hq, pushF_of_occ hq, pushF_of_occ hq] at this
      · rw [Pi.add_apply, ha q hq, add_zero]
        exact h1 ⟨q, hq⟩
    · rfl
    · rfl

theorem trace_transport_mul (ρ : Matrix (Q → F2) (Q → F2) ℂ) (M : Matrix (P → F2) (P → F2) ℂ) :
    trace (transport σ o ρ * M) = trace (ρ * ∑ y, (tKraus σ o y)ᴴ * M * tKraus σ o y) := by
  rw [transport, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The expectation of a Pauli operator supported on the occupants is unchanged by the
transport.** -/
theorem trace_transport_pmat4 (hWF : WF σ o) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (w : PV Q)
    (hS : Supp σ o w.2.1 w.2.2) :
    trace (transport σ o ρ * pmat4 ((w.1, pushV o w.2.1, pushV o w.2.2) : PV P)) =
      trace (ρ * pmat4 w) := by
  unfold pmat4
  simp only [toF_pushV]
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_transport_mul, sum_conj_tKraus_pmat hWF,
    Matrix.mul_smul, Matrix.trace_smul]
  · intro q hq
    simp [toF, (hS q hq).1]
  · intro q hq
    simp [toF, (hS q hq).2]

/-- **The transported input is a density matrix.** -/
theorem isDensity_transport (hWF : WF σ o) {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : IsDensity ρ) :
    IsDensity (transport σ o ρ) where
  psd := Matrix.posSemidef_sum _ fun y _ => hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    have h := trace_transport_pmat4 hWF ρ ((0, 0, 0) : PV Q) fun _ _ => ⟨rfl, rfl⟩
    simp only [pushV_zero] at h
    rwa [pmat4_zero, pmat4_zero, Matrix.mul_one, Matrix.mul_one, hρ.trace_eq] at h

end Transport

/-! ### The Born rule of a conversion on an input -/

section ConvInput

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- **The converted circuit on the transported input has the characters of `D` on its input**
at the flagged locations: the Heisenberg evolution of the converted circuit is that of `D` read
on the sites, supported on the occupants (`QLocal.sback_progOf`), whose expectations the transport
keeps (`trace_transport_pmat4`). -/
theorem fhat_recDistI_conv (hs : SafeWalks σ path) (o₀ : P → Option D.Q) (hWF : WF σ o₀)
    (hocc : OccOK σ o₀ D.prog) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (a : D.L → Bool) :
    fhat (recDistI (conv D σ path) (transport σ o₀ ρ) 0) (extA D σ path a) =
      fhat (recDistI D ρ 0) a := by
  rw [fourier_recDistI, fourier_recDistI]
  obtain ⟨h1, h2⟩ := sback_progOf D σ path a hs D.prog (fun _ h => h) o₀ hWF hocc
    (some (0, 0, 0)) (fun w hw => by
      cases hw
      exact fun _ _ => ⟨rfl, rfl⟩)
  have h0 : (some ((0, 0, 0) : PV D.Q)).map (pushW (finalOcc σ o₀ D.prog)) =
      some ((0, 0, 0) : PV P) := by
    simp only [Option.map_some, pushW, pushV_zero]
  rw [h0] at h1
  have e : STower.Circuit.heis (conv D σ path) 0 (extA D σ path a) =
      (STower.Circuit.heis D 0 a).map (pushW o₀) := h1
  rw [e]
  rcases hW : STower.Circuit.heis D 0 a with _ | w
  · simp [pmatO]
  · exact congrArg Complex.re (trace_transport_pmat4 hWF ρ w (h2 w hW))

/-- The Born rule of the converted circuit with the faults `F'` is that of `D` with the faults `G`,
if `G` has the frame of `F'` on the records of `D`. -/
theorem bornLawI_conv_of_frec [DecidableEq Out] (hs : SafeWalks σ path) (o₀ : P → Option D.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ D.prog) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    {F' : (conv D σ path).L → Fault} {G : D.L → Fault}
    (hfr : ∀ l, STower.Circuit.frec (conv D σ path) F' (mainLab D σ path l) =
      STower.Circuit.frec D G l) :
    bornLawI (conv D σ path) (transport σ o₀ ρ) F' = bornLawI D ρ G := by
  classical
  set g : (Lab D σ path → Bool) → D.L → Bool := fun r' l => r' (mainLab D σ path l)
  set f : (Lab D σ path → Bool) → ℝ := recDistI (conv D σ path) (transport σ o₀ ρ) F'
  let μ : (D.L → Bool) → ℝ := fun r => ∑ r' with g r' = r, f r'
  have hμ : μ = recDistI D ρ G := by
    refine eq_of_fhat_eq fun a => ?_
    have hfr' : g (STower.Circuit.frec (conv D σ path) F') = STower.Circuit.frec D G :=
      funext hfr
    calc fhat μ a = ∑ r', f r' * chiR a (g r') := by
          unfold fhat
          simp only [μ, Finset.sum_mul]
          rw [← Finset.sum_fiberwise Finset.univ g fun r' => f r' * chiR a (g r')]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' hr' => ?_
          rw [(Finset.mem_filter.mp hr').2]
      _ = fhat f (extA D σ path a) := by
          unfold fhat
          simp only [chiR_extA, g]
      _ = chiR a (STower.Circuit.frec D G) * fhat (recDistI D ρ 0) a := by
          simp only [f]
          rw [recDistI_shift (conv D σ path) _ F', fhat_shift, chiR_extA,
            fhat_recDistI_conv D σ path hs o₀ hWF hocc ρ]
          exact congrArg (fun r => chiR a r * _) hfr'
      _ = fhat (recDistI D ρ G) a := by
          rw [recDistI_shift D ρ G, fhat_shift]
  funext x
  rw [bornLawI_eq, bornLawI_eq, ← hμ]
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [μ]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun r' hr' => ?_
    have : (conv D σ path).readout r' = x := by
      change D.readout (g r') = x
      rw [(Finset.mem_filter.mp hr').2, hx]
    exact ite_eq_left this
  · refine Finset.sum_eq_zero fun r' hr' => ?_
    have : (conv D σ path).readout r' ≠ x := by
      change D.readout (g r') ≠ x
      rw [(Finset.mem_filter.mp hr').2]
      exact hx
    simp [this]

/-- **The Born rule of the converted circuit on the transported input**: with the faults `F'`,
it is the Born rule of `D` on its input with faults `G` confined to the locations whose blocks
have faults. -/
theorem bornLawI_conv [DecidableEq Out] (hs : SafeWalks σ path) (o₀ : P → Option D.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ D.prog) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (F' : (conv D σ path).L → Fault) :
    ∃ G : D.L → Fault, (∀ l, G l ≠ 0 → ∃ y : (conv D σ path).L, y.val.1 = l ∧ F' y ≠ 0) ∧
      bornLawI (conv D σ path) (transport σ o₀ ρ) F' = bornLawI D ρ G := by
  obtain ⟨G, hG, hfr⟩ := exists_frec_conv D σ path F' hs o₀ hocc
  exact ⟨G, hG, bornLawI_conv_of_frec D σ path hs o₀ hWF hocc ρ hfr⟩

end ConvInput

/-! ### Waits on idle ancillas -/

section FixT

variable {Out : Type}

/-- **`C` with its waits on qubits outside `T` before their first use turned into
preparations** (`T`: the qubits that carry the input). -/
def fixT (C : STower.Circuit Out) (T : Finset C.Q) : STower.Circuit Out where
  toHCircuit := { C.toHCircuit with
    prog := fixP T C.prog
    nodup := by rw [map_fst_fixP]; exact C.nodup
    complete := fun l => by rw [map_fst_fixP]; exact C.complete l }
  ph := C.ph
  dg := C.dg

/-- **Preparing the idle qubits outside the input changes no probability on any input**, if the
Hadamard and phase gates act on qubits of `S ⊆ T` or prepared ones (`STower.sback_fixP`). -/
theorem recDistI_fixT (C : STower.Circuit Out) (T : Finset C.Q) {S : Set C.Q} (hST : S ⊆ ↑T)
    (hC : PrepFirstH C.gates S C.prog) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) : recDistI (fixT C T) ρ F = recDistI C ρ F := by
  refine eq_of_fhat_eq fun a => ?_
  refine (fourier_recDistI (fixT C T) ρ F a).trans
    (Eq.trans ?_ (fourier_recDistI C ρ F a).symm)
  change (trace (ρ * pmatO (sback C.basis C.had C.ph C.dg a F (fixP T C.prog)
    (some (0, 0, 0))))).re = _
  rw [(sback_fixP C.basis C.had C.ph C.dg a F C.prog S T hST hC).1]
  rfl

/-- The data qubits of `FT(C)`, which carry the encoded input. -/
def dataF (C : STower.Circuit Out) : Finset (FQ C.prog) :=
  Finset.univ.filter fun z => z.1.isLeft

theorem dataS_subset_dataF (C : STower.Circuit Out) :
    dataS C.prog Set.univ ⊆ ↑(dataF C) := by
  rintro z ⟨q, -, hz⟩
  simp [dataF, hz]

/-- **`FT(C)` acts with its Hadamard and phase gates on data qubits or prepared qubits.** -/
theorem prepFirstH_sft_univ (C : STower.Circuit Out) :
    PrepFirstH (sft C).gates (dataS C.prog Set.univ) (sft C).prog := by
  have e : (sft C).gates = ftHad C.prog C.gates :=
    funext fun s => ftHad_or C.prog C.had C.ph s
  rw [e]
  exact prepFirstH_flatMap C.nodup C.gates C.prog Set.univ (prepFirstS_univ _) fun _ h => h

/-- `FT(C)` with its idle ancillas prepared: the circuit placed on reused sites. -/
noncomputable abbrev ftZ (C : STower.Circuit Out) : STower.Circuit Out :=
  fixT (sft C) (dataF C)

theorem recDistI_ftZ (C : STower.Circuit Out) (ρ : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ)
    (F : (sft C).L → Fault) : recDistI (ftZ C) ρ F = recDistI (sft C) ρ F :=
  recDistI_fixT (sft C) (dataF C) (dataS_subset_dataF C) (prepFirstH_sft_univ C) ρ F

/-- `FT(C)` with its idle ancillas prepared acts on data qubits or prepared qubits. -/
theorem prepFirstS_ftZ (C : STower.Circuit Out) :
    PrepFirstS (↑(dataF C) : Set (FQ C.prog)) (ftZ C).prog :=
  prepFirstS_fixP subset_rfl ((prepFirst_flatMap_blockProg C.prog Set.univ
    (prepFirstS_univ _)).mono (dataS_subset_dataF C))

end FixT

/-! ### Placement on reused sites -/

section Slot

variable {Out : Type} {N : ℕ}

/-- **The site of a qubit of `FT(C)`**: the offset `offF` in the block of 70 sites of its region
(`regionF`), the block of a qubit `q` of `C` starting at `70 * pos q` (as `QLocal.slot`, for
`FT(C)` itself). -/
noncomputable def slotM (C : STower.Circuit Out) (pos : C.Q → Fin N) (z : FQ C.prog) :
    Fin (70 * N) :=
  ⟨70 * pos (regionF C.prog (host C) z) + offF C.prog z, by
    have h1 := (pos (regionF C.prog (host C) z)).isLt
    have h2 := offF_lt C.prog z
    omega⟩

variable (C : STower.Circuit Out) (pos : C.Q → Fin N)

theorem slotOK_slotM (hpos : Function.Injective pos) :
    SlotOK (stripσ (slotM C pos)) (ownF C.prog) := fun z z' hne h => by
  have h' := congrArg (fun u : Fin (70 * N) × Bool => (u.1 : ℕ)) h
  exact slot_ownOK C.prog (pos := fun q => (pos q : ℕ)) (fun _ _ e => hpos (Fin.ext e)) hne h'

/-- The occupancy of the sites by the qubits of `S`, if they are on distinct sites. -/
noncomputable def occOn {Q P : Type} (σ : Q → P) (S : Set Q) (p : P) : Option Q := by
  classical
  exact if h : ∃ q ∈ S, σ q = p then some h.choose else none

theorem occOn_apply {Q P : Type} {σ : Q → P} {S : Set Q} (hσ : Set.InjOn σ S) {q : Q}
    (hq : q ∈ S) : occOn σ S (σ q) = some q := by
  have h : ∃ q' ∈ S, σ q' = σ q := ⟨q, hq, rfl⟩
  simp only [occOn, dite_eq_left h, Option.some.injEq]
  exact hσ h.choose_spec.1 hq h.choose_spec.2

theorem wf_occOn {Q P : Type} (σ : Q → P) (S : Set Q) : WF σ (occOn σ S) := by
  intro p q h
  simp only [occOn] at h
  split_ifs at h with hp
  cases h
  exact hp.choose_spec.2

/-- The data qubits of `FT(C)` on its reused sites. -/
noncomputable abbrev dataOcc : Fin (70 * N) × Bool → Option (FQ C.prog) :=
  occOn (stripσ (slotM C pos)) ↑(dataF C)

theorem ownF_data {z : FQ C.prog} (hz : z ∈ dataF C) : ownF C.prog z = none := by
  obtain ⟨b, i⟩ := z
  rcases b with q | b
  · rfl
  · simp [dataF] at hz

/-- **The data qubits of `FT(C)` are on distinct sites.** -/
theorem injOn_slotM (hpos : Function.Injective pos) :
    Set.InjOn (stripσ (slotM C pos)) ↑(dataF C) := by
  intro z hz z' hz' h
  by_contra hne
  obtain ⟨ω, -, hω, -, -⟩ := slotOK_slotM C pos hpos z z' hne h
  rw [ownF_data C (Finset.mem_coe.mp hz)] at hω
  cases hω

/-- **Every location of `FT(C)` with its idle ancillas prepared acts on the occupants of its
reused sites**, from the occupancy by the data qubits. -/
theorem occOK_ftZ (hpos : Function.Injective pos) :
    OccOK (stripσ (slotM C pos)) (dataOcc C pos) (ftZ C).prog := by
  refine occOK_of_own (own := ownF C.prog) (tag := tagS C.prog) (slotOK_slotM C pos hpos) _ _
    ↑(dataF C) ∅ none (prepFirstS_ftZ C) ?_ (fun z hz _ => occOn_apply (injOn_slotM C pos hpos) hz)
    fun z hz ω hω => ?_
  · have h := ownOK_ftProg C.prog C.nodup
    rw [← map_supp_fixP (dataF C) (ftProg C.prog)] at h
    exact h
  · rw [ownF_data C (Finset.mem_coe.mp hz)] at hω
    cases hω

/-- **The range of `FT(C)` on reused sites**: at most `70 r + 69` if `C` has range `r`. -/
theorem rangeOK_ftZ {r : ℕ} (hr : RangeOK pos C.prog r) :
    RangeOK (slotM C pos) (ftZ C).prog (70 * r + 69) := by
  intro x hx u hu v hv
  obtain ⟨x', hx', hs⟩ := mem_fixP_supp hx
  have hu' : u ∈ x'.2.supp := by rw [hs]; exact hu
  have hv' : v ∈ x'.2.supp := by rw [hs]; exact hv
  obtain ⟨y, hy, hreg⟩ := region_ftProg C.prog (fun x hx => host_mem C hx) hx'
  have h := hr y hy _ (hreg u hu') _ (hreg v hv')
  have h1 := offF_lt C.prog u
  have h2 := offF_lt C.prog v
  have key : ∀ a b oa ob : ℕ, oa < 70 → ob < 70 → a - b + (b - a) ≤ r →
      (70 * a + oa) - (70 * b + ob) + ((70 * b + ob) - (70 * a + oa)) ≤ 70 * r + 69 := by
    intros; omega
  exact key _ _ _ _ h1 h2 h

theorem length_blockOps_ftZ {r : ℕ} (hr : RangeOK pos C.prog r) :
    ∀ x ∈ (ftZ C).prog, (blockOps (stripσ (slotM C pos)) (stripW (slotM C pos)) x.2).length ≤
      blockA r := by
  intro x hx
  refine length_blockOps_le _ _ _ fun a b hab hxe => ?_
  rw [length_stripW]
  have := rangeOK_ftZ C pos hr x hx a (by simp [hxe, Op.supp]) b (by simp [hxe, Op.supp])
  omega

end Slot

/-! ### Converted levels on an input -/

section ConvLevel

variable {Out : Type} {A : FCircuit Out} {P : Type} [Fintype P] [DecidableEq P]

/-- **A level of `MTower` converted to the sites `P`**: as `ULocal.convLevel`, the input moved to
the sites from the occupancy `o` (`transport`). -/
noncomputable def convI (lv : ILevel A) (σ : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P)
    (o : P → Option lv.B.Q) : ILevel A where
  B := conv lv.B σ path
  hadK κ y := if y.val.2.1 then lv.hadK κ y.val.1 else false
  phK κ y := if y.val.2.1 then lv.phK κ y.val.1 else false
  roK κ r := lv.roK κ fun l => r (mainLab lv.B σ path l)
  own y := lv.own y.val.1
  inp := transport σ o lv.inp

/-- **The slices of a converted level are the conversions of the slices.** -/
theorem slice_convI (lv : ILevel A) (σ : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P)
    (o : P → Option lv.B.Q) (κ : A.C.L → Bool) :
    conv (lv.slice κ) σ path = (convI lv σ path o).slice κ :=
  conv_reflag lv.B (lv.hadK κ) (lv.phK κ) (lv.roK κ) σ path

omit [Fintype P] [DecidableEq P] in
/-- Equal circuits have equal Born rules on equal inputs. -/
theorem bornLawI_of_eq {Out' : Type} [DecidableEq Out'] {C C' : STower.Circuit Out'}
    (h : C = C') (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (ρ' : Matrix (C'.Q → F2) (C'.Q → F2) ℂ)
    (hρ : HEq ρ ρ') (F : C.L → Fault) (F' : C'.L → Fault) (hF : HEq F F') :
    bornLawI C ρ F = bornLawI C' ρ' F' := by
  subst h
  cases hρ
  cases hF
  rfl

/-- **A converted program is sorted** if the program is. -/
theorem pairwise_conv {Out' : Type} (D : STower.Circuit Out') (σ : D.Q → P)
    (path : D.Q → D.Q → List P) (rk : D.L → ℕ)
    (hs : D.prog.Pairwise fun x y => rk x.1 ≤ rk y.1) :
    (conv D σ path).prog.Pairwise fun x y => rk x.1.val.1 ≤ rk y.1.val.1 := by
  have h : (D.prog.flatMap (rawBlock σ path)).Pairwise fun x y => rk x.1.1 ≤ rk y.1.1 := by
    refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun hy hy' _ => ?_)
        (List.pairwise_of_forall fun _ _ => trivial)
      rw [fst_of_mem_rawBlock hy, fst_of_mem_rawBlock hy']
    · refine hs.imp_of_mem fun {x x'} _ _ h y hy y' hy' => ?_
      rw [fst_of_mem_rawBlock hy, fst_of_mem_rawBlock hy']
      exact h
  rw [← map_progOf D σ path D.prog (fun _ h => h)] at h
  exact (List.pairwise_map (f := fun y : Lab D σ path × Op P =>
    ((y.1 : D.L × Bool × ℕ), y.2))).mp h

/-- **A converted good level is good**, its input a density matrix if the occupancy is
well formed. -/
theorem igood_convI {lv : ILevel A} (hg : IGood A lv) (σ : lv.B.Q → P)
    (path : lv.B.Q → lv.B.Q → List P) {o : P → Option lv.B.Q} (hWF : WF σ o) :
    IGood A (convI lv σ path o) where
  flags κ κ' s h := by
    obtain ⟨h1, h2⟩ := hg.flags κ κ' s.val.1 h
    refine ⟨?_, ?_⟩
    · change (if s.val.2.1 then lv.hadK κ s.val.1 else false) =
        (if s.val.2.1 then lv.hadK κ' s.val.1 else false)
      rw [h1]
    · change (if s.val.2.1 then lv.phK κ s.val.1 else false) =
        (if s.val.2.1 then lv.phK κ' s.val.1 else false)
      rw [h2]
  sorted := pairwise_conv lv.B σ path (fun l => A.rk (lv.own l)) hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := hg.ro κ κ' _ _ i hκ fun t ht => hρ (mainLab lv.B σ path t) ht
  inp := isDensity_transport hWF hg.inp

variable [Fintype Out] [DecidableEq Out]

/-- **The converted level with record-dependent faults on the transported input is the level
with record-dependent faults confined to the faulty blocks** (`bornLawI_conv` on every slice). -/
theorem exists_convI_law (lv : ILevel A) (hg : IGood A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) (o₀ : P → Option lv.B.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ lv.B.prog) {Φ : Finset (convI lv σ path o₀).B.L}
    (G : (anoisyI (convI lv σ path o₀) (igood_convI hg σ path hWF)).Real Φ) :
    ∃ G' : (A.C.L → Bool) → lv.B.L → Fault,
      (∀ κ l, l ∉ Φ.image (fun y => y.val.1) → G' κ l = 0) ∧
      ∀ κ, bornLawI (lv.slice κ) lv.inp (G' κ) =
        bornLawI ((convI lv σ path o₀).slice κ) (convI lv σ path o₀).inp (G.val κ) := by
  have hS : ∀ κ, ∃ G' : lv.B.L → Fault, (∀ l, l ∉ Φ.image (fun y => y.val.1) → G' l = 0) ∧
      bornLawI (lv.slice κ) lv.inp G' =
        bornLawI ((convI lv σ path o₀).slice κ) (convI lv σ path o₀).inp (G.val κ) := by
    intro κ
    obtain ⟨G', hG', h⟩ := bornLawI_conv (lv.slice κ) σ path hs o₀ hWF hocc lv.inp (G.val κ)
    refine ⟨G', fun l hl => ?_, h.symm.trans (bornLawI_of_eq (slice_convI lv σ path o₀ κ)
      _ _ HEq.rfl (G.val κ) (G.val κ) HEq.rfl)⟩
    by_contra hne
    obtain ⟨y, hy, hFy⟩ := hG' l hne
    by_cases hΦ : y ∈ Φ
    · exact hl (Finset.mem_image.mpr ⟨y, hΦ, hy⟩)
    · exact hFy (G.property.1 κ y hΦ)
  choose G' hG' hlaw using hS
  exact ⟨G', hG', hlaw⟩

/-- **The conversion of a level on an input as a location refinement.** -/
noncomputable def convRefI (lv : ILevel A) (hg : IGood A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) (o₀ : P → Option lv.B.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ lv.B.prog) :
    LocationRefinement (anoisyI (convI lv σ path o₀) (igood_convI hg σ path hWF))
      (anoisyI lv hg) where
  parent y := y.val.1
  sim {Φ} G := by
    obtain ⟨G', hG', hlaw⟩ := exists_convI_law lv hg hs o₀ hWF hocc G
    have he : lv.lawG G' = (convI lv σ path o₀).lawG G.val := by
      funext x
      simp only [ILevel.lawG, hlaw]
    exact ⟨⟨G', hG', he ▸ G.property.2⟩, he⟩

/-- **The conversion keeps the ideal outcome distribution.** -/
theorem anoisyI_convI_ideal (lv : ILevel A) (hg : IGood A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) (o₀ : P → Option lv.B.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ lv.B.prog) :
    (anoisyI (convI lv σ path o₀) (igood_convI hg σ path hWF)).ideal = (anoisyI lv hg).ideal := by
  have h0 : ∀ κ l, l ∉ (∅ : Finset (convI lv σ path o₀).B.L) →
      (fun _ _ => (0 : Fault) : (A.C.L → Bool) → (convI lv σ path o₀).B.L → Fault) κ l = 0 :=
    fun _ _ _ => rfl
  have hp : IsProbDist ((convI lv σ path o₀).lawG fun _ _ => 0) :=
    (anoisyI (convI lv σ path o₀) (igood_convI hg σ path hWF)).isProbDist_ideal
  obtain ⟨r', hr'⟩ := (convRefI lv hg hs o₀ hWF hocc).sim (Φ := ∅) ⟨fun _ _ => 0, h0, hp⟩
  rw [← (anoisyI (convI lv σ path o₀) (igood_convI hg σ path hWF)).out_empty
    ⟨fun _ _ => 0, h0, hp⟩]
  exact hr'.symm.trans ((anoisyI lv hg).out_eq_ideal r' (Finset.image_empty _))

end ConvLevel

/-! ### One step of the local tower -/

section Step

variable {Out : Type} {A : FCircuit Out}

/-- **`FT` of a level with its idle ancillas prepared**: the level whose conversion to two lines
is the next local level (the input encoded once more, on the data qubits). -/
noncomputable def stepM (lv : ILevel A) : ILevel A where
  B := ftZ lv.B
  hadK := lv.next.hadK
  phK := lv.next.phK
  roK := lv.next.roK
  own := lv.next.own
  inp := lv.next.inp

theorem igood_stepM {lv : ILevel A} (hg : IGood A lv) : IGood A (stepM lv) where
  flags := hg.next.flags
  sorted := pairwise_fixP (P := lv.next.B.prog) (fun l => A.rk (lv.next.own l)) (dataF lv.B)
    hg.next.sorted
  ro := hg.next.ro
  inp := hg.next.inp

/-- **Preparing the idle ancillas of the next level changes no probability** on its input. -/
theorem bornLawI_stepM (lv : ILevel A) (κ : A.C.L → Bool) (F : lv.next.B.L → Fault) :
    bornLawI ((stepM lv).slice κ) (stepM lv).inp F = bornLawI (lv.next.slice κ) lv.next.inp F := by
  funext x
  have h := recDistI_ftZ (lv.slice κ) lv.next.inp F
  change (∑ r, if (lv.next.slice κ).readout r = x then
      recDistI (ftZ (lv.slice κ)) lv.next.inp F r else 0) =
    ∑ r, if (lv.next.slice κ).readout r = x then recDistI (lv.next.slice κ) lv.next.inp F r else 0
  exact Finset.sum_congr rfl fun r _ =>
    congrArg (fun f => if (lv.next.slice κ).readout r = x then f r else 0) h

variable {N : ℕ}

/-- **The next local level**: `FT` of the level with its idle ancillas prepared, on reused sites
(`slotM`), converted to two lines, the encoded input moved to the sites of the data qubits. -/
noncomputable abbrev stepConv (lv : ILevel A) (pos : lv.B.Q → Fin N) : ILevel A :=
  convI (stepM lv) (stripσ (slotM lv.B pos)) (stripW (slotM lv.B pos)) (dataOcc lv.B pos)

theorem igood_stepConv {lv : ILevel A} (hg : IGood A lv) (pos : lv.B.Q → Fin N) :
    IGood A (stepConv lv pos) :=
  igood_convI (igood_stepM hg) _ _ (wf_occOn _ _)

variable [Fintype Out] [DecidableEq Out]

/-- **The location refinement of a local step**: the next local level refines `FT` of the level
on the encoded input (`bornLawI_conv` and `bornLawI_stepM` on every slice). -/
noncomputable def stepRefM (lv : ILevel A) (hg : IGood A lv) (pos : lv.B.Q → Fin N)
    (hpos : Function.Injective pos) :
    LocationRefinement (anoisyI (stepConv lv pos) (igood_stepConv hg pos))
      (anoisyI lv.next hg.next) where
  parent y := y.val.1
  sim {Φ} G := by
    obtain ⟨G', hG', hlaw⟩ := exists_convI_law (stepM lv) (igood_stepM hg) (safeWalks_strip _)
      _ (wf_occOn _ _) (occOK_ftZ lv.B pos hpos) G
    have hlaw' : ∀ κ, bornLawI (lv.next.slice κ) lv.next.inp (G' κ) =
        bornLawI ((stepConv lv pos).slice κ) (stepConv lv pos).inp (G.val κ) :=
      fun κ => (bornLawI_stepM lv κ (G' κ)).symm.trans (hlaw κ)
    have he : lv.next.lawG G' = (stepConv lv pos).lawG G.val := by
      funext x
      simp only [ILevel.lawG, hlaw']
    exact ⟨⟨G', hG', he ▸ G.property.2⟩, he⟩

/-- **The blocks of a local step have at most `7 (70 r + 70) + 1` locations** if the level has
range `r`. -/
theorem card_fiber_stepRefM_le (lv : ILevel A) (hg : IGood A lv) (pos : lv.B.Q → Fin N)
    (hpos : Function.Injective pos) {r : ℕ} (hr : RangeOK pos lv.B.prog r)
    (L : lv.next.B.L) : #((stepRefM lv hg pos hpos).fiber L) ≤ blockA r :=
  card_fiber_refinement_le (stepM lv).B (stripσ (slotM lv.B pos)) (stripW (slotM lv.B pos))
    (safeWalks_strip _) _ (wf_occOn _ _) (occOK_ftZ lv.B pos hpos)
    (length_blockOps_ftZ lv.B pos hr) L

end Step

/-! ### The local tower -/

section Tower

variable {Out : Type} {A : FCircuit Out}

variable (A) in
/-- **A level of `MTower` with its qubits on distinct sites of a line.** -/
structure MPlaced where
  /-- The level. -/
  lv : ILevel A
  /-- The level is good (its input a density matrix). -/
  good : IGood A lv
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a qubit. -/
  pos : lv.B.Q → Fin N
  /-- Distinct qubits have distinct sites. -/
  inj : Function.Injective pos

/-- **One level of the local tower on an encoded input** (`stepConv`); its sites are numbered
by `stripPos`. -/
noncomputable def MPlaced.step (X : MPlaced A) : MPlaced A where
  lv := stepConv X.lv X.pos
  good := igood_stepConv X.good X.pos
  N := 2 * (70 * X.N)
  pos := stripPos (70 * X.N)
  inj := (stripPos (70 * X.N)).injective

/-- **The local tower of a circuit with feed-forward on an input** (Gottesman, Sections
15.2.2–15.2.3, with the encoded magic states of Section 13.2). -/
noncomputable def mtower (X : MPlaced A) : ℕ → MPlaced A
  | 0 => X
  | k + 1 => (mtower X k).step

/-- **Every level `k ≥ 1` has range at most `2`**, every level at most `max r₀ 2`. -/
theorem rangeOK_mtower (X : MPlaced A) {r₀ : ℕ} (h0 : RangeOK X.pos X.lv.B.prog r₀) (k : ℕ) :
    RangeOK (mtower X k).pos (mtower X k).lv.B.prog (max r₀ 2) := by
  cases k with
  | zero => exact fun x hx u hu v hv => (h0 x hx u hu v hv).trans (le_max_left _ _)
  | succ k =>
    exact fun x hx u hu v hv => (rangeOK_conv_strip (stepM (mtower X k).lv).B
      (slotM (mtower X k).lv.B (mtower X k).pos) x hx u hu v hv).trans (le_max_right _ _)

/-- **Every two-qubit location of every level `k ≥ 1` acts on nearest neighbours of two
lines.** -/
theorem isNN_mtower (X : MPlaced A) (k : ℕ) :
    ∀ x ∈ (mtower X (k + 1)).lv.B.prog, ∀ u v h, x.2 = .cnot u v h →
      StripNN (N := 70 * (mtower X k).N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out]

/-- The level reduction from the level `k + 1` of the local tower to the level `k`: the level
reduction of `MTower` (on encoded inputs) refined by the local step. -/
noncomputable def mRed (X : MPlaced A) (k : ℕ) :
    LevelReduction (anoisyI (mtower X (k + 1)).lv (mtower X (k + 1)).good)
      (anoisyI (mtower X k).lv (mtower X k).good) :=
  (ilevelReduction (mtower X k).lv (mtower X k).good).refine
    (stepRefM (mtower X k).lv (mtower X k).good (mtower X k).pos (mtower X k).inj)

variable {I : Type} [Fintype I]

/-- **The local threshold theorem for Clifford + `T` circuits with encoded magic states**
(Gottesman, Sections 15.2.2–15.2.3 with Section 13.2). Let `X` be a good level of `MTower`
placed on distinct sites of a line with range at most `r₀`, and `p ≤ p_loc = 1 / (C(810, 2) A²)`,
`A = 7 (70 max r₀ 2 + 70) + 1`. Under every adversarial local stochastic Pauli noise of rate at
most `p` on the level `l` of the local tower (fault patterns that may depend on the logical
record), the outcome distribution is within `T p_loc (p / p_loc) ^ (2 ^ l)` of the ideal one of
`X` (`T` locations). No level reduction is assumed. -/
theorem mtower_statDist_le (X : MPlaced A) {r₀ : ℕ} (h0 : RangeOK X.pos X.lv.B.prog r₀) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate (localConst r₀) 1) (l : ℕ)
    (ν : AdvNoise (anoisyI (mtower X l).lv (mtower X l).good) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (anoisyI X.lv X.good).ideal ≤ Fintype.card X.lv.B.L *
      (thresholdRate (localConst r₀) 1 * (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l)) := by
  have h := tvDist_le_thresholdRate_pow (Loc := fun k => (mtower X k).lv.B.L)
    (fun k => anoisyI (mtower X k).lv (mtower X k).good) (localConst_pos r₀) one_ne_zero hp0 hp
    (fun k q hq _ => (mRed X k).levelReduces fun L => ?_) l ν hν
  · simp only [Nat.reduceAdd] at h
    exact h
  · calc (mRed X k).enumerator L q
        ≤ (ilevelReduction (mtower X k).lv (mtower X k).good).enumerator L
          (blockA (max r₀ 2) * q) :=
          LocationRefinement.enumerator_refine_le _ _
            (card_fiber_stepRefM_le _ _ _ _ (rangeOK_mtower X h0 k)) hq L
      _ ≤ (810 : ℕ).choose (1 + 1) * (blockA (max r₀ 2) * q) ^ (1 + 1) :=
          (ilevelReduction (mtower X k).lv (mtower X k).good).enumerator_le_choose_mul
            (E := (wir (mtower X k).lv.B.nodup).exRec (Le := Bool × HLoc)
              (Lg := fun _ => HLoc) L fun _ => false) subset_rfl
            (card_exRec_le (mtower X k).lv.B.toHCircuit.toCircuit L _) (by positivity)
      _ = localConst r₀ * q ^ (1 + 1) := by unfold localConst; ring

/-- **The local threshold on encoded magic states, physical form**: the fault pattern `F i` with
probability `w i` (`ν`, adversarial local stochastic of rate at most `p ≤ p_loc`), the controller
decoding the logical record in time order and applying the gates chosen on it. -/
theorem mtower_physLaw_statDist_le (X : MPlaced A) {r₀ : ℕ} (h0 : RangeOK X.pos X.lv.B.prog r₀)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate (localConst r₀) 1) (l : ℕ)
    (ν : AdvNoise (snoisy (mtower X l).lv.B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (mtower X l).lv.physLaw (ν.real i).val x)
        (anoisyI X.lv X.good).ideal ≤ Fintype.card X.lv.B.L *
      (thresholdRate (localConst r₀) 1 * (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l)) := by
  have hg := (mtower X l).good
  let ν' : AdvNoise (anoisyI (mtower X l).lv hg) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [ILevel.lawG_const hg]; exact ILevel.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := mtower_statDist_le X h0 hp0 hp l ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anoisyI_out_const (mtower X l).lv hg (ν'.real i) (ν.real i).val rfl]

end Tower

/-! ### Any circuit with feed-forward on an input, laid out on two lines -/

section Localize

variable {Out : Type} {A : FCircuit Out} {N : ℕ}

variable (A) in
/-- **A circuit with feed-forward on the input `ρ` laid out on two lines** as the logical level
of the local tower: the qubit `q` on the site `pos q` of the bottom line (carrying its part of
the input), the walks of its `CNOT`s on the top line (in `|0⟩`). -/
noncomputable def mlocalized {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (pos : A.C.Q → Fin N) : MPlaced A where
  lv := convI (ilevel0 A ρ) (stripσ pos) (stripW pos) (occInj (stripσ pos))
  good := igood_convI (igood_level0 hρ) _ _ (wf_occInj _)
  N := 2 * N
  pos := stripPos N
  inj := (stripPos N).injective

theorem rangeOK_mlocalized {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (pos : A.C.Q → Fin N) :
    RangeOK (mlocalized A hρ pos).pos (mlocalized A hρ pos).lv.B.prog 2 :=
  rangeOK_conv_strip (ilevel0 A ρ).B pos

/-- The logical level on two lines acts with nearest-neighbour `CNOT`s. -/
theorem isNN_mlocalized {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (pos : A.C.Q → Fin N) :
    ∀ x ∈ (mlocalized A hρ pos).lv.B.prog, ∀ u v h, x.2 = .cnot u v h →
      StripNN (N := N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out]

/-- **The layout on two lines keeps the ideal outcome distribution**: it is the adaptive Born law
of the circuit on its input. -/
theorem mlocalized_ideal {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (pos : A.C.Q → Fin N) (hpos : Function.Injective pos) :
    (anoisyI (mlocalized A hρ pos).lv (mlocalized A hρ pos).good).ideal = A.adaptLaw ρ := by
  rw [← anoisyI_level_zero_ideal hρ]
  exact anoisyI_convI_ideal (ilevel0 A ρ) (igood_level0 hρ) (safeWalks_strip pos) _
    (wf_occInj _) (occOK_inj (stripσ_injective hpos) _ _ (occInj_apply (stripσ_injective hpos)))

variable {I : Type} [Fintype I]

/-- **The local threshold for Clifford + `T` circuits with encoded magic states, explicit
bound** (Gottesman, Sections 13.2 and 15.2.2–15.2.3): lay a Clifford circuit with causal
feed-forward on an input density matrix `ρ` (magic states on its magic qubits) out on two lines,
its qubits anywhere on the line (`pos` injective), and build the local tower, the input encoded
once per level. Under every adversarial local stochastic Pauli noise of rate
`p ≤ p_loc = 1 / 708971684445` on the level `l`, the physical outcome distribution (the
controller decoding in time order and applying the gates chosen on the decoded record) is within
`T p_loc (p / p_loc)^(2^l)` of the adaptive Born law of the circuit on `ρ`, `T` the number of
locations of the circuit on two lines. Every `CNOT` of every level acts on nearest neighbours of
two lines (`isNN_mlocalized`, `isNN_mtower`). -/
theorem localize_magic_statDist_le {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (pos : A.C.Q → Fin N) (hpos : Function.Injective pos) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 708971684445) (l : ℕ)
    (ν : AdvNoise (snoisy (mtower (mlocalized A hρ pos) l).lv.B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (mtower (mlocalized A hρ pos) l).lv.physLaw
        (ν.real i).val x)
        (A.adaptLaw ρ) ≤ Fintype.card (mlocalized A hρ pos).lv.B.L *
      (1 / 708971684445 * (p / (1 / 708971684445)) ^ (2 ^ l)) := by
  have h := mtower_physLaw_statDist_le (mlocalized A hρ pos) (rangeOK_mlocalized hρ pos) hp0
    (by rwa [thresholdRate_localConst_two]) l ν hν
  rwa [thresholdRate_localConst_two, mlocalized_ideal hρ pos hpos] at h

/-- **The local threshold `p_loc` for Clifford + `T` circuits with encoded magic states**: every
rate `p < 1 / 708971684445` is tolerated by the local tower. -/
theorem localize_magic_toleratesRate {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) (pos : A.C.Q → Fin N) (hpos : Function.Injective pos) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 1 / 708971684445) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (anoisyI (mtower (mlocalized A hρ pos) l).lv
        (mtower (mlocalized A hρ pos) l).good) I,
        (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out (A.adaptLaw ρ) ≤ ε := by
  set θ : ℝ := 1 / 708971684445 with hθ
  have hθ0 : 0 < θ := by norm_num [hθ]
  have hq : p / θ < 1 := (div_lt_one hθ0).mpr hp
  have hq0 : 0 ≤ p / θ := div_nonneg hp0 hθ0.le
  set T : ℝ := (Fintype.card (mlocalized A hρ pos).lv.B.L : ℝ)
  have hT : (0 : ℝ) ≤ T * θ := by positivity
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < T * θ + 1)) hq
  refine ⟨n, fun l hl ν hν => ?_⟩
  have h := mtower_statDist_le (mlocalized A hρ pos) (rangeOK_mlocalized hρ pos) hp0
    (by rw [thresholdRate_localConst_two]; exact hp.le) l ν hν
  rw [thresholdRate_localConst_two, mlocalized_ideal hρ pos hpos] at h
  refine h.trans ?_
  have h1 : (p / θ) ^ (2 ^ l) ≤ (p / θ) ^ n :=
    pow_le_pow_of_le_one hq0 hq.le ((Nat.lt_two_pow_self).le.trans' hl |>.trans le_rfl)
  calc T * (θ * (p / θ) ^ (2 ^ l)) = (T * θ) * (p / θ) ^ (2 ^ l) := by ring
    _ ≤ (T * θ + 1) * (ε / (T * θ + 1)) := by
      gcongr
      · linarith
      · exact h1.trans hn.le
    _ = ε := by field_simp

end Localize

/-! ### The `T` injection under the local tower (non-vacuity) -/

/-- **The `T` injection under the local tower** (non-vacuity): `MTower.tInj` (a magic state
`T |+⟩` injected into `|+⟩`, the `S` correction controlled by the outcome, `X` measurement) on
its magic input `MTower.rhoA`, laid out on two lines, has its outcome distribution tending to
`((2 + √2)/4, (2 - √2)/4)` (impossible for Clifford circuits on stabilizer inputs) at the rate
`10⁻¹²`, the controller decoding in time order. -/
theorem tInj_localize :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (anoisyI (mtower (mlocalized tInj isDensity_rhoA id) l).lv
        (mtower (mlocalized tInj isDensity_rhoA id) l).good) Unit,
        (∀ L, ν.rate L ≤ 1 / 10 ^ 12) →
        totalVariationDistance ν.out (fun x : Bool =>
          if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ ε := by
  have h := localize_magic_toleratesRate (A := tInj) (I := Unit) (N := 2) isDensity_rhoA id
    Function.injective_id (p := 1 / 10 ^ 12) (by norm_num) (by norm_num)
  rwa [tInj_adaptLaw] at h

end MLocal
