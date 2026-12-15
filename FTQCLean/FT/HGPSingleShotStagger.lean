/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExtractionSchedule
import FTQCLean.FT.HGPConstantOverheadMain

/-!
# Staggered syndrome extraction: one block in `s` at a time

Gottesman's constant-overhead scheme does not extract the syndromes of all blocks at once: it
extracts on a fraction `1 / s` of the blocks at a time, so that the syndrome ancillas exist only
for those blocks (`arXiv:1310.2984v3`, Section 7, eq. (39)). The total overhead is then
`(1 + O(1 / s)) / R`, which is below `η / R` for any `η > 1` once `s` is large, at the price of a
threshold that depends on `η` through `s`.

This file defines that schedule for the block architecture of `FTQCLean.FT.SingleShotBlocks`.
Every block `i` is given a slot `slot i < s`, and a per-block schedule `τ₀ : C → Q → Fin S₀` is
run, for block `i`, in the time steps `[slot i · S₀, (slot i + 1) · S₀)` of a round of depth
`s · S₀`:

  `stagger slot τ₀ (i, j) (i', q) = slot i · S₀ + τ₀ j q`.

The standard choice is `slot i = i mod s` (`modSlot`); then at most `⌈B / s⌉` blocks share a slot
(`card_filter_modSlot_le`).

* The staggered schedule is valid (every ancilla and every data qubit is in at most one CNOT per
  time step) whenever `τ₀` is (`ExtractionSchedule.Valid.stagger`); valid `τ₀` of depth
  `a + d - 1` exist by greedy edge colouring (`ExtractionSchedule.exists_valid_stagger`).
* All CNOTs of the ancillas of block `i` lie in its slot (`stagger_mem_slot`): these ancillas are
  needed only during slot `slot i` of each round. `FTQCLean.FT.HGPSingleShotSpace` counts the
  qubits alive at a time from this.
* No new probabilistic statement is needed: the failure bound `TeleMeasBound` of
  `FTQCLean.FT.HGPSingleShotTeleport` quantifies over every schedule of every depth `S`, so it
  holds for the staggered schedule of depth `s · S₀` (`SingleShotCSS.TeleMeasBound.staggered`),
  below the threshold `p_comp(D, 2, 2, s · S₀, s', K')`, which is positive
  (`SingleShotCSSFamily.staggered_teleport`). The threshold decreases with `s` through
  `extK (2 D) (s · S₀)`, the number of extraction locations a spacetime bit can be reached from:
  a longer round leaves every data qubit idle for more time steps. This is the source's `p_T(η)`.

**Scope restriction (bare ancillas with hooks):** the extraction circuits are those of the
engine, one bare ancilla per check with hook errors (`FTQCLean.FT.ConstantOverheadCSS`), not the
Shor cat-state ancillas whose count `r' (n - k) / s` enters Gottesman's eq. (37). The two sectors
are separate bit-flip models with their own schedules `τX`, `τZ` of depth `s · S₀`; a joint
interleaving of the `X`- and `Z`-type CNOTs inside one slot is not formalized (as in
`FTQCLean.FT.ConstantOverheadCSS`, Restrictions).

## Main definitions

* `ExtractionSchedule.stagger`: the staggered schedule.
* `ExtractionSchedule.modSlot`: the slot `i mod s` of block `i`.

## Main statements

* `ExtractionSchedule.stagger_mem_slot`, `ExtractionSchedule.card_filter_modSlot_le`.
* `ExtractionSchedule.Valid.stagger`, `ExtractionSchedule.exists_valid_stagger`,
  `HGPSSF.exists_valid_stagger_hgpHX`.
* `SingleShotCSS.TeleMeasBound.staggered`: the engine's bound for the staggered schedules.
* `SingleShotCSSFamily.staggered_teleport`: the block architecture with staggered extraction,
  for any `SingleShotCSSFamily`, with its positive threshold.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 7, eqs. (37)–(39);
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace ExtractionSchedule

variable {β C Q : Type*}

/-- `i S₀ + k < s S₀` for `i < s` and `k < S₀`. -/
theorem slot_mul_add_lt {s S₀ i k : ℕ} (hi : i < s) (hk : k < S₀) : i * S₀ + k < s * S₀ :=
  calc i * S₀ + k < (i + 1) * S₀ := by rw [add_mul, one_mul]; omega
    _ ≤ s * S₀ := Nat.mul_le_mul_right _ hi

/-- **The staggered schedule** (Gottesman, arXiv:1310.2984, Section 7, eq. (39)). Block `i`
runs the per-block schedule `τ₀` in its slot: the CNOT between data qubit `q` and the ancilla of
check `j` of block `i` is at the time step `slot i · S₀ + τ₀ j q` of a round of depth `s · S₀`.
The schedule of a check on a qubit of another block is irrelevant (`bdiag` vanishes there); it is
defined by the same formula. -/
def stagger {s S₀ : ℕ} (slot : β → Fin s) (τ₀ : C → Q → Fin S₀) :
    β × C → β × Q → Fin (s * S₀) :=
  fun a q => ⟨(slot a.1 : ℕ) * S₀ + τ₀ a.2 q.2, slot_mul_add_lt (slot a.1).isLt (τ₀ a.2 q.2).isLt⟩

@[simp] theorem stagger_val {s S₀ : ℕ} (slot : β → Fin s) (τ₀ : C → Q → Fin S₀) (a : β × C)
    (q : β × Q) : (stagger slot τ₀ a q : ℕ) = (slot a.1 : ℕ) * S₀ + τ₀ a.2 q.2 :=
  rfl

/-- **The ancillas of block `i` are used only in the slot of `i`**: every CNOT of the ancilla of a
check of block `i` is at a time step in `[slot i · S₀, (slot i + 1) · S₀)`. -/
theorem stagger_mem_slot {s S₀ : ℕ} (slot : β → Fin s) (τ₀ : C → Q → Fin S₀) (i : β) (j : C)
    (q : β × Q) :
    (slot i : ℕ) * S₀ ≤ stagger slot τ₀ (i, j) q ∧
      (stagger slot τ₀ (i, j) q : ℕ) < ((slot i : ℕ) + 1) * S₀ := by
  simp only [stagger_val, add_mul, one_mul]
  exact ⟨Nat.le_add_right _ _, by have := (τ₀ j q.2).isLt; omega⟩

/-- The slot `i mod s` of block `i`. -/
def modSlot {s : ℕ} (hs : 0 < s) (B : ℕ) : Fin B → Fin s :=
  fun i => ⟨i.val % s, Nat.mod_lt _ hs⟩

/-- **At most `⌈B / s⌉` blocks share a slot** of `modSlot`. -/
theorem card_filter_modSlot_le {s : ℕ} (hs : 0 < s) (B : ℕ) (σ : Fin s) :
    #(univ.filter fun i : Fin B => modSlot hs B i = σ) ≤ (B + s - 1) / s := by
  have hceil : B ≤ (B + s - 1) / s * s := by
    have h := Nat.lt_div_mul_add (a := B + s - 1) hs
    generalize (B + s - 1) / s * s = x at h ⊢
    omega
  refine (card_le_card_of_injOn (fun i : Fin B => i.val / s) (fun i _ => ?_) ?_).trans
    (card_range _).le
  · rw [coe_range, Set.mem_Iio]
    exact (Nat.div_lt_iff_lt_mul hs).2 (i.isLt.trans_le hceil)
  · intro i hi j hj h
    have hi' : i.val % s = σ := congrArg Fin.val (mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hj' : j.val % s = σ := congrArg Fin.val (mem_filter.1 (Finset.mem_coe.1 hj)).2
    refine Fin.ext ?_
    rw [← Nat.div_add_mod i.val s, ← Nat.div_add_mod j.val s, hi', hj']
    exact congrArg (s * · + (σ : ℕ)) h

variable [DecidableEq β]

/-- **The staggered schedule of a valid schedule is valid** for the blocks: the CNOTs of every
ancilla are at distinct time steps, and so are those of every data qubit. -/
theorem Valid.stagger {H : Matrix C Q F2} {s S₀ : ℕ} {τ₀ : C → Q → Fin S₀} (h : Valid H τ₀)
    (slot : β → Fin s) : Valid (bdiag (β := β) H) (ExtractionSchedule.stagger slot τ₀) := by
  refine ⟨fun ⟨i, j⟩ ⟨i₁, q⟩ ⟨i₂, q'⟩ h₁ h₂ hne he => ?_,
    fun ⟨i, j⟩ ⟨i', j'⟩ ⟨i₀, q⟩ h₁ h₂ hne he => ?_⟩
  · simp only [bdiag] at h₁ h₂
    split_ifs at h₁ h₂ with e₁ e₂
    · subst e₁ e₂
      have he' := congrArg Fin.val he
      simp only [stagger_val, Nat.add_left_cancel_iff] at he'
      exact h.1 j q q' h₁ h₂ (fun e => hne (e ▸ rfl)) (Fin.ext he')
    · exact h₂ rfl
    · exact h₁ rfl
    · exact h₁ rfl
  · simp only [bdiag] at h₁ h₂
    split_ifs at h₁ h₂ with e₁ e₂
    · subst e₁ e₂
      have he' := congrArg Fin.val he
      simp only [stagger_val, Nat.add_left_cancel_iff] at he'
      exact h.2 j j' q h₁ h₂ (fun e => hne (e ▸ rfl)) (Fin.ext he')
    · exact h₂ rfl
    · exact h₁ rfl
    · exact h₁ rfl

/-- **Valid staggered schedules exist.** If every check acts on at most `a ≥ 1` qubits and every
qubit is in at most `d ≥ 1` checks, there is a valid per-block schedule `τ₀` of depth
`a + d - 1`, and its staggered schedule of depth `s (a + d - 1)` is valid for the blocks. -/
theorem exists_valid_stagger [Fintype C] [Fintype Q] (H : Matrix C Q F2) {a d : ℕ} (ha : 1 ≤ a)
    (hd : 1 ≤ d) (hrow : ∀ j, #(univ.filter (H j · ≠ 0)) ≤ a)
    (hcol : ∀ q, #(FlipDecoder.nbr H q) ≤ d) {s : ℕ} (slot : β → Fin s) :
    ∃ τ₀ : C → Q → Fin (a + d - 1), Valid H τ₀ ∧
      Valid (bdiag (β := β) H) (ExtractionSchedule.stagger slot τ₀) := by
  obtain ⟨τ₀, hτ₀⟩ := exists_valid H ha hd hrow hcol
  exact ⟨τ₀, hτ₀, hτ₀.stagger slot⟩

end ExtractionSchedule

namespace HGPSSF

open ExtractionSchedule

/-- **Valid staggered schedules for the `X` checks of `hgp H H`.** If the bits and checks of `H`
have degree at most `D ≥ 1`, the `X` checks of `hgp H H` have a valid per-block schedule of depth
`3 D - 1`, and its staggered schedule on the blocks is valid. -/
theorem exists_valid_stagger_hgpHX {κ ι β : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq β] {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) {s : ℕ} (slot : β → Fin s) :
    ∃ τ₀ : κ × ι → Qb κ ι → Fin (D + D + D - 1), Valid (hgpHX H H) τ₀ ∧
      Valid (bdiag (β := β) (hgpHX H H)) (ExtractionSchedule.stagger slot τ₀) :=
  exists_valid_stagger (hgpHX H H) (by omega) hD (card_row_hgpHX_le hcn hrn)
    (card_nbr_hgpHX_le hcn hrn) slot

end HGPSSF

namespace SingleShotCSS

open ExtractionSchedule

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine's failure bound holds for the staggered schedules.** `TeleMeasBound` at the
schedule depth `s · S₀` quantifies over all schedules `τX`, `τZ`; here it is stated for the
staggered schedules `stagger slotX τX₀` and `stagger slotZ τZ₀` of any per-block schedules
`τX₀`, `τZ₀` of depth `S₀` (Gottesman, arXiv:1310.2984, Section 7, eq. (39)): every
teleportation circuit with noisy transversal measurements whose syndromes are extracted on one
slot of blocks at a time fails with probability at most `ε`. -/
theorem TeleMeasBound.staggered {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {s S₀ T B sc K' : ℕ} {p ε : ℝ}
    (h : TeleMeasBound H (s * S₀) T B sc K' p ε) (slotX slotZ : Fin B → Fin s)
    (τX₀ : κ × ι → Qb κ ι → Fin S₀) (τZ₀ : ι × κ → Qb κ ι → Fin S₀)
    (Ms : ℕ → Matrix (Fin B) (Fin B) F2) (hMs : ∀ s, TeleStep (Ms s))
    (Meas : Finset (Fin (T + 1) × Fin B))
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (s * S₀) T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (s * S₀) T))
    (hsX : ∀ l, #(effX l) ≤ sc) (hsZ : ∀ l, #(effZ l) ≤ sc)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (w : Finset (Λ ⊕ RLoc (Fin B) (Qb κ ι) T) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (ad : Finset (Λ ⊕ RLoc (Fin B) (Qb κ ι) T) →
      ((ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (s * S₀) T → F2) ×
        (RLoc (Fin B) (Qb κ ι) T → F2)) ×
      ((ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (s * S₀) T → F2) ×
        (RLoc (Fin B) (Qb κ ι) T → F2)) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag (hgpHX H H)) (stagger slotX τX₀)
            (fun s => blin (Ms s)) (bstab (stab H)) decS
            (restrictTo (ω.toLeft.biUnion effX) x.1.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) (stagger slotX τX₀)
            (fun s => blin (Ms s)) (stab H) decS decS₁ m
            (restrictTo (ω.toLeft.biUnion effX) x.1.1) (readFlip ω x.1.2)) ∨
        (CircLogicalErrorG (bdiag (hgpHZ H H)) (stagger slotZ τZ₀) (fun s => blin (Ms s)ᵀ)
            (bstab (stabZ H))
            (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS)
            (restrictTo (ω.toLeft.biUnion effZ) x.2.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) (stagger slotZ τZ₀)
            (fun s => blin (Ms s)ᵀ) (stabZ H)
            (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS)
            (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
            (restrictTo (ω.toLeft.biUnion effZ) x.2.1) (readFlip ω x.2.2))
        then w ω * ad ω x else 0) ≤ ε :=
  h Ms hMs Meas (stagger slotX τX₀) (stagger slotZ τZ₀) decS hdecS decS₁ hdecS₁ Λ effX effZ hsX
    hsZ hKX hKZ w hw ad had0 had1

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture with staggered extraction, for any family** (Gottesman,
arXiv:1310.2984, Section 7, eq. (39); Fawzi–Grospellier–Leverrier, arXiv:1808.03821,
Theorem 1). Let `F` be a `SingleShotCSSFamily` with degree bound `D` and rate `R`. For a stagger
period `s`, a per-block schedule depth `S₀` and a composite-fault structure `(sc, K')` with
`K' ≥ 1`, the threshold `p_comp(D, 2, 2, s · S₀, sc, K')` is positive. Below it, for a polynomial
`A W^β`, a target `ε > 0` and `η > 0`, every large `W` fits in `B` blocks of a member
`hgp (H m) (H m)` with `W ≤ B k_m`, at most `(1 + η) / R · W` data qubits and at most
`K₀ (⌊log₂ W⌋ + 1)²` data qubits per block, and every teleportation circuit of `T ≤ A W^β`
rounds whose extraction runs on the schedules of depth `s · S₀`, in particular the staggered
schedules (`TeleMeasBound.staggered`), fails with probability at most `ε`. -/
theorem staggered_teleport (F : SingleShotCSSFamily κ ι D R) (s S₀ sc K' : ℕ) {p A β ε η : ℝ}
    (hsc : 1 ≤ sc) (hK' : 1 ≤ K') (hp0 : 0 ≤ p) (hp : p ≤ pcompGate D 2 2 (s * S₀) sc K')
    (hA : 0 ≤ A) (hε : 0 < ε) (hη : 0 < η) :
    0 < pcompGate D 2 2 (s * S₀) sc K' ∧
    ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
      W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
      ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ (1 + η) / R * W ∧
      Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
      ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → TeleMeasBound (F.H m) (s * S₀) T B sc K' p ε := by
  refine ⟨pcompGate_two_two_pos F.one_le_deg _ _ hK', ?_⟩
  obtain ⟨K₀, W₀, hW⟩ := F.polylog_blocks_teleport (β := β) (s * S₀) sc K' hsc hK' hp0 hp hA hε hη
  exact ⟨K₀, W₀, fun W hW' => (hW W hW').imp fun m => Exists.imp fun B h =>
    ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

end SingleShotCSSFamily
