/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTErrorCorrection

/-!
# Flag fault-tolerant error correction for any number of faults

Flagged syndrome extraction (Chao–Reichardt for one fault, Chamberland–Beverland for more)
measures each stabilizer generator with a circuit that has few ancillas but may spread a fault
into a data error of high weight; whenever that can happen, some *flag* ancilla is raised, and
the flag value restricts the possible data errors. This file proves fault tolerance (ECRP and
ECCP, Gottesman's Definitions 10.17–10.18) of a flag protocol for every number `t` of faults,
in the Pauli-frame model of `FTQCLean.FT.Gadget.FrameGadgets`.

* **`t`-flag gadgets.** A `FlagGadget` measures one Pauli operator `M` and reports a bit and a
  flag value in a type `Λ` with a zero. `FlagGadget.IsTFlag M t H` says: without faults it is an
  ideal measurement with trivial flag; with `s ≤ t` faults and a trivial flag, the data error has
  weight at most `s` up to `M`; with `s ≤ t` faults and flag value `c ≠ 0`, the data error lies
  in a set `H c s` up to `M`.
* **The protocol `flagShorEC`.** Blocks of `N` rounds of flagged extraction of the generators
  `0, …, m - 1` are run. A block in which some flag was raised is discarded (its *flag events*,
  the pairs (generator, flag value), are recorded) and a new block is started, up to `B` blocks.
  In the first block without flags the syndrome is chosen by Shor's rule `agreed` (the last run of
  `t + 1` agreeing rounds), and the correction is chosen by `flagShorDecoder`: an error compatible
  with the recorded flag events (an element of `FlagErr H L t`) with that syndrome.
* **The condition on the code.** `FlagDistinguishable V H t`: two errors compatible with the same
  list of flag events and with the same syndrome differ by a stabilizer. For the empty list this is
  distance `2 t + 1`.

## Main statements

* `PauliFrame.flagShorEC_isFTEC`: for any stabilizer code, `t`-flag gadgets for spanning
  generators, flag distinguishability, `N ≥ (t + 1)²` rounds per block and `B ≥ t + 1` blocks,
  the protocol satisfies ECRP and ECCP for `t` faults. ECRP needs no condition on the code beyond
  the gadgets.

## Scope

The protocol is non-adaptive inside a block (a flagged block is run to its end) and it restarts
after every flagged block; each flagged block costs at least one fault, so with at most `t`
faults the protocol ends after at most `t + 1` blocks. Faults of blocks that are never executed
are not counted. This block-restart rule is a simple variant of the adaptive rules of
Chamberland–Beverland; their more economical stopping rules are not formalized here.

Sources: R. Chao, B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; C. Chamberland, M. E. Beverland,
*Flag fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53 (2018),
arXiv:1708.02246; Shor's syndrome-repetition rule as in Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Section 12.2.
-/

open Finset

namespace PauliFrame

/-! ### Errors compatible with flag events -/

section FlagErr

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- The errors compatible with a list of flag events (pairs of a generator index and a flag
value) and a fault budget `b`: a sum of one error `h ∈ H j c v` per event `(j, c)`, each costing
`v ≥ 1` faults, and an error of weight at most the remaining budget. -/
def FlagErr (H : ℕ → Λ → ℕ → Set (Symp ι F2)) : List (ℕ × Λ) → ℕ → Set (Symp ι F2)
  | [], b => {g | Symp.weight g ≤ b}
  | p :: L, b => {x | ∃ (v : ℕ) (h y : Symp ι F2), 1 ≤ v ∧ v ≤ b ∧ h ∈ H p.1 p.2 v ∧
      y ∈ FlagErr H L (b - v) ∧ x = h + y}

variable {H : ℕ → Λ → ℕ → Set (Symp ι F2)}

theorem mem_flagErr_nil {g : Symp ι F2} {b : ℕ} :
    g ∈ FlagErr H [] b ↔ Symp.weight g ≤ b := Iff.rfl

theorem flagErr_mono : ∀ (L : List (ℕ × Λ)) {b b' : ℕ}, b ≤ b' →
    FlagErr H L b ⊆ FlagErr H L b'
  | [], _, _, hb, _, hx => le_trans hx hb
  | _ :: L, _, _, hb, _, ⟨v, h, y, hv, hvb, hh, hy, hx⟩ =>
    ⟨v, h, y, hv, le_trans hvb hb, hh, flagErr_mono L (by omega) hy, hx⟩

theorem add_mem_flagErr_of_weight : ∀ (L : List (ℕ × Λ)) {a b : ℕ} {g x : Symp ι F2},
    Symp.weight g ≤ a → x ∈ FlagErr H L b → g + x ∈ FlagErr H L (a + b)
  | [], _, _, _, _, hg, hx => (Symp.weight_add_le _ _).trans (Nat.add_le_add hg hx)
  | _ :: L, a, b, g, _, hg, ⟨v, h, y, hv, hvb, hh, hy, hx⟩ => by
    refine ⟨v, h, g + y, hv, by omega, hh, ?_, by rw [hx]; f2_abel⟩
    have := add_mem_flagErr_of_weight L hg hy
    rwa [show a + (b - v) = a + b - v by omega] at this

theorem add_mem_flagErr_append : ∀ (L₁ L₂ : List (ℕ × Λ)) {b₁ b₂ : ℕ} {x y : Symp ι F2},
    x ∈ FlagErr H L₁ b₁ → y ∈ FlagErr H L₂ b₂ → x + y ∈ FlagErr H (L₁ ++ L₂) (b₁ + b₂)
  | [], _, _, _, _, _, hx, hy => add_mem_flagErr_of_weight _ hx hy
  | _ :: L₁, L₂, b₁, b₂, _, y, ⟨v, h, z, hv, hvb, hh, hz, hx⟩, hy => by
    refine ⟨v, h, z + y, hv, by omega, hh, ?_, by rw [hx]; f2_abel⟩
    have := add_mem_flagErr_append L₁ L₂ hz hy
    rwa [show b₁ - v + b₂ = b₁ + b₂ - v by omega] at this

/-- **Induction on two errors compatible with the same flag events.** A property `P b u` of a number
of faults and an operator holds for the sum of two such errors if it holds for operators of weight
at most `b`, for the sums of two flagged errors with the same flags, and for sums. -/
theorem flagErr_add_induction {B : ℕ}
    {P : ℕ → Symp ι F2 → Prop}
    (h0 : ∀ b u, b ≤ B → Symp.weight u ≤ b → P b u)
    (hP : ∀ j c v v' h h', v + v' ≤ B → h ∈ H j c v → h' ∈ H j c v' →
      P (v + v') (h + h'))
    (hadd : ∀ a b u v, a + b ≤ B → P a u → P b v → P (a + b) (u + v)) :
    ∀ (L : List (ℕ × Λ)) (b b' : ℕ) (x y : Symp ι F2), b + b' ≤ B → x ∈ FlagErr H L b →
      y ∈ FlagErr H L b' → P (b + b') (x + y)
  | [], b, b', x, y, hB, hx, hy =>
    h0 _ _ hB ((Symp.weight_add_le x y).trans (Nat.add_le_add hx hy))
  | p :: L, b, b', x, y, hB, hx, hy => by
    obtain ⟨v, h, x', -, hvb, hh, hx', rfl⟩ := hx
    obtain ⟨v', h', y', -, hvb', hh', hy', rfl⟩ := hy
    have h2 := hadd _ _ _ _ (by omega) (hP _ _ _ _ _ _ (by omega) hh hh')
      (flagErr_add_induction h0 hP hadd L (b - v) (b' - v') x' y' (by omega) hx' hy')
    rwa [show v + v' + (b - v + (b' - v')) = b + b' by omega, add_add_add_comm h h'] at h2

theorem zero_mem_flagErr_nil (b : ℕ) : (0 : Symp ι F2) ∈ FlagErr H [] b := by
  simp [mem_flagErr_nil]

end FlagErr

/-! ### Flag distinguishability -/

section Distinguishable

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- **Flag distinguishability**: two errors compatible with the same flag events and the same
fault budget `t` that have the same syndrome (their sum is in the normalizer) differ by a
stabilizer. -/
def FlagDistinguishable (V : Submodule F2 (Symp ι F2)) (H : ℕ → Λ → ℕ → Set (Symp ι F2))
    (t : ℕ) : Prop :=
  ∀ (L : List (ℕ × Λ)) (x y : Symp ι F2), x ∈ FlagErr H L t → y ∈ FlagErr H L t →
    x + y ∈ Symp.dual V → x + y ∈ V

end Distinguishable

/-! ### `t`-flag gadgets -/

section Gadget

variable {ι : Type*} [Fintype ι] {Ψ Λ : Type*}

/-- A flagged measurement gadget of one Pauli operator in the frame model: the output frame, the
reported syndrome bit (relative to the ideal outcome), the flag value and the number of faulty
locations of each branch. The flag value depends only on the faults: data errors do not spread
to the flag ancillas. -/
structure FlagGadget (ι Ψ Λ : Type*) [Fintype ι] where
  /-- The data frame after the measurement. -/
  out : Symp ι F2 → Ψ → Symp ι F2
  /-- The reported syndrome bit. -/
  bit : Symp ι F2 → Ψ → F2
  /-- The flag value. -/
  flag : Ψ → Λ
  /-- The number of faulty locations. -/
  faults : Ψ → ℕ

/-- The gadget with its flag forgotten. -/
def FlagGadget.toStep (G : FlagGadget ι Ψ Λ) : StepGadget ι Ψ where
  out := G.out
  bit := G.bit
  faults := G.faults

variable [Zero Λ]

/-- **`t`-flag gadget**: the gadget measures `M`; with `s ≤ t` faults and no flag the data error
has weight at most `s` up to `M`, and with `s ≤ t` faults and flag value `c ≠ 0` it lies in
`H c s` up to `M`. -/
structure FlagGadget.IsTFlag (G : FlagGadget ι Ψ Λ) (M : Symp ι F2) (t : ℕ)
    (H : Λ → ℕ → Set (Symp ι F2)) : Prop where
  /-- Without faults: an ideal measurement of `M`, no flag. -/
  zero : ∀ e ψ, G.faults ψ = 0 →
    (∃ a : F2, G.out e ψ = e + a • M) ∧ G.bit e ψ = Symp.form e M ∧ G.flag ψ = 0
  /-- At most `t` faults, no flag: a data error of weight at most the number of faults. -/
  unflagged : ∀ e ψ, G.faults ψ ≤ t → G.flag ψ = 0 →
    ∃ (a : F2) (g : Symp ι F2), Symp.weight g ≤ G.faults ψ ∧ G.out e ψ = e + a • M + g
  /-- At most `t` faults and a flag: a data error in `H` of the flag value and the faults. -/
  flagged : ∀ e ψ, G.faults ψ ≤ t → G.flag ψ ≠ 0 →
    ∃ (a : F2), ∃ h ∈ H (G.flag ψ) (G.faults ψ), G.out e ψ = e + a • M + h

theorem FlagGadget.IsTFlag.one_le_faults {G : FlagGadget ι Ψ Λ} {M : Symp ι F2} {t : ℕ}
    {H : Λ → ℕ → Set (Symp ι F2)} (hG : G.IsTFlag M t H) {ψ : Ψ} (hψ : G.flag ψ ≠ 0) :
    1 ≤ G.faults ψ := by
  by_contra h
  exact hψ (hG.zero 0 ψ (by omega)).2.2

open Classical in
/-- The gadget with its flagged branches (and all branches when `on` fails) replaced by an
ideal measurement; it agrees with the gadget on unflagged branches when `on` holds. -/
noncomputable def FlagGadget.masked (G : FlagGadget ι Ψ Λ) (M : Symp ι F2) (on : Prop) :
    StepGadget ι Ψ where
  out e ψ := if on ∧ G.flag ψ = 0 then G.out e ψ else e
  bit e ψ := if on ∧ G.flag ψ = 0 then G.bit e ψ else Symp.form e M
  faults := G.faults

theorem FlagGadget.masked_isMeasStep {G : FlagGadget ι Ψ Λ} {M : Symp ι F2} {t : ℕ}
    {H : Λ → ℕ → Set (Symp ι F2)} {on : Prop} (hG : on → G.IsTFlag M t H) :
    (G.masked M on).IsMeasStep M t := by
  classical
  intro e ψ hψ
  by_cases hf : on ∧ G.flag ψ = 0
  · refine ⟨?_, fun h0 => ?_⟩
    · obtain ⟨a, g, hg, h⟩ := (hG hf.1).unflagged e ψ hψ hf.2
      exact ⟨a, g, hg, by simp only [FlagGadget.masked, hf, and_self, ↓reduceIte]; exact h⟩
    · simp only [FlagGadget.masked, hf, and_self, ↓reduceIte]
      exact ((hG hf.1).zero e ψ h0).2.1
  · refine ⟨⟨0, 0, by simp, ?_⟩, fun _ => ?_⟩
    · simp only [FlagGadget.masked, hf, ↓reduceIte]
      simp
    · simp only [FlagGadget.masked, hf, ↓reduceIte]

open Classical in
/-- The flag events of one gadget run, for generator `j`: none if the flag is trivial, and the
pair `(j, flag)` otherwise. -/
noncomputable def FlagGadget.events (G : FlagGadget ι Ψ Λ) (j : ℕ) (ψ : Ψ) : List (ℕ × Λ) :=
  if G.flag ψ = 0 then [] else [(j, G.flag ψ)]

theorem FlagGadget.events_eq_nil {G : FlagGadget ι Ψ Λ} {j : ℕ} {ψ : Ψ} :
    G.events j ψ = [] ↔ G.flag ψ = 0 := by
  unfold FlagGadget.events
  split_ifs with h <;> simp [h]

/-- **One flagged step**: the data error of a `t`-flag gadget with `s ≤ t` faults is compatible
with its flag events and the budget `s`, up to `V`. -/
theorem FlagGadget.IsTFlag.exists_flagErr {V : Submodule F2 (Symp ι F2)}
    {G : FlagGadget ι Ψ Λ} {M : Symp ι F2} {t : ℕ} {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {j : ℕ}
    (hG : G.IsTFlag M t (H j)) (hM : M ∈ V) (e : Symp ι F2) (ψ : Ψ) (hψ : G.faults ψ ≤ t) :
    ∃ x ∈ FlagErr H (G.events j ψ) (G.faults ψ), G.out e ψ + e + x ∈ V := by
  by_cases hf : G.flag ψ = 0
  · obtain ⟨a, g, hg, h⟩ := hG.unflagged e ψ hψ hf
    refine ⟨g, ?_, ?_⟩
    · simp only [FlagGadget.events, hf, ↓reduceIte]
      exact hg
    · rw [h, show e + a • M + g + e + g = a • M by f2_abel]
      exact V.smul_mem a hM
  · obtain ⟨a, h, hh, hout⟩ := hG.flagged e ψ hψ hf
    refine ⟨h + 0, ?_, ?_⟩
    · simp only [FlagGadget.events, hf, ↓reduceIte]
      exact ⟨G.faults ψ, h, 0, hG.one_le_faults hf, le_rfl, hh, zero_mem_flagErr_nil _, rfl⟩
    · rw [hout, show e + a • M + h + e + (h + 0) = a • M by f2_abel]
      exact V.smul_mem a hM

end Gadget

/-! ### Chains of steps -/

section Chain

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- The flag events of steps `0, …, n - 1`, latest first. -/
def accEvents (Ev : ℕ → List (ℕ × Λ)) : ℕ → List (ℕ × Λ)
  | 0 => []
  | k + 1 => Ev k ++ accEvents Ev k

theorem accEvents_eq_nil {Ev : ℕ → List (ℕ × Λ)} :
    ∀ {n : ℕ}, accEvents Ev n = [] ↔ ∀ k < n, Ev k = []
  | 0 => by simp [accEvents]
  | n + 1 => by
    rw [accEvents, List.append_eq_nil_iff, accEvents_eq_nil]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h2 k hk
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

/-- **Accumulation of compatible errors along a chain of steps.** -/
theorem exists_flagErr_chain {V : Submodule F2 (Symp ι F2)} {H : ℕ → Λ → ℕ → Set (Symp ι F2)}
    {X : ℕ → Symp ι F2} {Ev : ℕ → List (ℕ × Λ)} {c : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ k < n, ∃ x ∈ FlagErr H (Ev k) (c k), X (k + 1) + X k + x ∈ V) →
      ∃ x ∈ FlagErr H (accEvents Ev n) (∑ k ∈ range n, c k), X n + X 0 + x ∈ V
  | 0, _ => ⟨0, zero_mem_flagErr_nil _, by simp [ZModModule.add_self]⟩
  | n + 1, h => by
    obtain ⟨x, hx, hX⟩ := exists_flagErr_chain (n := n) fun k hk => h k (by omega)
    obtain ⟨x', hx', hX'⟩ := h n (by omega)
    refine ⟨x' + x, ?_, ?_⟩
    · rw [accEvents, Finset.sum_range_succ, add_comm (∑ k ∈ range n, c k)]
      exact add_mem_flagErr_append _ _ hx' hx
    · rw [show X (n + 1) + X 0 + (x' + x) = (X (n + 1) + X n + x') + (X n + X 0 + x) by
        f2_abel]
      exact V.add_mem hX' hX

end Chain

/-! ### Shor's rule only reads the rounds it runs -/

section Agreed

variable {m : ℕ}

end Agreed

/-! ### The protocol -/

section Protocol

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*} {Λ : Type*}
  [Zero Λ] {m : ℕ}

/-- The flag events of one round of `m` flagged measurements. -/
noncomputable def roundEvents (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m : ℕ)
    (ψ : (j : ℕ) → Ψ j) : List (ℕ × Λ) :=
  accEvents (fun j => (F j).events j (ψ j)) m

/-- The flag events of one block of `N` rounds. -/
noncomputable def blockEvents (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m N : ℕ)
    (ψ : ℕ → (j : ℕ) → Ψ j) : List (ℕ × Λ) :=
  accEvents (fun i => roundEvents F m (ψ i)) N

/-- The flagged gadgets with their flags forgotten. -/
def flagSteps (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) : (j : ℕ) → StepGadget ι (Ψ j) :=
  fun j => (F j).toStep

/-- The number of faults of one block of `N` rounds. -/
def blockFaults (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m N : ℕ) (ψ : ℕ → (j : ℕ) → Ψ j) : ℕ :=
  ∑ i ∈ range N, roundFaults (flagSteps F) m (ψ i)

/-- A branch of the flag protocol: the branches of the flagged measurements of every block,
round and generator, and the faults of the final transversal correction. -/
structure FlagShorFaults (ι : Type*) [Fintype ι] (Ψ : ℕ → Type*) where
  /-- The branch of measurement `j` in round `i` of block `b`. -/
  blocks : ℕ → ℕ → (j : ℕ) → Ψ j
  /-- The Pauli faults of the final transversal correction. -/
  corr : Symp ι F2

/-- The data frame entering block `b`. -/
def blockStart (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m N : ℕ) (e : Symp ι F2)
    (ψ : ℕ → ℕ → (j : ℕ) → Ψ j) : ℕ → Symp ι F2
  | 0 => e
  | b + 1 => shorTraj (flagSteps F) m (blockStart F m N e ψ b) (ψ b) N

open Classical in
/-- The block whose syndromes are used: the first block without flags, or block `B - 1`. -/
noncomputable def finalBlock (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m N B : ℕ)
    (ψ : ℕ → ℕ → (j : ℕ) → Ψ j) : ℕ :=
  Nat.find (⟨B, Or.inl (Nat.le_succ B)⟩ : ∃ b, B ≤ b + 1 ∨ blockEvents F m N (ψ b) = [])

/-- The flag events of blocks `0, …, b - 1`. -/
noncomputable def allEvents (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m N : ℕ)
    (ψ : ℕ → ℕ → (j : ℕ) → Ψ j) (b : ℕ) : List (ℕ × Λ) :=
  accEvents (fun b => blockEvents F m N (ψ b)) b

open Classical in
/-- **The flag decoder**: an error compatible with the flag events `L` and the budget `t` with
syndrome `s` if there is one, else any error with syndrome `s`. -/
noncomputable def flagShorDecoder (M : Fin m → Symp ι F2) (H : ℕ → Λ → ℕ → Set (Symp ι F2))
    (t : ℕ) (L : List (ℕ × Λ)) (s : Fin m → F2) : Symp ι F2 :=
  if h : ∃ y ∈ FlagErr H L t, syn M y = s then h.choose
  else if h' : ∃ y, syn M y = s then h'.choose else 0

omit [Zero Λ] in
theorem flagShorDecoder_syn {M : Fin m → Symp ι F2} {H : ℕ → Λ → ℕ → Set (Symp ι F2)}
    {t : ℕ} (L : List (ℕ × Λ)) (x : Symp ι F2) :
    syn M (flagShorDecoder M H t L (syn M x)) = syn M x := by
  unfold flagShorDecoder
  split_ifs with h h'
  · exact h.choose_spec.2
  · exact h'.choose_spec
  · exact absurd ⟨x, rfl⟩ h'

omit [Zero Λ] in
theorem flagShorDecoder_mem {M : Fin m → Symp ι F2} {H : ℕ → Λ → ℕ → Set (Symp ι F2)}
    {t : ℕ} {L : List (ℕ × Λ)} {x : Symp ι F2} (hx : x ∈ FlagErr H L t) :
    flagShorDecoder M H t L (syn M x) ∈ FlagErr H L t := by
  unfold flagShorDecoder
  rw [dite_eq_left (by exact ⟨x, hx, rfl⟩ : ∃ y ∈ FlagErr H L t, syn M y = syn M x)]
  exact (Exists.choose_spec (⟨x, hx, rfl⟩ : ∃ y ∈ FlagErr H L t, syn M y = syn M x)).1

/-- **The flag protocol for `t` faults.** Blocks of `N` rounds of flagged syndrome extraction of
the generators `0, …, m - 1` are run until a block without flags (at most `B` blocks); the
syndrome of that block is chosen by Shor's rule, and the correction by the flag decoder with the
flag events of the earlier blocks. -/
noncomputable def flagShorEC (F : (j : ℕ) → FlagGadget ι (Ψ j) Λ) (m : ℕ)
    (M : ℕ → Symp ι F2) (H : ℕ → Λ → ℕ → Set (Symp ι F2)) (t N B : ℕ) :
    ECGadget ι (FlagShorFaults ι Ψ) where
  out e φ :=
    blockStart F m N e φ.blocks (finalBlock F m N B φ.blocks + 1) +
      flagShorDecoder (fun j : Fin m => M j) H t (allEvents F m N φ.blocks
        (finalBlock F m N B φ.blocks))
        (agreed N t (shorSynd (flagSteps F) m
          (blockStart F m N e φ.blocks (finalBlock F m N B φ.blocks))
          (φ.blocks (finalBlock F m N B φ.blocks)))) + φ.corr
  faults φ := (∑ b ∈ range (finalBlock F m N B φ.blocks + 1), blockFaults F m N (φ.blocks b)) +
    Symp.weight φ.corr

variable {F : (j : ℕ) → FlagGadget ι (Ψ j) Λ} {M : ℕ → Symp ι F2}
  {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {t : ℕ}

theorem roundEvents_eq_nil {ψ : (j : ℕ) → Ψ j} :
    roundEvents F m ψ = [] ↔ ∀ j < m, (F j).flag (ψ j) = 0 := by
  simp only [roundEvents, accEvents_eq_nil, FlagGadget.events_eq_nil]

theorem blockEvents_eq_nil {N : ℕ} {ψ : ℕ → (j : ℕ) → Ψ j} :
    blockEvents F m N ψ = [] ↔ ∀ i < N, ∀ j < m, (F j).flag (ψ i j) = 0 := by
  simp only [blockEvents, accEvents_eq_nil, roundEvents_eq_nil]

/-- A block with a flag contains a fault. -/
theorem one_le_blockFaults (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j)) {N : ℕ}
    {ψ : ℕ → (j : ℕ) → Ψ j} (h : blockEvents F m N ψ ≠ []) : 1 ≤ blockFaults F m N ψ := by
  rw [Ne, blockEvents_eq_nil] at h
  push Not at h
  obtain ⟨i, hi, j, hj, hf⟩ := h
  calc 1 ≤ (F j).faults (ψ i j) := (hF j hj).one_le_faults hf
    _ ≤ roundFaults (flagSteps F) m (ψ i) :=
      Finset.single_le_sum (f := fun j => (flagSteps F j).faults (ψ i j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    _ ≤ blockFaults F m N ψ :=
      Finset.single_le_sum (f := fun i => roundFaults (flagSteps F) m (ψ i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

/-- With at most `t` faults in the blocks run and `B ≥ t + 1`, the final block has no flag and
every earlier block has one. -/
theorem finalBlock_spec (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j)) {N B : ℕ}
    (hB : t + 1 ≤ B)
    (ψ : ℕ → ℕ → (j : ℕ) → Ψ j)
    (hψ : ∑ b ∈ range (finalBlock F m N B ψ + 1), blockFaults F m N (ψ b) ≤ t) :
    blockEvents F m N (ψ (finalBlock F m N B ψ)) = [] := by
  classical
  set f := finalBlock F m N B ψ with hf
  have hmin : ∀ b < f, blockEvents F m N (ψ b) ≠ [] := fun b hb h =>
    Nat.find_min _ hb (Or.inr h)
  have hspec : B ≤ f + 1 ∨ blockEvents F m N (ψ f) = [] := Nat.find_spec
    (⟨B, Or.inl (Nat.le_succ B)⟩ : ∃ b, B ≤ b + 1 ∨ blockEvents F m N (ψ b) = [])
  by_contra hne
  have hall : ∀ b ∈ range (f + 1), 1 ≤ blockFaults F m N (ψ b) := by
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hb) with hb | rfl
    · exact one_le_blockFaults hF (hmin b hb)
    · exact one_le_blockFaults hF hne
  have := Finset.card_nsmul_le_sum _ _ 1 hall
  simp only [card_range, smul_eq_mul, mul_one] at this
  rcases hspec with h | h
  · omega
  · exact hne h

end Protocol

/-! ### Frames of the protocol -/

section Frames

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*} {Λ : Type*}
  [Zero Λ] {m : ℕ} {F : (j : ℕ) → FlagGadget ι (Ψ j) Λ} {M : ℕ → Symp ι F2}
  {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {t : ℕ}

/-- One round: the data error is compatible with the flag events of the round. -/
theorem round_exists_flagErr (hMV : ∀ j < m, M j ∈ V)
    (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j))
    (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) (hψ : roundFaults (flagSteps F) m ψ ≤ t) :
    ∃ x ∈ FlagErr H (roundEvents F m ψ) (roundFaults (flagSteps F) m ψ),
      roundTraj (flagSteps F) e ψ m + e + x ∈ V :=
  exists_flagErr_chain (X := roundTraj (flagSteps F) e ψ) fun j hj =>
    (hF j hj).exists_flagErr (hMV j hj) _ (ψ j) (le_trans
      (Finset.single_le_sum (f := fun j => (flagSteps F j).faults (ψ j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)) hψ)

/-- One block: the data error is compatible with the flag events of the block. -/
theorem block_exists_flagErr (hMV : ∀ j < m, M j ∈ V)
    (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j))
    {N : ℕ} (e : Symp ι F2) (ψ : ℕ → (j : ℕ) → Ψ j) (hψ : blockFaults F m N ψ ≤ t) :
    ∃ x ∈ FlagErr H (blockEvents F m N ψ) (blockFaults F m N ψ),
      shorTraj (flagSteps F) m e ψ N + e + x ∈ V :=
  exists_flagErr_chain (X := shorTraj (flagSteps F) m e ψ) fun i hi =>
    round_exists_flagErr hMV hF _ (ψ i) (le_trans
      (Finset.single_le_sum (f := fun i => roundFaults (flagSteps F) m (ψ i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) hψ)

/-- The blocks before block `b`: the data error is compatible with all their flag events. -/
theorem blocks_exists_flagErr (hMV : ∀ j < m, M j ∈ V)
    (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j))
    {N : ℕ} (e : Symp ι F2) (ψ : ℕ → ℕ → (j : ℕ) → Ψ j) {b : ℕ}
    (hψ : ∑ k ∈ range b, blockFaults F m N (ψ k) ≤ t) :
    ∃ x ∈ FlagErr H (allEvents F m N ψ b) (∑ k ∈ range b, blockFaults F m N (ψ k)),
      blockStart F m N e ψ b + e + x ∈ V :=
  exists_flagErr_chain (X := blockStart F m N e ψ) fun k hk =>
    block_exists_flagErr hMV hF _ (ψ k) (le_trans
      (Finset.single_le_sum (f := fun k => blockFaults F m N (ψ k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)) hψ)

/-- The masked gadgets agree with the flagged gadgets on an unflagged round. -/
theorem roundTraj_masked {ψ : (j : ℕ) → Ψ j} (h : ∀ j < m, (F j).flag (ψ j) = 0)
    (e : Symp ι F2) : ∀ k ≤ m,
      roundTraj (fun j => (F j).masked (M j) (j < m)) e ψ k = roundTraj (flagSteps F) e ψ k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [roundTraj]
    rw [roundTraj_masked h e k (by omega)]
    simp only [FlagGadget.masked, h k (by omega), show k < m by omega, and_self, ↓reduceIte]
    rfl

theorem roundBits_masked {ψ : (j : ℕ) → Ψ j} (h : ∀ j < m, (F j).flag (ψ j) = 0)
    (e : Symp ι F2) :
    roundBits (fun j => (F j).masked (M j) (j < m)) m e ψ = roundBits (flagSteps F) m e ψ := by
  funext j
  simp only [roundBits]
  rw [roundTraj_masked h e j (le_of_lt j.isLt)]
  simp only [FlagGadget.masked, h j j.isLt, j.isLt, and_self, ↓reduceIte]
  rfl

theorem shorTraj_masked {N : ℕ} {ψ : ℕ → (j : ℕ) → Ψ j}
    (h : ∀ i < N, ∀ j < m, (F j).flag (ψ i j) = 0) (e : Symp ι F2) : ∀ i ≤ N,
      shorTraj (fun j => (F j).masked (M j) (j < m)) m e ψ i = shorTraj (flagSteps F) m e ψ i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [shorTraj]
    rw [shorTraj_masked h e i (by omega)]
    exact roundTraj_masked (h i (by omega)) _ m le_rfl

theorem agreed_masked {N : ℕ} {ψ : ℕ → (j : ℕ) → Ψ j}
    (h : ∀ i < N, ∀ j < m, (F j).flag (ψ i j) = 0) (e : Symp ι F2) :
    agreed N t (shorSynd (fun j => (F j).masked (M j) (j < m)) m e ψ) =
      agreed N t (shorSynd (flagSteps F) m e ψ) := by
  refine agreed_congr fun i hi => ?_
  simp only [shorSynd]
  rw [shorTraj_masked h e i (le_of_lt hi)]
  exact roundBits_masked (h i hi) _

/-- **The core of the flag protocol.** With at most `t` faults in the blocks run, there is a
fault-free round `q` of the final block whose syndrome is the one chosen by Shor's rule; the
frame entering it is the input frame plus an error compatible with the flag events of the
earlier blocks and the faults before round `q`; and the frame after the final block is that
frame up to `V` and an error of weight at most the faults after round `q`. -/
theorem flagShor_core (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j)) {N B : ℕ} (hN : (t + 1) * (t + 1) ≤ N)
    (hB : t + 1 ≤ B) (e : Symp ι F2) (ψ : ℕ → ℕ → (j : ℕ) → Ψ j)
    (hψ : ∑ b ∈ range (finalBlock F m N B ψ + 1), blockFaults F m N (ψ b) ≤ t) :
    ∃ q ≤ N,
      agreed N t (shorSynd (flagSteps F) m (blockStart F m N e ψ (finalBlock F m N B ψ))
          (ψ (finalBlock F m N B ψ))) =
        syn (fun j : Fin m => M j) (shorTraj (flagSteps F) m
          (blockStart F m N e ψ (finalBlock F m N B ψ)) (ψ (finalBlock F m N B ψ)) q) ∧
      (∃ x ∈ FlagErr H (allEvents F m N ψ (finalBlock F m N B ψ))
          ((∑ k ∈ range (finalBlock F m N B ψ), blockFaults F m N (ψ k)) +
            ∑ i ∈ Ico 0 q, roundFaults (flagSteps F) m (ψ (finalBlock F m N B ψ) i)),
        shorTraj (flagSteps F) m (blockStart F m N e ψ (finalBlock F m N B ψ))
          (ψ (finalBlock F m N B ψ)) q + e + x ∈ V) ∧
      ∃ g : Symp ι F2,
        Symp.weight g ≤ ∑ i ∈ Ico q N, roundFaults (flagSteps F) m (ψ (finalBlock F m N B ψ) i) ∧
        blockStart F m N e ψ (finalBlock F m N B ψ + 1) +
          shorTraj (flagSteps F) m (blockStart F m N e ψ (finalBlock F m N B ψ))
            (ψ (finalBlock F m N B ψ)) q + g ∈ V := by
  set f := finalBlock F m N B ψ with hf
  set E₀ := blockStart F m N e ψ f with hE₀
  have hflag : ∀ i < N, ∀ j < m, (F j).flag (ψ f i j) = 0 :=
    blockEvents_eq_nil.1 (finalBlock_spec hF hB ψ hψ)
  have hsplit := Finset.sum_range_succ (fun b => blockFaults F m N (ψ b)) f
  have hfin : blockFaults F m N (ψ f) ≤ t := by omega
  have hbefore : ∑ k ∈ range f, blockFaults F m N (ψ k) ≤ t := by omega
  have hGm : ∀ j, ((F j).masked (M j) (j < m)).IsMeasStep (M j) t := fun j =>
    FlagGadget.masked_isMeasStep (hF j)
  obtain ⟨q, hqN, hagr, g, hg, hm⟩ :=
    shor_core hV hMV hGm hN E₀ (ψ f) (by exact hfin)
  have hψt : ∀ i < N, roundFaults (fun j => (F j).masked (M j) (j < m)) m (ψ f i) ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => roundFaults (flagSteps F) m (ψ f i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) hfin
  obtain ⟨E₁, hE₁, hmE⟩ := shorTraj_spec hMV hGm E₀ (ψ f) hψt 0 q (Nat.zero_le q) hqN
  obtain ⟨x, hx, hmx⟩ := blocks_exists_flagErr (b := f) hMV hF e ψ hbefore
  rw [shorTraj_masked hflag E₀ q hqN] at hagr hmE
  rw [shorTraj_masked hflag E₀ q hqN, shorTraj_masked hflag E₀ N le_rfl] at hm
  rw [agreed_masked hflag] at hagr
  refine ⟨q, hqN, hagr, ⟨x + E₁, ?_, ?_⟩, g, hg, ?_⟩
  · rw [add_comm x E₁, add_comm (∑ k ∈ range f, _)]
    exact add_mem_flagErr_of_weight _ hE₁ hx
  · have h0 : shorTraj (fun j => (F j).masked (M j) (j < m)) m E₀ (ψ f) 0 = E₀ := rfl
    rw [h0] at hmE
    rw [show shorTraj (flagSteps F) m E₀ (ψ f) q + e + (x + E₁) =
      (shorTraj (flagSteps F) m E₀ (ψ f) q + E₀ + E₁) + (E₀ + e + x) by f2_abel]
    exact V.add_mem hmE hmx
  · exact hm

end Frames

/-! ### Fault tolerance -/

section Main

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*} {Λ : Type*}
  [Zero Λ] {m : ℕ} {F : (j : ℕ) → FlagGadget ι (Ψ j) Λ} {M : ℕ → Symp ι F2}
  {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {t : ℕ}

/-- **Flag error correction for `t` faults is fault tolerant.** Let the generators
`M 0, …, M (m - 1)` span the stabilizer space `V`, let every `F j` be a `t`-flag gadget for
`M j` with flagged error sets `H j`, let the flagged errors be distinguishable
(`FlagDistinguishable V H t`, which contains distance `2 t + 1`), and let `N ≥ (t + 1)²` and
`B ≥ t + 1`. Then the flag protocol satisfies ECRP and ECCP for `t` faults. -/
theorem flagShorEC_isFTEC (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = V)
    (hF : ∀ j < m, (F j).IsTFlag (M j) t (H j)) (hH : FlagDistinguishable V H t) {N B : ℕ}
    (hN : (t + 1) * (t + 1) ≤ N) (hB : t + 1 ≤ B) :
    (flagShorEC F m M H t N B).IsFTEC V t := by
  have hMV : ∀ j < m, M j ∈ V := fun j hj => generators_mem hM ⟨j, hj⟩
  have hsplit : ∀ (ψ : ℕ → (j : ℕ) → Ψ j) (q : ℕ), q ≤ N →
      ∑ i ∈ Ico 0 q, roundFaults (flagSteps F) m (ψ i) +
        ∑ i ∈ Ico q N, roundFaults (flagSteps F) m (ψ i) = blockFaults F m N ψ :=
    fun ψ q hq => by
      rw [Finset.sum_Ico_consecutive _ (Nat.zero_le q) hq, blockFaults, Finset.range_eq_Ico]
  refine ⟨fun e φ hφ => ?_, fun r e l φ hl hdec hrs => ?_⟩
  · dsimp only [flagShorEC]
    have hφ' : (∑ b ∈ range (finalBlock F m N B φ.blocks + 1), blockFaults F m N (φ.blocks b)) +
        Symp.weight φ.corr ≤ t := hφ
    clear hφ
    have hlast := Finset.sum_range_succ (fun b => blockFaults F m N (φ.blocks b))
      (finalBlock F m N B φ.blocks)
    obtain ⟨q, hqN, hagr, -, g, hg, hm⟩ := flagShor_core hV hMV hF hN hB e φ.blocks (by omega)
    set f := finalBlock F m N B φ.blocks with hf
    rw [hagr]
    set S := shorTraj (flagSteps F) m (blockStart F m N e φ.blocks f) (φ.blocks f) q
    set y := flagShorDecoder (fun j : Fin m => M j) H t (allEvents F m N φ.blocks f)
      (syn (fun j : Fin m => M j) S)
    have hy : y + S ∈ Symp.dual V := (syn_eq_syn_iff hM).1 (flagShorDecoder_syn _ S)
    refine ⟨g + φ.corr, ?_, ?_⟩
    · have := hsplit (φ.blocks f) q hqN
      have := Symp.weight_add_le g φ.corr
      omega
    · rw [show blockStart F m N e φ.blocks (f + 1) + y + φ.corr + (g + φ.corr) =
        (blockStart F m N e φ.blocks (f + 1) + S + g) + (y + S) by f2_abel]
      exact (Symp.dual V).add_mem (hV hm) hy
  · dsimp only [flagShorEC]
    have hrs' : r + ((∑ b ∈ range (finalBlock F m N B φ.blocks + 1),
        blockFaults F m N (φ.blocks b)) + Symp.weight φ.corr) ≤ t := hrs
    clear hrs
    have hlast := Finset.sum_range_succ (fun b => blockFaults F m N (φ.blocks b))
      (finalBlock F m N B φ.blocks)
    obtain ⟨f₀, hf₀, hm₀⟩ := hdec
    obtain ⟨q, hqN, hagr, ⟨x, hx, hmx⟩, g, hg, hm⟩ :=
      flagShor_core hV hMV hF hN hB e φ.blocks (by omega)
    set f := finalBlock F m N B φ.blocks with hf
    rw [hagr]
    set S := shorTraj (flagSteps F) m (blockStart F m N e φ.blocks f) (φ.blocks f) q
    set L := allEvents F m N φ.blocks f
    have hsq := hsplit (φ.blocks f) q hqN
    have hz : f₀ + x ∈ FlagErr H L t :=
      flagErr_mono L (by omega) (add_mem_flagErr_of_weight L hf₀ hx)
    have hSz : S + l + (f₀ + x) ∈ V := by
      rw [show S + l + (f₀ + x) = (S + e + x) + (e + f₀ + l) by f2_abel]
      exact V.add_mem hmx hm₀
    have hsyn : syn (fun j : Fin m => M j) S = syn (fun j : Fin m => M j) (f₀ + x) := by
      refine (syn_eq_syn_iff hM).2 ?_
      rw [show S + (f₀ + x) = (S + l + (f₀ + x)) + l by f2_abel]
      exact (Symp.dual V).add_mem (hV hSz) hl
    rw [hsyn]
    set y := flagShorDecoder (fun j : Fin m => M j) H t L (syn (fun j : Fin m => M j) (f₀ + x))
    have hyL : y ∈ FlagErr H L t := flagShorDecoder_mem hz
    have hzy : f₀ + x + y ∈ V := by
      refine hH L _ _ hz hyL ?_
      rw [add_comm]
      exact (syn_eq_syn_iff hM).1 (flagShorDecoder_syn L (f₀ + x))
    refine ⟨g + φ.corr, ?_, ?_⟩
    · have := Symp.weight_add_le g φ.corr
      omega
    · rw [show blockStart F m N e φ.blocks (f + 1) + y + φ.corr + (g + φ.corr) + l =
        (blockStart F m N e φ.blocks (f + 1) + S + g) + (S + l + (f₀ + x)) + (f₀ + x + y) by
          f2_abel]
      exact V.add_mem (V.add_mem hm hSz) hzy

end Main

end PauliFrame
