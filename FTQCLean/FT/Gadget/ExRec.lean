/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Conditions
import FTQCLean.FT.Threshold.Reduction.LevelReduction

/-!
# Extended rectangles

In the encoded circuit every location of the original circuit becomes a *rectangle*: its gadget
followed by error correction. The *extended rectangle* (exRec) of a location also contains the
error correction before the gadget, so that consecutive exRecs overlap. For a code correcting
`t` errors an exRec is *good* if it contains at most `t` faults and *bad* otherwise; a rectangle
is *correct* if the ideal decoder can be moved through it, turning it into the ideal operation.

**Good exRecs.** If the gadgets satisfy the conditions of `FTQCLean.FT.Gadget.Conditions`, the
rectangle of a good exRec is correct. For a gate with `s₁`, `s₂`, `s₃` faults in the leading
error correction, the gate and the trailing error correction, `s₁ + s₂ + s₃ ≤ t`, the notes
argue in four steps: the leading correction leaves at most `s₁` errors (EC-A), the gate is correct
on such inputs and leaves at most `s₁ + s₂` errors (gate propagation and correctness), and the
trailing correction then does not change the decoded state (EC-B). This is
`FT.IsFTGate.rec_correct`; preparation and measurement are `FT.IsFTPrep.rec_correct` and
`FT.IsFTMeas.rec_correct`. Since the rectangle of an exRec is the leading error correction of
the next one, `rec_correct_of_mem` takes the leading part as any operation whose output has at
most `s₁` errors, which strings rectangles together.

**Bad exRecs and level reduction.** Moving the unitary decoder through a bad exRec replaces it
by a faulty location of the original circuit. The notes resolve the overlap of exRecs by
*truncation*: going backwards in time, the exRec of a location loses the error correction it
shares with a later bad exRec, and it is bad if the truncated exRec still contains more than `t`
faults. `FT.truncBad` is this procedure. The bad truncated exRecs have pairwise disjoint sets of
`t + 1` faults, each inside the exRec of its location, so that the probability of an effective
fault path `F` is at most `(A.choose (t + 1) * p ^ (t + 1)) ^ |F|` when exRecs have at most `A`
locations: `FT.LevelReduction.ofExRec` packages this as a `LevelReduction`, with the simulation
of the encoded circuit by the effective circuit (the passage through the unitary decoder,
`FTQCLean.FT.Gadget.UnitaryDecoder`) as hypothesis. For a chain of locations on a register with
a unitary decoder this hypothesis is proved from the conditions of fault tolerance of the
gadgets in `FTQCLean.FT.Gadget.EncodedChain` (`FT.EncodedChain.levelReduction`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3.

## Main definitions

* `FT.truncBad`: the locations whose truncated exRec is bad.
* `FT.LevelReduction.ofExRec`: the level reduction of a simulation by exRecs.

## Main statements

* `FT.IsFTGate.rec_correct`: a good gate exRec contains a correct rectangle.
* `FT.IsFTPrep.rec_correct`, `FT.IsFTMeas.rec_correct`: the same for preparation and
  measurement.
* `FT.exists_disjoint_witness_truncBad`: bad truncated exRecs have disjoint witnesses.
* `FT.levelReduces_ofExRec`: the effective noise rate `A.choose (t + 1) * p ^ (t + 1)`.
-/

open Matrix Finset

namespace FT

variable {X Y Λ Λ' K K' B B₁ B₂ β β' : Type*}

/-! ### Good exRecs contain correct rectangles -/

section Good

variable [Fintype X] [Fintype Y] [Fintype Λ] [Fintype K] [Fintype K'] [Fintype B] [Fintype B₁]
  [Fintype B₂] [Fintype β] [Fintype β'] [DecidableEq X] [DecidableEq Y]

/-- Correctness of a rectangle after any operation leaving at most `σ₁` errors: if the gate
gadget has `s` faults and the trailing error correction `σ₂` faults with
`∑ σ₁ + s + ∑ σ₂ ≤ t`, decoding after `W₁`, the gate and the error correction equals decoding
after `W₁` followed by the ideal gate (Trivedi, NAT3045 (2026), Part 3, §1.3, the example of an
exRec containing a single gate). -/
theorem IsFTGate.rec_correct_of_mem {t : ℕ} {In : CodeReg X Λ K β} {Out : CodeReg Y Λ' K' β'}
    {U : Matrix Λ' Λ ℂ} {G : Gadget ℕ X Y B} {E₂ : Gadget (β' → ℕ) Y Y B₂}
    (hG : IsFTGate t In Out U G) (hE₂ : IsFTEC t Out E₂) {σ₁ : β → ℕ} {s : ℕ} {σ₂ : β' → ℕ}
    (hgood : ∑ b, σ₁ b + s + ∑ b, σ₂ b ≤ t) {W₁ : B₁ → Matrix X X ℂ}
    (hW₁ : ∀ c (x : X → ℂ), W₁ c *ᵥ x ∈ In.err σ₁) {W : B → Matrix Y X ℂ} (hW : W ∈ G s)
    {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E₂ σ₂) (x y : X → ℂ) :
    decodeOut Out.dec (kcomp (kcomp W₂ W) W₁) x y = U * decodeOut In.dec W₁ x y * Uᴴ := by
  have hgate : ∑ b, σ₁ b + s ≤ t := le_trans (Nat.le_add_right _ _) hgood
  rw [decodeOut_kcomp, decodeOut_eq_sum_idK In.dec W₁, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  have hu := hW₁ c₁ x
  have hv := hW₁ c₁ y
  rw [decodeOut_kcomp, ← hG.correct s σ₁ hgate W hW _ hu _ hv, decodeOut_eq_sum_idK Out.dec W]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine hE₂.correct σ₂ (fun _ => ∑ b, σ₁ b + s) (fun b => ?_) W₂ hW₂ _
    (hG.prop s σ₁ hgate W hW c _ hu) _ (hG.prop s σ₁ hgate W hW c _ hv)
  exact le_trans (Nat.add_le_add_left (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)) _)
    hgood

/-- **A good gate exRec contains a correct rectangle** (Trivedi, NAT3045 (2026), Part 3, §1.3).
With `σ₁`, `s` and `σ₂` faults in the leading error correction, the gate and the trailing error
correction, and `∑ σ₁ + s + ∑ σ₂ ≤ t`, the decoder can be moved through the rectangle:
`D ∘ EC ∘ G ∘ EC = U ∘ D ∘ EC`, as channels on all operators `x y†`. -/
theorem IsFTGate.rec_correct {t : ℕ} {In : CodeReg X Λ K β} {Out : CodeReg Y Λ' K' β'}
    {U : Matrix Λ' Λ ℂ} {G : Gadget ℕ X Y B} {E₁ : Gadget (β → ℕ) X X B₁}
    {E₂ : Gadget (β' → ℕ) Y Y B₂} (hE₁ : IsFTEC t In E₁) (hG : IsFTGate t In Out U G)
    (hE₂ : IsFTEC t Out E₂) {σ₁ : β → ℕ} {s : ℕ} {σ₂ : β' → ℕ}
    (hgood : ∑ b, σ₁ b + s + ∑ b, σ₂ b ≤ t) {W₁ : B₁ → Matrix X X ℂ} (hW₁ : W₁ ∈ E₁ σ₁)
    {W : B → Matrix Y X ℂ} (hW : W ∈ G s) {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E₂ σ₂)
    (x y : X → ℂ) :
    decodeOut Out.dec (kcomp (kcomp W₂ W) W₁) x y = U * decodeOut In.dec W₁ x y * Uᴴ := by
  refine hG.rec_correct_of_mem hE₂ hgood (fun c x => hE₁.prop σ₁ (fun b => ?_) W₁ hW₁ c x)
    hW hW₂ x y
  calc σ₁ b ≤ ∑ b, σ₁ b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
    _ ≤ t := le_trans (le_trans (Nat.le_add_right _ s) (Nat.le_add_right _ _)) hgood

/-- **A good preparation exRec contains a correct rectangle** (Trivedi, NAT3045 (2026), Part 3,
§1.3). With `s` faults in the preparation and `σ` in the following error correction,
`s + ∑ σ ≤ t`, decoding the output gives the ideal state. -/
theorem IsFTPrep.rec_correct {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} {E : Gadget (β' → ℕ) Y Y B₂} (hP : IsFTPrep t Out ψ P)
    (hE : IsFTEC t Out E) {s : ℕ} {σ : β' → ℕ} (hgood : s + ∑ b, σ b ≤ t)
    {W : B → Matrix Y Unit ℂ} (hW : W ∈ P s) {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E σ) :
    decodeOut Out.dec (kcomp W₂ W) (fun _ => 1) (fun _ => 1) = vecMulVec ψ (star ψ) := by
  have hs : s ≤ t := le_trans (Nat.le_add_right _ _) hgood
  rw [decodeOut_kcomp, ← hP.correct s hs W hW, decodeOut_eq_sum_idK Out.dec W]
  refine Finset.sum_congr rfl fun c _ => hE.correct σ (fun _ => s) (fun b => ?_) W₂ hW₂ _
    (hP.prop s hs W hW c) _ (hP.prop s hs W hW c)
  exact le_trans (Nat.add_le_add_left (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)) _)
    hgood

omit [Fintype Λ] in
/-- **A good measurement exRec contains a correct rectangle** (Trivedi, NAT3045 (2026), Part 3,
§1.3). With `σ` faults in the preceding error correction and `s` in the measurement,
`∑ σ + s ≤ t`, the outcome distribution after the error correction is that of the ideal
measurement of the decoded output of the error correction. -/
theorem IsFTMeas.rec_correct {t : ℕ} {In : CodeReg X Λ K β} {M : Gadget ℕ X Unit (Λ × B)}
    {E : Gadget (β → ℕ) X X B₁} (hE : IsFTEC t In E) (hM : IsFTMeas t In M) {σ : β → ℕ}
    {s : ℕ} (hgood : ∑ b, σ b + s ≤ t) {W₁ : B₁ → Matrix X X ℂ} (hW₁ : W₁ ∈ E σ)
    {W : Λ × B → Matrix Unit X ℂ} (hW : W ∈ M s) (x y : X → ℂ) (m : Λ) :
    ∑ c₁, ∑ c, (W (m, c) *ᵥ (W₁ c₁ *ᵥ x)) () * star ((W (m, c) *ᵥ (W₁ c₁ *ᵥ y)) ()) =
      decodeOut In.dec W₁ x y m m := by
  rw [decodeOut_eq_sum_idK In.dec W₁]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  have hσ : ∀ b, σ b ≤ t := fun b =>
    le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b))
      (le_trans (Nat.le_add_right _ _) hgood)
  exact hM.correct s σ hgood W hW _ (hE.prop σ hσ W₁ hW₁ c₁ x) _ (hE.prop σ hσ W₁ hW₁ c₁ y) m

end Good

/-! ### Truncated exRecs and level reduction -/

section Truncation

variable {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀]

/-- The locations of the original circuit whose truncated exRec is bad, for the fault path `Φ`
of the encoded circuit, the exRecs `E L` and the locations listed in time order. Going
backwards in time, the exRec of `L` is truncated by removing the locations of the exRecs of the
later bad locations, and `L` is bad if at least `t + 1` faults remain (Trivedi, NAT3045 (2026),
Part 3, §1.3, truncated exRecs). -/
def truncBad (E : Loc₀ → Finset Loc₁) (t : ℕ) : List Loc₀ → Finset Loc₁ → Finset Loc₀
  | [], _ => ∅
  | L :: l, Φ =>
    if t + 1 ≤ #(Φ ∩ (E L \ (truncBad E t l Φ).biUnion E)) then insert L (truncBad E t l Φ)
    else truncBad E t l Φ

theorem truncBad_subset (E : Loc₀ → Finset Loc₁) (t : ℕ) (l : List Loc₀) (Φ : Finset Loc₁) :
    truncBad E t l Φ ⊆ l.toFinset := by
  induction l with
  | nil => simp [truncBad]
  | cons L l ih =>
    simp only [truncBad, List.toFinset_cons]
    split_ifs
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

/-- Without faults no truncated exRec is bad. -/
theorem truncBad_empty (E : Loc₀ → Finset Loc₁) (t : ℕ) (l : List Loc₀) :
    truncBad E t l ∅ = ∅ := by
  induction l with
  | nil => rfl
  | cons L l ih => simp [truncBad, ih]

/-- The bad truncated exRecs have pairwise disjoint witnesses: sets of `t + 1` faults of the
fault path, each inside the exRec of its location (Trivedi, NAT3045 (2026), Part 3, §1.3, step
(1) of the bound on the probability of an effective fault path). -/
theorem exists_disjoint_witness_truncBad (E : Loc₀ → Finset Loc₁) (t : ℕ) (l : List Loc₀)
    (hl : l.Nodup) (Φ : Finset Loc₁) : ∃ g : Loc₀ → Finset Loc₁,
      (∀ L ∈ truncBad E t l Φ, g L ∈ (E L).powersetCard (t + 1) ∧ g L ⊆ Φ) ∧
        ∀ L ∈ truncBad E t l Φ, ∀ L' ∈ truncBad E t l Φ, L ≠ L' → Disjoint (g L) (g L') := by
  induction l with
  | nil => exact ⟨fun _ => ∅, by simp [truncBad], by simp [truncBad]⟩
  | cons L l ih =>
    obtain ⟨hL, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨g, hg, hd⟩ := ih hl'
    have hLB : L ∉ truncBad E t l Φ := fun h => hL (by simpa using truncBad_subset E t l Φ h)
    have hne' : ∀ L' ∈ truncBad E t l Φ, L' ≠ L := fun L' hL' h => hLB (by rw [← h]; exact hL')
    simp only [truncBad]
    split_ifs with hbad
    · obtain ⟨w, hw, hwc⟩ := exists_subset_card_eq hbad
      refine ⟨Function.update g L w, fun L' hL' => ?_, fun L₁ h₁ L₂ h₂ hne => ?_⟩
      · rcases mem_insert.mp hL' with e | hL'
        · rw [e, Function.update_self]
          refine ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, hwc⟩, fun x hx => (mem_inter.mp (hw hx)).1⟩
          exact (mem_sdiff.mp (mem_inter.mp (hw hx)).2).1
        · rw [Function.update_of_ne (hne' _ hL')]
          exact hg L' hL'
      · have key : ∀ L' ∈ truncBad E t l Φ, Disjoint w (g L') := fun L' hL' => by
          refine disjoint_left.mpr fun x hxw hxg => ?_
          have h1 := (mem_sdiff.mp (mem_inter.mp (hw hxw)).2).2
          exact h1 (mem_biUnion.mpr ⟨L', hL', (mem_powersetCard.mp (hg L' hL').1).1 hxg⟩)
        rcases mem_insert.mp h₁ with e₁ | h₁' <;> rcases mem_insert.mp h₂ with e₂ | h₂'
        · exact absurd (e₁.trans e₂.symm) hne
        · rw [e₁, Function.update_self, Function.update_of_ne (hne' _ h₂')]
          exact key _ h₂'
        · rw [e₂, Function.update_self, Function.update_of_ne (hne' _ h₁')]
          exact (key _ h₁').symm
        · rw [Function.update_of_ne (hne' _ h₁'), Function.update_of_ne (hne' _ h₂')]
          exact hd L₁ h₁' L₂ h₂' hne
    · exact ⟨g, hg, hd⟩

variable {Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}

/-- **Level reduction by exRecs** (Trivedi, NAT3045 (2026), Part 3, §1.3). Given the exRecs
`E L` of the locations of the original circuit `N₀`, listed in time order without repetition,
and the simulation of the encoded circuit `N₁` confined to a fault path `Φ` by `N₀` confined to
the locations whose truncated exRec is bad (the unitary decoder moved through the circuit, good
exRecs becoming ideal locations and bad ones effective faults), the malignant sets of `L` are the
sets of `t + 1` locations of its exRec. -/
def LevelReduction.ofExRec (E : Loc₀ → Finset Loc₁) (t : ℕ) (l : List Loc₀) (hl : l.Nodup)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real (truncBad E t l Φ),
      N₀.out r' = N₁.out r) : LevelReduction N₁ N₀ where
  bad := truncBad E t l
  malignant L := (E L).powersetCard (t + 1)
  sim := sim
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := exists_disjoint_witness_truncBad E t l hl Φ
    exact ⟨g, hg, hd⟩

/-- **The effective noise rate** (Trivedi, NAT3045 (2026), Part 3, §1.3): if every exRec has at
most `A` locations, adversarial local stochastic noise of rate `p` on the encoded circuit is
simulated by adversarial local stochastic noise of rate `p_eff = A.choose (t + 1) * p ^ (t + 1)`
on the original circuit. -/
theorem levelReduces_ofExRec {I : Type*} [Fintype I] [Finite Loc₁] (E : Loc₀ → Finset Loc₁)
    (t : ℕ) (l : List Loc₀) (hl : l.Nodup)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real (truncBad E t l Φ),
      N₀.out r' = N₁.out r) {A : ℕ} (hA : ∀ L, #(E L) ≤ A) {p : ℝ} (hp : 0 ≤ p) :
    LevelReduces I N₁ N₀ p (A.choose (t + 1) * p ^ (t + 1)) :=
  (LevelReduction.ofExRec E t l hl sim).levelReduces_choose E (fun _ => subset_rfl) hA hp

end Truncation

end FT
