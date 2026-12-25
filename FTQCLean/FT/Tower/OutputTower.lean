/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.OutputRegion
import FTQCLean.FT.DecodingNoise

/-!
# The Steane tower with decoded outputs

A factory of ancillas is a circuit `C` that is simulated with `k` levels of the Steane code and
whose outputs are decoded level by level. This file defines the tower and proves that its output is
that of `C`, with errors that are local stochastic at a rate that does not depend on `k`.

## Main statements

* `STower.OutCircuit`, `STower.OutCircuit.next`, `STower.OutCircuit.tower`: circuits with outputs,
  one level `FT(C)` with decoded outputs, and the tower.
* `STower.OutCircuit.tower_out` (**the recursion over the levels**): for all Pauli faults in `Φ`,
  the outputs of the tower, corrected from the record, are those of `C` with some faults, which are
  zero if `Φ` contains no set of `common`; the Pauli error on the output `i` is zero unless `Φ`
  contains a set of `wit i`.
* `STower.OutCircuit.isNearLS_tower`: under local stochastic noise of rate `p`, with
  `2 · 327645 p ≤ 1`, the outputs with an error are local stochastic of rate `1644 p`, up to a
  failure of weight `|C| (327645 p) ^ (2 ^ k) / 327645`.
* `STower.OutCircuit.card_tower_le`: the tower has at most `462 ^ k |C|` locations.

## Restrictions

Clifford circuits, the Steane code, and Pauli faults that do not depend on the measurement
outcomes. The classical computation has no faults and takes no time. Only the listed locations have
faults: the program is a list of locations, and a qubit that waits while others act has a fault only
if this wait is in the list. The gadgets of the simulation do not list all their waits.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Theorem 14.6. The constants are not from the sources.
-/

open Finset Matrix CSSTower STower HTower ConstantOverheadTeleport DecodingNoise

namespace STower

section Ops

variable {Q I : Type} [Fintype Q] [Fintype I]

/-- The Pauli operator on the outputs `o i` with the `X` word `a` and the `Z` word `a'`. -/
noncomputable def opI (o : I → Q) (a a' : I → Bool) : PV Q :=
  (0, Function.extend o a fun _ => false, Function.extend o a' fun _ => false)

/-- The sign (as a bit) of a Pauli error `e` of the outputs on the operator with the words `a`,
`a'`. -/
def sgnI (e : (I → Bool) × (I → Bool)) (a a' : I → Bool) : Bool := e.1 ⬝ᵥ a' + e.2 ⬝ᵥ a

theorem dot_extend {o : I → Q} (ho : Function.Injective o) (v : Q → Bool) (a : I → Bool) :
    v ⬝ᵥ (Function.extend o a fun _ => false) = (v ∘ o) ⬝ᵥ a := by
  refine (Fintype.sum_of_injective o ho _ _ (fun q hq => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hq)]
    exact Bool.and_false _
  · simp [ho.extend_apply]

theorem sgnI_add (e f : (I → Bool) × (I → Bool)) (a a' : I → Bool) :
    sgnI (e + f) a a' = sgnI e a a' + sgnI f a a' := by
  simp only [sgnI, Prod.fst_add, Prod.snd_add, add_dotProduct]
  abel

end Ops

/-! ### One step -/

/-- **A circuit with outputs** `o i`: distinct qubits with regions, every location acting on
prepared qubits. -/
structure OutCircuit (Out I : Type) where
  /-- The circuit. -/
  C : Circuit Out
  /-- The outputs. -/
  o : I → C.Q
  inj : Function.Injective o
  /-- The regions of the outputs. -/
  regs : OutRegions C o
  pf : PrepFirstH C.gates ∅ C.prog

namespace OutCircuit

variable {Out I : Type} [Fintype I] [DecidableEq I]

/-- **One level**: `FT(C)` with decoded outputs, the waits of `C` on unprepared qubits being turned
into preparations. -/
noncomputable def next (T : OutCircuit Out I) : OutCircuit Out I where
  C := dft T.C.fixC T.o
  o := outN T.C.fixC T.o
  inj _ _ h := T.inj (Sum.inl_injective (congrArg Prod.fst h))
  regs := T.regs.fixC.dft T.inj
  pf := prepFirstH_dft (C := T.C.fixC) T.regs.fixC (prepFirstH_sft_fixC T.C T.pf)

/-- **The tower with decoded outputs**. -/
noncomputable def tower (T : OutCircuit Out I) : ℕ → OutCircuit Out I
  | 0 => T
  | k + 1 => (T.tower k).next

/-- A location of `FT(C)`, as a location of `FT(C)` with decoded outputs. -/
def inlN (T : OutCircuit Out I) (s : (sft T.C.fixC).L) : T.next.C.L := Sum.inl s

theorem inlN_injective (T : OutCircuit Out I) : Function.Injective T.inlN :=
  Sum.inl_injective

/-- The extended rectangle of a location, in `FT(C)` with decoded outputs. -/
noncomputable def rect (T : OutCircuit Out I) (l : T.C.L) : Finset T.next.C.L :=
  ((wir T.C.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) l fun _ => false).image
    T.inlN

/-- The sets of faults that can make a location fail: the pairs of its extended rectangle. -/
noncomputable def mal (T : OutCircuit Out I) (l : T.C.L) : Finset (Finset T.next.C.L) :=
  (T.rect l).powersetCard 2

/-- The faults in `FT(C)`, without the decoders. -/
noncomputable def low (T : OutCircuit Out I) (Φ : Finset T.next.C.L) : Finset (sft T.C.fixC).L :=
  Φ.preimage T.inlN T.inlN_injective.injOn

/-- The locations of `C` that fail for the faults `Φ`. -/
noncomputable def bad (T : OutCircuit Out I) (Φ : Finset T.next.C.L) : Finset T.C.L :=
  badX T.C.fixC.nodup (T.low Φ)

/-- The locations next to the output `i`: the extended rectangle of the last wait, and the
decoder. -/
noncomputable def near (T : OutCircuit Out I) (i : I) : Finset T.next.C.L :=
  T.rect (T.regs.last i) ∪ univ.image fun n : Fin 12 => (Sum.inr (i, n) : T.next.C.L)

theorem card_rect_le (T : OutCircuit Out I) (l : T.C.L) : #(T.rect l) ≤ 810 :=
  card_image_le.trans (card_exRec_le T.C.fixC.toHCircuit.toCircuit l _)

theorem card_near_le (T : OutCircuit Out I) (i : I) : #(T.near i) ≤ 822 :=
  (card_union_le _ _).trans (add_le_add (T.card_rect_le _) (card_image_le.trans (card_fin 12).le))

theorem card_mal_le (T : OutCircuit Out I) (l : T.C.L) : #(T.mal l) ≤ 327645 := by
  rw [mal, card_powersetCard]
  exact (Nat.choose_le_choose 2 (T.card_rect_le l)).trans (Nat.choose_two_right 810).le

/-- **The overhead of one level.** -/
theorem card_next_le (T : OutCircuit Out I) :
    Fintype.card T.next.C.L ≤ 462 * Fintype.card T.C.L := by
  have h1 : Fintype.card T.next.C.L = Fintype.card (sft T.C.fixC).L + Fintype.card I * 12 := by
    change Fintype.card ((sft T.C.fixC).L ⊕ (I × Fin 12)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h2 : Fintype.card I ≤ Fintype.card T.C.L :=
    Fintype.card_le_of_injective T.regs.last fun i j h => by
      by_contra hij
      exact Set.disjoint_left.1 (T.regs.disjoint i j hij) (T.regs.last_mem i)
        (h ▸ T.regs.last_mem j)
  have h3 : Fintype.card (sft T.C.fixC).L ≤ 450 * Fintype.card T.C.L := card_sft_le T.C.fixC
  omega

/-- **The overhead of the tower**: at most `462 ^ k` times the locations of `C`. -/
theorem card_tower_le (T : OutCircuit Out I) (k : ℕ) :
    Fintype.card (T.tower k).C.L ≤ 462 ^ k * Fintype.card T.C.L := by
  induction k with
  | zero => exact (one_mul _).ge
  | succ k ih =>
    refine ((T.tower k).card_next_le).trans ((Nat.mul_le_mul_left _ ih).trans (le_of_eq ?_))
    ring

/-- The failing locations have disjoint witnesses. -/
theorem exists_wit (T : OutCircuit Out I) (Φ : Finset T.next.C.L) :
    ∃ g : T.C.L → Finset T.next.C.L, (∀ l ∈ T.bad Φ, g l ∈ T.mal l ∧ g l ⊆ Φ) ∧
      ∀ l ∈ T.bad Φ, ∀ l' ∈ T.bad Φ, l ≠ l' → Disjoint (g l) (g l') := by
  obtain ⟨g, h1, h2⟩ := (wir T.C.fixC.nodup).exists_disjoint_witness_full (t := 1) (T.low Φ)
  refine ⟨fun l => (g l).image T.inlN, fun l hl => ?_, fun l hl l' hl' hne =>
    (disjoint_image T.inlN_injective).2 (h2 l hl l' hl' hne)⟩
  obtain ⟨h3, h4⟩ := h1 l hl
  obtain ⟨h5, h6⟩ := mem_powersetCard.1 h3
  exact ⟨mem_powersetCard.2 ⟨image_subset_image h5,
    (card_image_of_injective _ T.inlN_injective).trans h6⟩,
    image_subset_iff.2 fun s hs => mem_preimage.1 (h4 hs)⟩

/-- An output without faults near it is clean. -/
theorem cleanOut (T : OutCircuit Out I) {Φ : Finset T.next.C.L} {F : T.next.C.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) {i : I} (hi : Disjoint (T.near i) Φ) :
    CleanOut T.C.fixC T.o (T.low Φ) F i := by
  have h0 : ∀ s ∈ T.near i, F s = 0 := fun s hs => hF s (disjoint_left.1 hi hs)
  have h1 : ∀ s ∈ (wir T.C.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (T.regs.last i) (fun _ => false), F (T.inlN s) = 0 := fun s hs =>
    h0 _ (mem_union_left _ (mem_image_of_mem _ hs))
  obtain ⟨A, B, e1, e2, -⟩ := T.regs.fixC.last_spec i
  refine ⟨A, B, T.regs.last i, e1, e2, (T.regs.plain i).1, (T.regs.plain i).2, fun hb => ?_,
    fun g => h1 _ ?_, fun k hk _ a => h1 _ ?_, fun n => h0 _ ?_⟩
  · obtain ⟨g, hg, -⟩ := T.exists_wit Φ
    obtain ⟨h2, h3⟩ := hg _ (show T.regs.last i ∈ T.bad Φ from hb)
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
    obtain ⟨s, hs⟩ := card_pos.1 (h5 ▸ two_pos)
    exact disjoint_left.1 hi (mem_union_left _ (h4 hs)) (h3 hs)
  · refine ((wir T.C.fixC.nodup).mem_exRec (Lg := fun _ => HLoc)).2 ?_
    exact ((wir T.C.fixC.nodup).inExRec_gad (Lg := fun _ => HLoc) _ _ _ g).2 rfl
  · refine ((wir T.C.fixC.nodup).mem_exRec (Lg := fun _ => HLoc)).2 ?_
    exact ((wir T.C.fixC.nodup).inExRec_ec _ _ k a).2 (Or.inl hk)
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ n))

/-- The record of `C` decoded from a record of the next level. -/
def decN (T : OutCircuit Out I) (r : T.next.C.L → Bool) : T.C.L → Bool :=
  decS T.C.fixC (r ∘ Sum.inl)

/-- The correction of the outputs computed at the next level. -/
def corN (T : OutCircuit Out I) (r : T.next.C.L → Bool) : (I → Bool) × (I → Bool) :=
  ((outCor T.C.fixC (r ∘ Sum.inl)).1 ∘ T.o, (outCor T.C.fixC (r ∘ Sum.inl)).2 ∘ T.o)

theorem lay_extend (T : OutCircuit Out I) (a a' : I → Bool) :
    outOp T.C.fixC (Function.extend T.o a fun _ => false) (Function.extend T.o a' fun _ => false) =
      opI T.next.o a a' := by
  have h : ∀ a : I → Bool, lay at2 (dbl (Function.extend T.o a fun _ => false)) =
      Function.extend T.next.o a fun _ => false := fun a => by
    funext ⟨b, n⟩
    by_cases hb : ∃ i, T.next.o i = (b, n)
    · obtain ⟨i, hi⟩ := hb
      rw [← hi, T.next.inj.extend_apply]
      change (Function.extend T.o a (fun _ => false) (T.o i) && true) = _
      rw [T.inj.extend_apply, Bool.and_true]
    · rw [Function.extend_apply' _ _ _ hb]
      rcases b with q | b
      · by_cases hn : n = 2
        · have h1 : ¬ ∃ i, T.o i = q := fun ⟨i, hi⟩ => hb ⟨i, by rw [hn, ← hi]; rfl⟩
          change (Function.extend T.o a (fun _ => false) q && _) = _
          rw [Function.extend_apply' _ _ _ h1, Bool.false_and]
        · have h1 : ∀ n : Fin 7, n ≠ 2 → at2 n = false := by decide
          exact (congrArg (_ && ·) (h1 n hn)).trans (Bool.and_false _)
      · rfl
  exact Prod.ext rfl (Prod.ext (h a) (h a'))

omit [Fintype I] [DecidableEq I] in
theorem mem_prepSet (T : OutCircuit Out I) (i : I) : T.o i ∈ prepSet T.C.prog := by
  obtain ⟨A, B, h1, -, h3⟩ := T.regs.last_spec i
  exact h1 ▸ prepSet_append_left h3

/-- **One level, for the outputs.** -/
theorem step (T : OutCircuit Out I) {Φ : Finset T.next.C.L} {F : T.next.C.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)), (∀ l, l ∉ T.bad Φ → G l = 0) ∧
      (∀ i, Disjoint (T.near i) Φ → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : T.C.L → Bool),
        ∑ r : T.next.C.L → Bool, (if T.decN r = s then sg (bf (sgnI (T.corN r) a a')) else 0) *
          T.next.C.outVal F (opI T.next.o a a') r =
        sg (bf (sgnI e a a')) * T.C.outVal G (opI T.o a a') s := by
  obtain ⟨G, e, h1, h2, h3⟩ := level_out T.C.fixC
    (CSSTower.prepFirstS_fixC T.C.toHCircuit.toCircuit T.pf.prepFirst) T.inj (fun i => by
      obtain ⟨A, B, e1, -, -⟩ := T.regs.fixC.last_spec i
      exact ⟨_, e1 ▸ List.mem_append_right _ List.mem_cons_self, List.mem_singleton_self _⟩)
    (Φ := T.low Φ) (F := F) fun s hs => hF _ fun h => hs (mem_preimage.2 h)
  refine ⟨G, (e.1 ∘ T.o, e.2 ∘ T.o), h1, fun i hi => h2 i (T.cleanOut hF hi), fun a a' s => ?_⟩
  have h4 := h3 (Function.extend T.o a fun _ => false) (Function.extend T.o a' fun _ => false)
    (fun q hq => ⟨Function.extend_apply' _ _ _ (by simpa using hq),
      Function.extend_apply' _ _ _ (by simpa using hq)⟩) s
  have h5 : ∀ e : (T.C.Q → Bool) × (T.C.Q → Bool), Circuit.errSign e (opI T.o a a') =
      sgnI (e.1 ∘ T.o, e.2 ∘ T.o) a a' := fun e =>
    congrArg₂ (· + ·) (dot_extend T.inj _ _) (dot_extend T.inj _ _)
  have h6 : T.C.fixC.outVal G (opI T.o a a') = T.C.outVal G (opI T.o a a') :=
    T.C.outVal_fixC T.pf G fun q hq => by
      have : ¬ ∃ i, T.o i = q := fun ⟨i, hi⟩ => hq (hi ▸ T.mem_prepSet i)
      exact ⟨Function.extend_apply' a (fun _ => false) q this,
        Function.extend_apply' a' (fun _ => false) q this⟩
  rw [T.lay_extend] at h4
  refine Eq.trans (sum_congr rfl fun r _ => ?_) (h4.trans
    (congrArg₂ (· * ·) (congrArg (fun x => (sg (bf x) : ℂ)) (h5 e)) (congrFun h6 s)))
  exact congrArg (· * _) (congrArg (fun x => if T.decN r = s then (sg (bf x) : ℂ) else 0)
    (h5 (outCor T.C.fixC (r ∘ Sum.inl))).symm)

/-! ### All levels -/

/-- The record of `C` decoded level by level. -/
noncomputable def recT (T : OutCircuit Out I) : ∀ k, ((T.tower k).C.L → Bool) → T.C.L → Bool
  | 0, r => r
  | k + 1, r => T.recT k ((T.tower k).decN r)

/-- The correction of the outputs computed from all levels. -/
noncomputable def corT (T : OutCircuit Out I) :
    ∀ k, ((T.tower k).C.L → Bool) → (I → Bool) × (I → Bool)
  | 0, _ => 0
  | k + 1, r => (T.tower k).corN r + T.corT k ((T.tower k).decN r)

/-- **The sets of faults that can make some location of `C` fail.** -/
noncomputable def common (T : OutCircuit Out I) : ∀ k, Finset (Finset (T.tower k).C.L)
  | 0 => univ.image fun l => {l}
  | k + 1 => (T.common k).biUnion (graft (T.tower k).mal)

/-- **The sets of faults that can make an error on the output `i`**, by a fault next to the output
at some level. -/
noncomputable def wit (T : OutCircuit Out I) (i : I) : ∀ k, Finset (Finset (T.tower k).C.L)
  | 0 => ∅
  | k + 1 => ((T.tower k).near i).image (fun l => {l}) ∪
      (T.wit i k).biUnion (graft (T.tower k).mal)

variable (T : OutCircuit Out I)

/-- A set of failing locations contains the faults of a set of the composed family. -/
theorem exists_graft {Φ : Finset T.next.C.L} {M : Finset T.C.L} (hM : M ⊆ T.bad Φ) :
    ∃ N ∈ graft T.mal M, N ⊆ Φ := by
  obtain ⟨g, h1, h2⟩ := T.exists_wit Φ
  exact ⟨M.biUnion g, mem_graft (fun l hl => (h1 l (hM hl)).1) fun l hl l' hl' =>
    h2 l (hM hl) l' (hM hl'), biUnion_subset.2 fun l hl => (h1 l (hM hl)).2⟩

/-- **The outputs of the tower.** For every fault path `F` in `Φ` on the level `k` of the tower
there are faults `G` of `C` and a Pauli error `e` of the outputs such that the output of the tower,
corrected as its record says, on the records that decode to `s`, is the output of `C` with the
faults `G` on the record `s`, with the error `e`. The faults `G` are zero unless `Φ` contains a set
of `common`, and the error on the output `i` is zero unless `Φ` contains a set of `wit i`. The
states are compared by all Pauli operators on the outputs. -/
theorem tower_out (k : ℕ) : ∀ {Φ : Finset (T.tower k).C.L} {F : (T.tower k).C.L → Fault},
    (∀ s, s ∉ Φ → F s = 0) →
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)),
      ((∀ M ∈ T.common k, ¬ M ⊆ Φ) → G = 0) ∧
      (∀ i, (∀ M ∈ T.wit i k, ¬ M ⊆ Φ) → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : T.C.L → Bool),
        ∑ r : (T.tower k).C.L → Bool, (if T.recT k r = s then
          sg (bf (sgnI (T.corT k r) a a')) else 0) *
            (T.tower k).C.outVal F (opI (T.tower k).o a a') r =
        sg (bf (sgnI e a a')) * T.C.outVal G (opI T.o a a') s := by
  induction k with
  | zero =>
    intro Φ F hF
    refine ⟨F, 0, fun h => funext fun l => hF l fun hl => h {l}
      (mem_image_of_mem _ (mem_univ l)) (singleton_subset_iff.2 hl), fun _ _ => ⟨rfl, rfl⟩,
      fun a a' s => ?_⟩
    have h0 : sgnI (0 : (I → Bool) × (I → Bool)) a a' = false := by
      simp only [sgnI, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, add_zero]
      rfl
    refine (sum_eq_single s (fun r _ hr => ?_) fun h => absurd (mem_univ s) h).trans ?_
    · exact mul_eq_zero_of_left (ite_eq_right hr) _
    · exact congrArg (· * _) (ite_eq_left rfl)
  | succ k ih =>
    intro Φ F hF
    obtain ⟨G₁, e₁, h1, h2, h3⟩ := (T.tower k).step hF
    obtain ⟨G, e, h4, h5, h6⟩ := ih (Φ := (T.tower k).bad Φ) (F := G₁) h1
    refine ⟨G, e₁ + e, fun h => h4 fun M hM hs => ?_, fun i hi => ?_, fun a a' s => ?_⟩
    · obtain ⟨N, hN, hs⟩ := (T.tower k).exists_graft hs
      exact h N (mem_biUnion.2 ⟨M, hM, hN⟩) hs
    · obtain ⟨x1, x2⟩ := h2 i (disjoint_left.2 fun l hl hs => hi {l}
        (mem_union_left _ (mem_image_of_mem _ hl)) (singleton_subset_iff.2 hs))
      obtain ⟨y1, y2⟩ := h5 i fun M hM hs => by
        obtain ⟨N, hN, hs⟩ := (T.tower k).exists_graft hs
        exact hi N (mem_union_right _ (mem_biUnion.2 ⟨M, hM, hN⟩)) hs
      exact ⟨by simp [x1, y1], by simp [x2, y2]⟩
    · rw [sgnI_add, bf_add, sg_add, mul_assoc, ← h6 a a' s, mul_sum]
      have h7 : ∀ r₁ : (T.tower k).C.L → Bool,
          (sg (bf (sgnI e₁ a a')) : ℂ) * ((if T.recT k r₁ = s then
            sg (bf (sgnI (T.corT k r₁) a a')) else 0) *
              (T.tower k).C.outVal G₁ (opI (T.tower k).o a a') r₁) =
          ∑ r : (T.tower k).next.C.L → Bool, if (T.tower k).decN r = r₁ then
            (if T.recT k r₁ = s then sg (bf (sgnI (T.corT k r₁) a a')) else 0) *
              (sg (bf (sgnI ((T.tower k).corN r) a a')) *
                (T.tower k).next.C.outVal F (opI (T.tower k).next.o a a') r) else 0 := fun r₁ => by
        rw [mul_left_comm, ← h3 a a' r₁, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        by_cases hr : (T.tower k).decN r = r₁
        · rw [ite_eq_left hr, ite_eq_left hr]
        · rw [ite_eq_right hr, ite_eq_right hr, zero_mul, mul_zero]
      rw [sum_congr rfl fun r₁ _ => h7 r₁, sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_ite_eq]
      simp only [mem_univ, ite_true]
      change (if T.recT k ((T.tower k).decN r) = s then
        sg (bf (sgnI ((T.tower k).corN r + T.corT k ((T.tower k).decN r)) a a')) else 0) * _ = _
      split_ifs
      · rw [← mul_assoc, ← sg_add, ← bf_add, ← sgnI_add, add_comm (T.corT k _)]
        rfl
      · rw [zero_mul, zero_mul]

/-! ### The laws of the failures -/

theorem mass_mal_le (p : ℝ) (l : T.C.L) :
    mass (fun _ => p) (T.mal l) ≤ 327645 * p ^ 2 := by
  refine (sum_le_card_nsmul _ _ (p ^ 2) fun M hM => ?_).trans ?_
  · rw [prod_const, (mem_powersetCard.1 hM).2]
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_mal_le l) (sq_nonneg p)

/-- **The mass of the common failures** is doubly exponentially small in the number of levels. -/
theorem mass_common_le (k : ℕ) : ∀ {p : ℝ}, 0 ≤ p → mass (fun _ => p) (T.common k) ≤
    Fintype.card T.C.L * ((327645 * p) ^ 2 ^ k / 327645) := by
  induction k with
  | zero =>
    intro p hp
    refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp).trans (le_of_eq ?_)
    change ∑ l : T.C.L, ∏ _x ∈ ({l} : Finset T.C.L), p = _
    simp [mul_div_cancel_left₀]
  | succ k ih =>
    intro p hp
    refine (mass_graft_const hp ((T.tower k).mass_mal_le p) _).trans ((ih (by positivity)).trans
      (le_of_eq ?_))
    rw [pow_succ 2 k, mul_comm (2 ^ k) 2, pow_mul]
    congr 3
    ring

/-- **The mass of the failures at an output** is linear in `p`, for any number of levels. -/
theorem mass_wit_le (i : I) (k : ℕ) : ∀ {p : ℝ}, 0 ≤ p → 2 * (327645 * p) ≤ 1 →
    mass (fun _ => p) (T.wit i k) ≤ 1644 * p := by
  induction k with
  | zero => intro p hp _; simpa [wit, mass] using hp
  | succ k ih =>
    intro p hp h1
    have h2 : 327645 * p ^ 2 ≤ p / 2 := by nlinarith
    have h3 := (mass_graft_const hp ((T.tower k).mass_mal_le p) (T.wit i k)).trans
      (ih (by positivity) (by nlinarith))
    have h4 : mass (fun _ => p) (((T.tower k).near i).image fun l => {l}) ≤ 822 * p := by
      refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp).trans ?_
      simp only [prod_singleton, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (T.tower k).card_near_le i) hp
    exact (mass_union_le hp _ _).trans ((add_le_add h4 h3).trans (by linarith))

/-- A location of the extended rectangle of a location of the region of an output is in its region
at the next level. -/
theorem rect_subset {i : I} {l : T.C.L} (hl : l ∈ T.regs.reg i) :
    ∀ s ∈ T.rect l, s ∈ T.next.regs.reg i := fun s hs => by
  obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
  exact (T.regs.fixC.closed i).exRec_subset T.C.fixC.nodup hl (T.C.fixC.complete l) _ s' hs'

/-- **The faults that can make an error on an output are in its region.** -/
theorem wit_subset (i : I) (k : ℕ) : ∀ M ∈ T.wit i k, ∀ s ∈ M, s ∈ (T.tower k).regs.reg i := by
  induction k with
  | zero => intro M hM; exact absurd hM (notMem_empty M)
  | succ k ih =>
    intro M hM s hs
    rcases mem_union.1 hM with hM | hM
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hM
      rw [mem_singleton.1 hs]
      rcases mem_union.1 hl with hl | hl
      · exact (T.tower k).rect_subset ((T.tower k).regs.last_mem i) l hl
      · obtain ⟨n, -, rfl⟩ := mem_image.1 hl
        exact (rfl : i = i)
    · obtain ⟨N, hN, hM⟩ := mem_biUnion.1 hM
      obtain ⟨l, hl, N', hN', hs⟩ := exists_of_mem_graft hM hs
      exact (T.tower k).rect_subset (ih N hN l hl) s ((mem_powersetCard.1 hN').1 hs)

open Classical in
/-- **The noise of the outputs of the tower** (Gottesman `1310.2984v3`, Section 5). For local
stochastic noise `w` of rate `p ≤ 1 / 655290` on the tower with `k` levels, the outputs with an
error are local stochastic of rate `1644 p` up to the total weight
`T (327645 p) ^ 2 ^ k / 327645`, `T` being the number of locations of `C`: the rate does not
depend on the number of levels. Here `out Φ` is any set of outputs that, unless `Φ` contains a set
of `common`, has only outputs `i` such that `Φ` contains a set of `wit i`; the errors of
`tower_out` are such. -/
theorem isNearLS_tower (k : ℕ) {w : Finset (T.tower k).C.L → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hp : 2 * (327645 * p) ≤ 1)
    (out : Finset (T.tower k).C.L → Finset I)
    (hout : ∀ Φ, (∀ M ∈ T.common k, ¬ M ⊆ Φ) → ∀ i ∈ out Φ, ∃ M ∈ T.wit i k, M ⊆ Φ) :
    IsNearLS (mapLaw out w) (fun _ => 1644 * p)
      (Fintype.card T.C.L * ((327645 * p) ^ 2 ^ k / 327645)) := by
  have h1 : ∑ Φ with ∃ M ∈ T.common k, M ⊆ Φ, w Φ ≤
      Fintype.card T.C.L * ((327645 * p) ^ 2 ^ k / 327645) :=
    (hw.sum_exists_le _).trans (T.mass_common_le k hp0)
  have h2 := isNearLS_of_region hw out (fun i => T.wit i k)
    (fun i => univ.filter fun s => s ∈ (T.tower k).regs.reg i)
    (fun i j hij => disjoint_left.2 fun s hs hs' =>
      Set.disjoint_left.1 ((T.tower k).regs.disjoint i j hij) (mem_filter.1 hs).2
        (mem_filter.1 hs').2)
    (fun i M hM s hs => mem_filter.2 ⟨mem_univ _, T.wit_subset i k M hM s hs⟩)
    (fun Φ => ∃ M ∈ T.common k, M ⊆ Φ) h1
    (fun Φ hΦ => hout Φ fun M hM hs => hΦ ⟨M, hM, hs⟩)
  exact h2.mono (fun i => T.mass_wit_le i k hp0 hp) le_rfl

end OutCircuit
end STower
