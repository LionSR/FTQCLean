/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LocalCausalConv
import FTQCLean.FT.Tower.CompiledDistilled

/-!
# A two-line local threshold with magic states distilled inside the tower

Gottesman, Sections 15.2.2–15.2.3 (Figure 15.3) for the universal tower of
`FTQCLean.FT.Tower.CausalTower`: a Clifford circuit `A` with causal feed-forward consuming magic
states, each fed by a factory of 15-to-1 distillation (`DistillTower.comp`), the raw magic states
injected by noisy encoders at every level (`MInj.jlevel (compMagic A M F) n`), now with **every
level on two lines of qubits with nearest-neighbour `CNOT`s**, the injection encoders and the
factories included. No noiseless magic state and no hypothesis on the levels.
`MLocal.localize_magic_toleratesRate` was the analogue over `MTower`, with noiseless encoded
magic states and record-dependent (non-causal) faults.

## The levels

* Level `0` (`jlocalized`, `dX`): the composite (consumer and factories, with an input wait on
  every raw magic state) laid out on two lines by `DLocal.convJ` (`QLocal.conv` on a line,
  `stripσ`, `stripW`).
* Level `k + 1` (`JPlaced.step`): the next level of the tower with injection — the injection
  encoders `MInj.epre` of the register followed by `FT` of the level — with its idle ancilla
  waits prepared (`nextF`), placed on reused sites of a line (`MLocal.slotM`: 70 sites per
  qubit, the encoder of a register qubit on the 7 data sites of its block) and converted to two
  lines (`convJ`). Its register is the sites of the encoder inputs.

## The reductions

* `stepRef`: the causal conversion `DLocal.convRefJ` (explicit, causal block faults) composed
  with `bornLawI_nextF` (preparing the idle ancillas changes no probability on the register
  input); its blocks have at most `blockA 2 = 1471` locations (`card_fiber_stepRef`).
* `lred`: the causal level reduction `CTower.causalSim` refined by `stepRef`. Its rates
  (`rate_lred_le`, from `rate_refine_le`, the lifts of malignant sets through the fibers with
  non-uniform rates): `C(810, 2) (1471 c)²` at an ordinary location; at the first location on a
  register qubit `+ 17 · 1471 c + ω` (its encoder, whose `CNOT`s are blocks; its input wait is a
  block of one location, `fiber_wl_subset`).
* `lredTo`, `rate_lredTo`: from the level `n` to the level `0`, the ordinary rates
  `lc n p = p_loc (p / p_loc) ^ (2 ^ n)` (`lc_eq_ploc`, `p_loc = 1 / 708971684445`), the raw
  magic states `lω n p p ≤ 50017 p` (`lω_le`).
* At the level `0`, `ref0` refines the logical composite, and `DistillTower.level0_good` and the
  union bound over `DistillTower.malSet` are carried through its fibers: every converted
  location of a non-wait block at rate `lc n p` (the fibers partition the locations), every raw
  magic state at `50017 p`.

## Main statements

* `local_distill_statDist_le_adv`, `local_distill_statDist_le` (**the two-line threshold
  theorem with magic states distilled inside the tower**): for `708971684445 p ≤ 1 / 2`, under
  causal adversarial (resp. physical, fixed in advance) local stochastic Pauli noise of rate `p`
  on the level `n`, the outcome distribution is within
  `T p_loc (p / p_loc) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (50017 p) ^ (2 ^ r)` of that of `A` on
  perfect magic states `|T⟩` (`T`: the number of locations of the level `0` on two lines,
  `r = F.dep`).
* `isNN_jlocalized`, `isNN_ltower`: every `CNOT` of every level acts on nearest neighbours of two
  lines.
* `local_distill_lt` (**any accuracy**): for `708971684445 p < 1 / 2` and `ε > 0` there are `r`
  rounds and a level `n` (qubits on the line in a canonical order, `canonPos`) with error `< ε`.
* `compiled_local_distilled_of_compiler`, `compiled_local_distilled_level` (**end to end on two
  lines**, unconditionally with Solovay–Kitaev): every target circuit of `κ`-qubit unitaries `V`,
  compiled into a Clifford + `T` word (`CDist.ccirc`, `|gl| ≤ T K log^κ (2T/ε)`), with its magic
  states distilled inside the local tower, reproduces `born (V |0…0⟩)` within `ε` for every
  `p` with `708971684445 p < 1 / 2`, for some `r` and `n`.
* `tInj_local_distilled_lt` (non-vacuity): the `T` injection with its magic state distilled
  inside the local tower reproduces `((2 + √2) / 4, (2 - √2) / 4)` to any accuracy at the rate
  `10⁻¹³`.

## Restrictions

* Pauli faults (local stochastic; causal in the logical record in the adversarial form); CP
  faults are not covered. Sequential circuits: only space locality is enforced (no parallelism,
  no time locality). Two lines of qubits (the walks run on the second line, Figure 15.3).
* The threshold is `p_loc / 2 = 1 / 1417943368890` (`C(810, 2) · 1471²`, the walks of `FT` on
  reused sites, the factor `1 / 2` for the accumulation at the encoders); the raw magic states
  carry `50017 p` instead of `37 p` because the encoder `CNOT`s are blocks of up to 1471
  locations.
* As in `CTower`, the Clifford faults inside the factories are union-bounded at the level `0`
  (with the locations of their walks on two lines); the factories tolerate faults at their
  leaves only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4, 14.4, 14.7 (Theorem 14.7), 15.2.1–15.2.3 and Theorem 10.4.
-/

open Finset Matrix STower CSSTower HTower ATower QLocal MTower MInj DistillTower LocalBitTower

namespace DLocal

/-! ### Preparations, occupancy and relabelling -/

section Lists

variable {Q L : Type}

theorem prepFirstH_fixP [DecidableEq Q] {had : L → Bool} :
    ∀ {P : List (L × Op Q)} {S : Set Q} (T : Finset Q), PrepFirstH had S P →
      PrepFirstH had S (fixP T P)
  | [], _, _, _ => trivial
  | ⟨l, op⟩ :: P, S, T, h => by
    cases op with
    | prep q => exact prepFirstH_fixP (P := P) (S := insert q S) _ h
    | cnot a b _ => exact ⟨h.1, h.2.1, prepFirstH_fixP _ h.2.2⟩
    | meas q => exact ⟨h.1, prepFirstH_fixP _ h.2⟩
    | wait q =>
      simp only [fixP]
      split_ifs
      · exact ⟨h.1, prepFirstH_fixP _ h.2⟩
      · exact prepFirstH_fixP (P := P) (S := insert q S) _ (h.2.mono (Set.subset_insert _ _))

/-- **Turning waits into preparations commutes with relabelling.** -/
theorem fixP_map [DecidableEq Q] {L' : Type} (f : L → L') :
    ∀ (T : Finset Q) (P : List (L × Op Q)),
      fixP T (P.map fun x => (f x.1, x.2)) = (fixP T P).map fun x => (f x.1, x.2)
  | _, [] => rfl
  | T, ⟨l, op⟩ :: P => by
    cases op with
    | prep q => simp only [List.map_cons, fixP, fixP_map f _ P]
    | cnot a b h => simp only [List.map_cons, fixP, fixP_map f _ P]
    | meas q => simp only [List.map_cons, fixP, fixP_map f _ P]
    | wait q =>
      simp only [List.map_cons, fixP]
      split_ifs <;> simp only [List.map_cons, fixP_map f _ P]

/-- **A program acting on qubits already counted as prepared is kept** by `fixP`. -/
theorem fixP_append_of_mem [DecidableEq Q] (T : Finset Q) :
    ∀ (A B : List (L × Op Q)), (∀ x ∈ A, ∀ q ∈ x.2.supp, q ∈ T) →
      fixP T (A ++ B) = A ++ fixP T B
  | [], _, _ => rfl
  | ⟨l, op⟩ :: A, B, h => by
    have hA : ∀ x ∈ A, ∀ q ∈ x.2.supp, q ∈ T := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h0 := h _ List.mem_cons_self
    cases op with
    | prep q =>
      have hq : q ∈ T := h0 q (by simp [Op.supp])
      simp only [List.cons_append, fixP, Finset.insert_eq_of_mem hq, fixP_append_of_mem T A B hA]
    | cnot a b hab => simp only [List.cons_append, fixP, fixP_append_of_mem T A B hA]
    | meas q => simp only [List.cons_append, fixP, fixP_append_of_mem T A B hA]
    | wait q =>
      have hq : q ∈ T := h0 q (by simp [Op.supp])
      simp only [List.cons_append, fixP, hq, ↓reduceIte, fixP_append_of_mem T A B hA]

theorem fixP_append_map [DecidableEq Q] {L₁ L₂ : Type} (T : Finset Q) (E : List (L₁ × Op Q))
    (S : List (L₂ × Op Q)) (hE : ∀ x ∈ E, ∀ q ∈ x.2.supp, q ∈ T) :
    fixP T (List.map (β := (L₁ ⊕ L₂) × Op Q) (fun x => (Sum.inl x.1, x.2)) E ++
        List.map (β := (L₁ ⊕ L₂) × Op Q) (fun x => (Sum.inr x.1, x.2)) S) =
      List.map (β := (L₁ ⊕ L₂) × Op Q) (fun x => (Sum.inl x.1, x.2)) E ++
        List.map (β := (L₁ ⊕ L₂) × Op Q) (fun x => (Sum.inr x.1, x.2)) (fixP T S) := by
  rw [fixP_append_of_mem, fixP_map]
  intro x hx q hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hE y hy q hq

variable {P : Type} [DecidableEq P] {σ : Q → P}

theorem occOK_append :
    ∀ {o : P → Option Q} {A B : List (L × Op Q)}, OccOK σ o A → OccOK σ (finalOcc σ o A) B →
      OccOK σ o (A ++ B)
  | _, [], _, _, h => h
  | _, _ :: _, _, h, h' => ⟨h.1, occOK_append h.2 h'⟩

theorem occOK_append' {o o' : P → Option Q} {A B : List (L × Op Q)} (hA : OccOK σ o A)
    (he : finalOcc σ o A = o') (hB : OccOK σ o' B) : OccOK σ o (A ++ B) := by
  subst he
  exact occOK_append hA hB

/-- **A program acting on occupants only** acts on occupants and leaves the occupancy. -/
theorem occOK_occupied :
    ∀ {o : P → Option Q} {A : List (L × Op Q)}, (∀ x ∈ A, ∀ q ∈ x.2.supp, o (σ q) = some q) →
      OccOK σ o A ∧ finalOcc σ o A = o
  | _, [], _ => ⟨trivial, rfl⟩
  | o, ⟨l, op⟩ :: A, h => by
    have hA := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h0 := h _ List.mem_cons_self
    have hn : nextOcc σ o op = o := by
      cases op with
      | prep q => exact Function.update_eq_self_iff.mpr (h0 q (by simp [Op.supp])).symm
      | _ => rfl
    have ih := occOK_occupied (o := o) hA
    refine ⟨⟨?_, by change OccOK σ (nextOcc σ o op) A; rw [hn]; exact ih.1⟩, ?_⟩
    · cases op with
      | prep q => trivial
      | cnot a b _ => exact ⟨h0 a (by simp [Op.supp]), h0 b (by simp [Op.supp])⟩
      | meas q => exact h0 q (by simp [Op.supp])
      | wait q => exact h0 q (by simp [Op.supp])
    · change finalOcc σ (nextOcc σ o op) A = o
      rw [hn]
      exact ih.2

theorem occOK_map {L' : Type} (f : L → L') :
    ∀ {o : P → Option Q} {A : List (L × Op Q)}, OccOK σ o A →
      OccOK σ o (A.map fun x => (f x.1, x.2))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h.1, occOK_map f h.2⟩

end Lists

/-! ### The next level with its idle ancillas prepared -/

section NextF

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- The circuit whose `FT` is the next level: the level with its waits outside the register
turned into preparations. -/
abbrev baseC (lv : JLevel A R) : STower.Circuit (A.C.L → Bool) := MInj.fixT lv.B lv.regT

/-- **The next level with its idle ancillas prepared**: the injection encoders followed by
`FT` of the level, the waits on qubits outside the data blocks turned into preparations (on
reused sites such a wait would act on another qubit). -/
noncomputable def nextF (lv : JLevel A R) : JLevel A R where
  B := MLocal.fixT lv.next.B (MLocal.dataF (baseC lv))
  hadK := lv.next.hadK
  phK := lv.next.phK
  roK := lv.next.roK
  own := lv.next.own
  ι := lv.next.ι
  wl := lv.next.wl

variable {lv : JLevel A R}

theorem mem_dataF_injQ (r : R) : lv.next.ι r ∈ MLocal.dataF (baseC lv) := by
  unfold MLocal.dataF
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem jgood_nextF (hg : JGood A lv) : JGood A (nextF lv) where
  flags := hg.next.flags
  sorted := pairwise_fixP (fun l => A.rk (lv.next.own l)) _ hg.next.sorted
  ro := hg.next.ro
  inj := hg.next.inj
  pf κ := prepFirstH_fixP _ (hg.next.pf κ)
  first r := firstOn_fixP (mem_dataF_injQ r) (hg.next.first r)
  wlf := hg.next.wlf
  wlinj := hg.next.wlinj
  minr := hg.next.minr

/-- **Preparing the idle ancillas changes no probability** on the register input. -/
theorem bornLawI_nextF (hg : JGood A lv) (σ : Matrix (R → F2) (R → F2) ℂ) (κ : A.C.L → Bool)
    (F : (nextF lv).B.L → Fault) :
    bornLawI (((nextF lv).toI σ).slice κ) ((nextF lv).toI σ).inp F =
      bornLawI ((lv.next.toI σ).slice κ) (lv.next.toI σ).inp F := by
  have h := MLocal.recDistI_fixT ((lv.next.toI σ).slice κ) (MLocal.dataF (baseC lv))
    (S := Set.range lv.next.ι) (fun _ ⟨r, hr⟩ => hr ▸ mem_dataF_injQ r) (hg.next.pf κ)
    (lv.next.toI σ).inp F
  change bornLawI (MLocal.fixT ((lv.next.toI σ).slice κ) (MLocal.dataF (baseC lv)))
    (lv.next.toI σ).inp F = _
  funext x
  unfold bornLawI
  simp only [h]
  rfl

variable {N : ℕ}

/-- The sites of the next level on reused sites of a line, converted to two lines. -/
noncomputable abbrev stN (lv : JLevel A R) (pos : lv.B.Q → Fin N) :
    (nextF lv).B.Q → Fin (70 * N) × Bool :=
  stripσ (MLocal.slotM (baseC lv) pos)

/-- The walks of the next level on two lines. -/
noncomputable abbrev pathN (lv : JLevel A R) (pos : lv.B.Q → Fin N) :
    (nextF lv).B.Q → (nextF lv).B.Q → List (Fin (70 * N) × Bool) :=
  stripW (MLocal.slotM (baseC lv) pos)

/-- The occupancy by the data qubits of `FT`. -/
noncomputable abbrev oN (lv : JLevel A R) (pos : lv.B.Q → Fin N) :
    Fin (70 * N) × Bool → Option (nextF lv).B.Q :=
  MLocal.dataOcc (baseC lv) pos

theorem supp_injPre_data {x : (R × Fin 18) × Op (sft (baseC lv)).Q}
    (hx : x ∈ (injPre (baseC lv) lv.ι).prog) {q : (sft (baseC lv)).Q} (hq : q ∈ x.2.supp) :
    q ∈ MLocal.dataF (baseC lv) := by
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, -, rfl⟩ := mem_eblock hr
  have := supp_mapOp7 _ _ hq
  obtain ⟨b, i⟩ := q
  simp only at this
  subst this
  unfold MLocal.dataF
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

/-- The encoders of the next level. -/
noncomputable abbrev encN (lv : JLevel A R) : List (lv.next.B.L × Op lv.next.B.Q) :=
  List.map (β := lv.next.B.L × Op lv.next.B.Q) (fun x => (Sum.inl x.1, x.2))
    (injPre (baseC lv) lv.ι).prog

theorem prog_nextF (lv : JLevel A R) :
    (nextF lv).B.prog = encN lv ++
      List.map (β := lv.next.B.L × Op lv.next.B.Q) (fun x => (Sum.inr x.1, x.2))
        (MLocal.ftZ (baseC lv)).prog :=
  fixP_append_map (MLocal.dataF (baseC lv)) (injPre (baseC lv) lv.ι).prog (sft (baseC lv)).prog
    fun _ hx _ hq => supp_injPre_data hx hq

/-- **The next level acts on the occupants of its reused sites**, from the occupancy by the
data qubits: the encoders act on data qubits, then `FT` with its idle ancillas prepared
(`MLocal.occOK_ftZ`). -/
theorem occOK_nextF {pos : lv.B.Q → Fin N} (hpos : Function.Injective pos) :
    OccOK (stN lv pos) (oN lv pos) (nextF lv).B.prog := by
  rw [prog_nextF]
  have hocc : ∀ x ∈ encN lv, ∀ q ∈ x.2.supp, oN lv pos (stN lv pos q) = some q := by
    intro x hx q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact MLocal.occOn_apply (σ := stripσ (MLocal.slotM (baseC lv) pos))
      (MLocal.injOn_slotM (baseC lv) pos hpos) (supp_injPre_data hy hq)
  obtain ⟨h1, h2⟩ := occOK_occupied hocc
  exact occOK_append' h1 h2 (occOK_map _ (MLocal.occOK_ftZ (baseC lv) pos hpos))

/-- **The register qubits of the next level have sites of their own.** -/
theorem reg_nextF {pos : lv.B.Q → Fin N} (hpos : Function.Injective pos) (r : R)
    (q : (nextF lv).B.Q) (h : stN lv pos q = stN lv pos ((nextF lv).ι r)) : q = (nextF lv).ι r := by
  by_contra hne
  obtain ⟨ω, ω', -, hω', -⟩ := MLocal.slotOK_slotM (baseC lv) pos hpos q _ hne h
  have h0 := MLocal.ownF_data (baseC lv) (mem_dataF_injQ (lv := lv) r)
  cases h0.symm.trans hω'

theorem occR_nextF {pos : lv.B.Q → Fin N} (hpos : Function.Injective pos) (r : R) :
    oN lv pos (stN lv pos (lv.next.ι r)) = some (lv.next.ι r) :=
  MLocal.occOn_apply (σ := stripσ (MLocal.slotM (baseC lv) pos))
    (MLocal.injOn_slotM (baseC lv) pos hpos) (mem_dataF_injQ r)

/-- **The range of the next level on reused sites**: at most `70 r + 69`. -/
theorem rangeOK_nextF {pos : lv.B.Q → Fin N} {r : ℕ} (hr : RangeOK pos lv.B.prog r) :
    RangeOK (MLocal.slotM (baseC lv) pos) (nextF lv).B.prog (70 * r + 69) := by
  have hrC : RangeOK pos (baseC lv).prog r := by
    intro x hx u hu v hv
    obtain ⟨x', hx', hs⟩ := mem_fixP_supp hx
    exact hr x' hx' u (hs ▸ hu) v (hs ▸ hv)
  rw [prog_nextF]
  intro x hx u hu v hv
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r', -, hr'⟩ := List.mem_flatMap.mp hy
    obtain ⟨z, -, rfl⟩ := mem_eblock hr'
    have e1 := supp_mapOp7 _ _ hu
    have e2 := supp_mapOp7 _ _ hv
    obtain ⟨bu, iu⟩ := u
    obtain ⟨bv, iv⟩ := v
    simp only at e1 e2
    subst e1 e2
    have h1 := iu.isLt
    have h2 := iv.isLt
    simp only [MLocal.slotM, regionF, offF]
    omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact MLocal.rangeOK_ftZ (baseC lv) pos hrC y hy u hu v hv

theorem length_blockOps_nextF {pos : lv.B.Q → Fin N} {r : ℕ} (hr : RangeOK pos lv.B.prog r) :
    ∀ x ∈ (nextF lv).B.prog, (blockOps (stN lv pos) (pathN lv pos) x.2).length ≤ blockA r := by
  intro x hx
  refine length_blockOps_le _ _ _ fun a b hab hxe => ?_
  change (stripW (MLocal.slotM (baseC lv) pos) a b).length ≤ _
  have h1 := length_stripW (MLocal.slotM (baseC lv) pos) a b
  have := rangeOK_nextF hr x hx a (by rw [hxe]; exact List.mem_cons_self) b
    (by rw [hxe]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  omega

end NextF

/-! ### Rates through a refinement -/

section RefineRate

theorem sum_image_le_nonneg {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) : ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx)]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.single_le_sum (f := fun x' => f (g x')) (fun _ _ => hf _)
    (Finset.mem_filter.mpr ⟨hx, rfl⟩)

variable {LocM LocN Loc₀ Out : Type} [Fintype Out] [DecidableEq LocN] [Fintype LocM]
  [DecidableEq LocM] {M : NoisyCircuit LocM Out} {N : NoisyCircuit LocN Out}

/-- **The lifts of a set of locations**: their weight is at most the product over the set of the
total rates of the fibers. -/
theorem sum_lifts_le (F : LocationRefinement M N) {p : LocM → ℝ} (hp : ∀ x, 0 ≤ p x)
    (S : Finset LocN) :
    ∑ T ∈ F.lifts S, ∏ x ∈ T, p x ≤ ∏ l ∈ S, ∑ x ∈ F.fiber l, p x := by
  rw [Finset.prod_sum]
  unfold LocationRefinement.lifts
  refine (sum_image_le_nonneg _ _ _ fun T => Finset.prod_nonneg fun x _ => hp x).trans
    (le_of_eq (Finset.sum_congr rfl fun f hf => ?_))
  refine Finset.prod_image fun l _ l' _ he => Subtype.ext ?_
  have h1 := LocationRefinement.mem_fiber.mp (Finset.mem_pi.mp hf l.val l.property)
  have h2 := LocationRefinement.mem_fiber.mp (Finset.mem_pi.mp hf l'.val l'.property)
  rw [← h1, ← h2]
  exact congrArg F.parent he

/-- **The rate of a refined level reduction**, for non-uniform rates: at most the rate of the
level reduction with the total rates of the fibers. -/
theorem rate_refine_le {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N N₀)
    (F : LocationRefinement M N) {p : LocM → ℝ} (hp : ∀ x, 0 ≤ p x) (L : Loc₀) :
    (R.refine F).rate p L ≤ ∑ S ∈ R.malignant L, ∏ l ∈ S, ∑ x ∈ F.fiber l, p x := by
  unfold LevelReduction.rate
  change ∑ T ∈ (R.malignant L).biUnion F.lifts, ∏ x ∈ T, p x ≤ _
  exact (sum_biUnion_le_of_nonneg (fun T => Finset.prod_nonneg fun x _ => hp x) _ _).trans
    (Finset.sum_le_sum fun S _ => sum_lifts_le F hp S)

end RefineRate

/-! ### Labels of single locations -/

section Single

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- **A location other than a `CNOT` is its own block**: the only converted location with
parent `l` is its flagged location. -/
theorem eq_mainLab {l : D.L} (hl : ∀ a b hab, (entry D l).2 ≠ .cnot a b hab)
    (y : (conv D σ path).L) (hy : y.val.1 = l) : y = mainLab D σ path l := by
  obtain ⟨z, hz, hze⟩ := List.mem_map.mp (List.mem_toFinset.mp y.property)
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hzx
  have hxl : x.1 = l := by rw [← hy, ← hze, ← hwz]
  have hxe : x = entry D l := by rw [← hxl]; exact (entry_eq D hx).symm
  subst hxe
  rw [blockOps_of_not_cnot σ path hl] at hw
  simp only [labB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  refine (flag_lab D σ path y ?_).trans (by rw [hy])
  rw [← hze, ← hwz]

end Single

/-! ### The local tower with injection -/

section Tower

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A R) in
/-- **A level of the tower with injection on two lines**: a good level, its qubits on distinct
sites of a line, with range at most `2`. -/
structure JPlaced where
  /-- The level. -/
  lv : JLevel A R
  /-- The level is good. -/
  good : JGood A lv
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a qubit. -/
  pos : lv.B.Q → Fin N
  /-- Distinct qubits have distinct sites. -/
  inj : Function.Injective pos
  /-- Every location has range at most `2`. -/
  range2 : RangeOK pos lv.B.prog 2

/-- **One level of the local tower with injection**: the injection encoders and `FT` of the level
(idle ancillas prepared, `nextF`), on reused sites of a line (`MLocal.slotM`), converted to two
lines (`convJ`); its sites are numbered by `stripPos`. -/
noncomputable def JPlaced.step (X : JPlaced A R) : JPlaced A R where
  lv := convJ (nextF X.lv) (stN X.lv X.pos) (pathN X.lv X.pos)
  good := jgood_convJ (jgood_nextF X.good) (safeWalks_strip _) (occOK_nextF X.inj)
    (reg_nextF X.inj)
  N := 2 * (70 * X.N)
  pos := stripPos (70 * X.N)
  inj := (stripPos (70 * X.N)).injective
  range2 := rangeOK_conv_strip (nextF X.lv).B (MLocal.slotM (baseC X.lv) X.pos)

/-- **The local tower with injected magic states** (Gottesman, Sections 13.2, 15.2.2–15.2.3). -/
noncomputable def ltower (X : JPlaced A R) : ℕ → JPlaced A R
  | 0 => X
  | k + 1 => (ltower X k).step

/-- **Every two-qubit location of every level `k ≥ 1` acts on nearest neighbours of two lines**,
the injection encoders included. -/
theorem isNN_ltower (X : JPlaced A R) (k : ℕ) :
    ∀ x ∈ (ltower X (k + 1)).lv.B.prog, ∀ u v h, x.2 = .cnot u v h →
      StripNN (N := 70 * (ltower X k).N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out] {σ : Matrix (R → F2) (R → F2) ℂ}

/-- The conversion of a local step, as a causal refinement. -/
noncomputable def convStep (X : JPlaced A R) (hσ : IsDensity σ) :
    LocationRefinement (cnoisy X.step.lv X.step.good hσ)
      (cnoisy (nextF X.lv) (jgood_nextF X.good) hσ) :=
  convRefJ (lv := nextF X.lv) (st := stN X.lv X.pos) (path := pathN X.lv X.pos)
    (jgood_nextF X.good) (safeWalks_strip (MLocal.slotM (baseC X.lv) X.pos))
    (MLocal.wf_occOn (stN X.lv X.pos) _) (occOK_nextF X.inj) (reg_nextF X.inj)
    (occR_nextF X.inj) hσ

/-- **The causal location refinement of a local step**: the next local level refines the next
level of the tower with injection; faults in a block act as explicit, causal faults of its
location. -/
noncomputable def stepRef (X : JPlaced A R) (hσ : IsDensity σ) :
    LocationRefinement (cnoisy X.step.lv X.step.good hσ) (cnoisy X.lv.next X.good.next hσ) where
  parent y := y.val.1
  sim {Φ} G := by
    obtain ⟨G1, hG1⟩ := (convStep X hσ).sim G
    have hlaw : (X.lv.next.toI σ).lawG G1.val = ((nextF X.lv).toI σ).lawG G1.val := by
      funext x
      unfold ILevel.lawG
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [bornLawI_nextF X.good σ κ (G1.val κ)]
    have hc : ∀ κ l, l ∉ Φ.image (fun y : X.step.lv.B.L => y.val.1) → G1.val κ l = 0 :=
      fun κ l hl => G1.property.1 κ l fun h => hl (by
        obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨y, hy, e⟩)
    have hca : CausalG X.lv.next G1.val := G1.property.2.1
    have hp : IsProbDist ((X.lv.next.toI σ).lawG G1.val) := by
      rw [hlaw]
      exact G1.property.2.2
    refine ⟨⟨G1.val, hc, hca, hp⟩, ?_⟩
    change (X.lv.next.toI σ).lawG G1.val = _
    rw [hlaw]
    exact hG1

/-- The blocks of a local step have at most `blockA 2 = 1471` locations. -/
theorem card_fiber_stepRef (X : JPlaced A R) (hσ : IsDensity σ) (l : X.lv.next.B.L) :
    #((stepRef X hσ).fiber l) ≤ blockA 2 :=
  card_fiber_refinement_le (nextF X.lv).B (stN X.lv X.pos) (pathN X.lv X.pos)
    (safeWalks_strip _) _ (MLocal.wf_occOn _ _) (occOK_nextF X.inj)
    (length_blockOps_nextF X.range2) l

/-- **The causal level reduction of the local tower**: the causal level reduction of the tower
with injection (`CTower.causalSim`), refined by the local step. -/
noncomputable def lred (X : JPlaced A R) (hσ : IsDensity σ) :
    LevelReduction (cnoisy X.step.lv X.step.good hσ) (cnoisy X.lv X.good hσ) :=
  (cReduction X.lv X.good hσ (CTower.causalSim X.lv X.good hσ)).refine (stepRef X hσ)

/-- The first location on a register qubit of the next level is a wait, hence its own block. -/
theorem fiber_wl_subset (X : JPlaced A R) (hσ : IsDensity σ) (r : R) :
    (stepRef X hσ).fiber (X.lv.next.wl r) ⊆ {X.step.lv.wl r} := by
  intro x hx
  have hpar : x.val.1 = (nextF X.lv).wl r := LocationRefinement.mem_fiber.mp hx
  obtain ⟨P1, P2, he, -⟩ := (jgood_nextF X.good).first r
  have hmem : ((nextF X.lv).wl r, Op.wait ((nextF X.lv).ι r)) ∈ (nextF X.lv).B.prog := by
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  have hent := entry_eq (nextF X.lv).B hmem
  refine Finset.mem_singleton.mpr (eq_mainLab (nextF X.lv).B (stN X.lv X.pos) (pathN X.lv X.pos)
    (fun a b hab h => ?_) x hpar)
  rw [hent] at h
  cases h

/-- **The rates after one causal level reduction of the local tower**: from the rate `c` of the
ordinary locations and `ω` of the first locations on the register, at most
`C(810, 2) (1471 c)²` at an ordinary location, plus `17 · 1471 c + ω` at a first location (its
encoder). -/
theorem rate_lred_le (X : JPlaced A R) (hσ : IsDensity σ) {p : X.step.lv.B.L → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) {c ω : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, (∀ r, x ≠ X.step.lv.wl r) → p x ≤ c) (hω : ∀ r, p (X.step.lv.wl r) ≤ ω)
    (L : X.lv.B.L) :
    (lred X hσ).rate p L ≤ 327645 * (1471 * c) ^ 2 +
      ∑ _r ∈ Finset.univ.filter (fun r => X.lv.wl r = L), (17 * (1471 * c) + ω) := by
  have hA : ∀ l, ∑ x ∈ (stepRef X hσ).fiber l, p x ≤ #((stepRef X hσ).fiber l) * c →
      ∑ x ∈ (stepRef X hσ).fiber l, p x ≤ 1471 * c := fun l h => h.trans (by
        have := card_fiber_stepRef X hσ l
        have h' : (#((stepRef X hσ).fiber l) : ℝ) ≤ 1471 := by exact_mod_cast this
        nlinarith)
  have hgen : ∀ l, (∀ r, l ≠ X.lv.next.wl r) → ∑ x ∈ (stepRef X hσ).fiber l, p x ≤ 1471 * c := by
    intro l hl
    refine hA l ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => hc x fun r hr => hl r ?_
    have := LocationRefinement.mem_fiber.mp hx
    rw [← this, hr]
    rfl
  refine (rate_refine_le _ _ hp0 L).trans ?_
  refine X.lv.sum_malJ_le (p := fun l => ∑ x ∈ (stepRef X hσ).fiber l, p x)
    (fun l => Finset.sum_nonneg fun x _ => hp0 x) (fun s => hgen _ fun r h => ?_)
    (fun r k hk => hgen _ fun r' h => ?_) (fun r => ?_) L
  · exact Sum.inr_ne_inl h
  · exact hk (congrArg Prod.snd (Sum.inl_injective h))
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (fiber_wl_subset X hσ r)
      fun x _ _ => hp0 x).trans ?_
    rw [Finset.sum_singleton]
    exact hω r

variable {I : Type} [Fintype I]

/-- **Causal level reduction from the level `n` of the local tower to its level `0`.** -/
noncomputable def lredTo (X : JPlaced A R) (hσ : IsDensity σ) :
    (n : ℕ) → AdvNoise (cnoisy (ltower X n).lv (ltower X n).good hσ) I →
      AdvNoise (cnoisy X.lv X.good hσ) I
  | 0, ν => ν
  | n + 1, ν => lredTo X hσ n ((lred (ltower X n) hσ).reduce ν)

theorem lredTo_out (X : JPlaced A R) (hσ : IsDensity σ) :
    ∀ (n : ℕ) (ν : AdvNoise (cnoisy (ltower X n).lv (ltower X n).good hσ) I),
      (lredTo X hσ n ν).out = ν.out
  | 0, _ => rfl
  | n + 1, ν => (lredTo_out X hσ n _).trans ((lred (ltower X n) hσ).reduce_out ν)

/-- The rate of the ordinary locations after `n` local level reductions. -/
noncomputable def lc : ℕ → ℝ → ℝ
  | 0, c => c
  | n + 1, c => lc n (327645 * (1471 * c) ^ 2)

/-- The rate of the first locations on the register after `n` local level reductions. -/
noncomputable def lω : ℕ → ℝ → ℝ → ℝ
  | 0, _, ω => ω
  | n + 1, c, ω => lω n (327645 * (1471 * c) ^ 2) (327645 * (1471 * c) ^ 2 + 17 * (1471 * c) + ω)

theorem lc_eq : ∀ (n : ℕ) (c : ℝ), lc n c = (708971684445 * c) ^ (2 ^ n) / 708971684445
  | 0, c => by simp [lc]
  | n + 1, c => by
    rw [lc, lc_eq n, pow_succ' 2 n, pow_mul]
    congr 2
    ring

/-- **The register locations accumulate the encoder rates**: if `708971684445 c ≤ 1 / 2` the
rate of the first locations grows by at most `50016 c`. -/
theorem lω_le : ∀ (n : ℕ) {c : ℝ} (ω : ℝ), 0 ≤ c → 708971684445 * c ≤ 1 / 2 →
    lω n c ω ≤ ω + 50016 * c
  | 0, c, ω, hc, _ => by simp [lω]; linarith
  | n + 1, c, ω, hc, hK => by
    have e : 327645 * (1471 * c) ^ 2 = 708971684445 * c ^ 2 := by ring
    have h1 : 708971684445 * c ^ 2 ≤ c / 2 := by nlinarith
    have h2 : 0 ≤ 708971684445 * c ^ 2 := by positivity
    have h3 : 708971684445 * (708971684445 * c ^ 2) ≤ 1 / 2 := by nlinarith
    have := lω_le n (708971684445 * c ^ 2 + 17 * (1471 * c) + ω) h2 h3
    rw [lω, e]
    linarith

theorem lc_nonneg : ∀ (n : ℕ) {c : ℝ}, 0 ≤ c → 0 ≤ lc n c
  | 0, _, hc => hc
  | n + 1, _, _ => lc_nonneg n (by positivity)

/-- **The rates after causal level reduction to the level `0` of the local tower.** -/
theorem rate_lredTo (X : JPlaced A R) (hσ : IsDensity σ) :
    ∀ (n : ℕ) (ν : AdvNoise (cnoisy (ltower X n).lv (ltower X n).good hσ) I) {c ω : ℝ},
      0 ≤ c → (∀ l, (∀ r, l ≠ (ltower X n).lv.wl r) → ν.rate l ≤ c) →
      (∀ r, ν.rate ((ltower X n).lv.wl r) ≤ ω) →
      (∀ l, (∀ r, l ≠ X.lv.wl r) → (lredTo X hσ n ν).rate l ≤ lc n c) ∧
        ∀ r, (lredTo X hσ n ν).rate (X.lv.wl r) ≤ lω n c ω
  | 0, _, _, _, _, hc, hω => ⟨hc, hω⟩
  | n + 1, ν, c, ω, hc0, hc, hω => by
    have hg := (ltower X n).good
    have hle := rate_lred_le (ltower X n) hσ ν.rate_nonneg hc0 hc hω
    refine rate_lredTo X hσ n _ (by positivity) (fun l hl => ?_) fun r => ?_
    · refine (hle l).trans ?_
      have : Finset.univ.filter (fun r => (ltower X n).lv.wl r = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r _ h => hl r h.symm
      rw [this, Finset.sum_empty, add_zero]
    · refine (hle _).trans ?_
      have : Finset.univ.filter (fun r' => (ltower X n).lv.wl r' =
          (ltower X n).lv.wl r) = {r} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hg.wlinj h, fun h => h ▸ rfl⟩
      rw [this, Finset.sum_singleton]
      linarith

end Tower

/-! ### The logical level on two lines -/

section Localize

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {N : ℕ}

/-- **A circuit with feed-forward and a magic register laid out on two lines**, as the level `0`
of the local tower with injection: the qubit `q` on the site `pos q` of the bottom line, the
walks of its `CNOT`s on the top line. -/
noncomputable def jlocalized (M : MagicIn A R) (pos : A.C.Q → Fin N)
    (hpos : Function.Injective pos) : JPlaced A R where
  lv := convJ (jlevel0 M) (stripσ pos) (stripW pos)
  good := jgood_convJ (jgood_level0 M) (safeWalks_strip pos)
    (occOK_inj (stripσ_injective hpos) _ _ (occInj_apply (stripσ_injective hpos)))
    (fun _ _ h => stripσ_injective hpos h)
  N := 2 * N
  pos := stripPos N
  inj := (stripPos N).injective
  range2 := rangeOK_conv_strip (jlevel0 M).B pos

omit [Fintype R] [DecidableEq R] in
/-- The logical level on two lines acts with nearest-neighbour `CNOT`s. -/
theorem isNN_jlocalized (M : MagicIn A R) (pos : A.C.Q → Fin N)
    (hpos : Function.Injective pos) :
    ∀ x ∈ (jlocalized M pos hpos).lv.B.prog, ∀ u v h, x.2 = .cnot u v h →
      StripNN (N := N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out] {σ : Matrix (R → F2) (R → F2) ℂ}

/-- **The layout of the logical level on two lines, as a causal refinement** of the logical
level. -/
noncomputable def ref0 (M : MagicIn A R) (pos : A.C.Q → Fin N) (hpos : Function.Injective pos)
    (hσ : IsDensity σ) :
    LocationRefinement (cnoisy (jlocalized M pos hpos).lv (jlocalized M pos hpos).good hσ)
      (cnoisy (jlevel0 M) (jgood_level0 M) hσ) :=
  convRefJ (lv := jlevel0 M) (st := stripσ pos) (path := stripW pos) (jgood_level0 M)
    (safeWalks_strip pos) (wf_occInj _)
    (occOK_inj (stripσ_injective hpos) _ _ (occInj_apply (stripσ_injective hpos)))
    (fun _ _ h => stripσ_injective hpos h) (fun _ => occInj_apply (stripσ_injective hpos) _) hσ

theorem fiber_ref0_wl (M : MagicIn A R) (pos : A.C.Q → Fin N) (hpos : Function.Injective pos)
    (hσ : IsDensity σ) (r : R) :
    (ref0 M pos hpos hσ).fiber ((jlevel0 M).wl r) ⊆ {(jlocalized M pos hpos).lv.wl r} := by
  intro x hx
  have hpar : x.val.1 = (jlevel0 M).wl r := LocationRefinement.mem_fiber.mp hx
  obtain ⟨P1, P2, he, -⟩ := M.first r
  have hmem : (M.wl r, Op.wait (M.ι r)) ∈ (jlevel0 M).B.prog := by
    change (M.wl r, Op.wait (M.ι r)) ∈ A.C.prog
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  have hent : entry (jlevel0 M).B ((jlevel0 M).wl r) = (M.wl r, Op.wait (M.ι r)) :=
    entry_eq (jlevel0 M).B hmem
  refine Finset.mem_singleton.mpr (eq_mainLab (jlevel0 M).B (stripσ pos) (stripW pos)
    (fun a b hab h => ?_) x hpar)
  rw [hent] at h
  cases h

end Localize

/-! ### The two-line threshold theorem with magic states distilled inside the tower -/

section Main

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {N : ℕ}
  (pos : (compW A M F).C.Q → Fin N) (hpos : Function.Injective pos)

/-- **The level `0` of the local distilled tower**: the composite of `A` with a factory `F` per
magic qubit, its raw magic states at the input waits, laid out on two lines. -/
noncomputable abbrev dX : JPlaced (compW A M F) (Rm × F.Lv) :=
  jlocalized (compMagic A M F) pos hpos

/-- **The local distilled tower**: its level `n`. -/
noncomputable abbrev dlev (n : ℕ) : JPlaced (compW A M F) (Rm × F.Lv) :=
  ltower (dX A M F pos hpos) n

variable {I : Type} [Fintype I]

/-- **The two-line threshold theorem with magic states distilled inside the tower, causal
adversarial form** (Gottesman, Sections 13.4, 14.7 and 15.2.2–15.2.3): let `A` be a Clifford
circuit with causal feed-forward consuming the magic states of its register `M`, each fed by a
copy of the factory `F` (`F.dep` rounds of 15-to-1 distillation) whose raw magic states are
injected by noisy encoders at every level, the whole laid out on two lines of qubits with
nearest-neighbour `CNOT`s at every level. Under causal adversarial local stochastic Pauli noise
of rate `p` with `708971684445 p ≤ 1 / 2` on the level `n`, the outcome distribution is within
`T lc n p + |R| 105 ^ (2 ^ r - 1) (50017 p) ^ (2 ^ r)` of the outcome distribution of `A` on
perfect magic states, `T` the number of locations of the logical level on two lines and
`lc n p = p_loc (p / p_loc) ^ (2 ^ n)`, `p_loc = 1 / 708971684445` (`lc_eq`). -/
theorem local_distill_statDist_le_adv (n : ℕ)
    (ν : AdvNoise (cnoisy (dlev A M F pos hpos n).lv (dlev A M F pos hpos n).good
      (isDensity_sigmaL F (Rm := Rm))) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : 708971684445 * p ≤ 1 / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (dX A M F pos hpos).lv.B.L * lc n p +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (50017 * p) ^ (2 ^ F.dep)) := by
  have hσ := isDensity_sigmaL F (Rm := Rm)
  set X := dX A M F pos hpos
  set ν1 := lredTo X hσ n ν
  obtain ⟨hC, hΩ⟩ := rate_lredTo X hσ n ν hp0 (fun l _ => hν l) fun r => hν _
  let ν0 : AdvNoise (cn (compMagic A M F) hσ 0) I :=
    (ref0 (compMagic A M F) pos hpos hσ).toLevelReduction.reduce ν1
  have hout : ν0.out = ν.out :=
    ((ref0 (compMagic A M F) pos hpos hσ).toLevelReduction.reduce_out ν1).trans
      (lredTo_out X hσ n ν)
  have hrate : ∀ y, ν0.rate y = ∑ x ∈ (ref0 (compMagic A M F) pos hpos hσ).fiber y, ν1.rate x :=
    fun y => LocationRefinement.rate_toLevelReduction (ref0 (compMagic A M F) pos hpos hσ)
      ν1.rate y
  have hideal : (cn (compMagic A M F) hσ 0).ideal = A.adaptLaw (MInj.embed M.ι sigmaT) := by
    change (MInj.jnoisy (compMagic A M F) hσ 0).ideal = _
    rw [MInj.jnoisy_zero_ideal]
    exact comp_ideal A M F
  rw [← hideal, ← hout]
  refine (statDist_le_of_good ν0 (malSet A M F) fun i hi => level0_good A M F _ hi).trans ?_
  have hc0 : 0 ≤ lc n p := lc_nonneg n hp0
  have hKp : 0 ≤ 708971684445 * p := by positivity
  have hω : ∀ y, ν0.rate (Sum.inl y) ≤ 50017 * p := fun y => by
    refine (hrate _).trans_le ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fiber_ref0_wl _ pos hpos hσ y)
      fun x _ _ => ν1.rate_nonneg x).trans ?_
    rw [Finset.sum_singleton]
    exact (hΩ y).trans (by have := lω_le n p hp0 hp; linarith)
  have hf : ∀ S : Finset (compW A M F).C.L, 0 ≤ ∏ l ∈ S, ν0.rate l := fun S =>
    Finset.prod_nonneg fun l _ => ν0.rate_nonneg l
  refine (sum_union_le_of_nonneg hf _ _).trans (add_le_add ?_ ?_)
  · refine (le_of_eq (sum_image_singleton (fun l : (comp A M F).C.L =>
      (Sum.inr l : (compW A M F).C.L)) Sum.inr_injective _)).trans ?_
    have hle : ∀ l : (comp A M F).C.L, ν0.rate (Sum.inr l) ≤
        ∑ _x ∈ (ref0 (compMagic A M F) pos hpos hσ).fiber (Sum.inr l), lc n p := by
      intro l
      refine (hrate _).trans_le ?_
      refine Finset.sum_le_sum fun x hx => hC x fun r hr => ?_
      have hpar := LocationRefinement.mem_fiber.mp hx
      rw [hr] at hpar
      exact Sum.inl_ne_inr hpar
    refine (Finset.sum_le_sum fun l _ => hle l).trans ?_
    have hfib : ∑ y : (compW A M F).C.L,
        ∑ _x ∈ (ref0 (compMagic A M F) pos hpos hσ).fiber y, lc n p =
          ∑ _x : X.lv.B.L, lc n p :=
      Finset.sum_fiberwise Finset.univ (ref0 (compMagic A M F) pos hpos hσ).parent
        fun _ => lc n p
    have hsplit : ∑ l : (comp A M F).C.L,
        ∑ _x ∈ (ref0 (compMagic A M F) pos hpos hσ).fiber (Sum.inr l), lc n p ≤
          ∑ y : (compW A M F).C.L,
            ∑ _x ∈ (ref0 (compMagic A M F) pos hpos hσ).fiber y, lc n p := by
      have e := Fintype.sum_sum_type (fun y : (Rm × F.Lv) ⊕ (comp A M F).C.L =>
        ∑ _x ∈ (ref0 (compMagic A M F) pos hpos hσ).fiber y, lc n p)
      refine le_of_le_of_eq ?_ e.symm
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hc0)
    refine hsplit.trans (le_of_eq (hfib.trans ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · exact sum_biUnion_mal F (fun r => ⟨fun x => (Sum.inl (r, x) : (compW A M F).C.L),
      fun _ _ h => (Prod.mk.inj (Sum.inl_injective h)).2⟩) ν0.rate_nonneg
      (fun r x => hω (r, x)) (by positivity)

/-- **The two-line threshold theorem with magic states distilled inside the tower, physical
form**: Pauli faults fixed in advance, local stochastic of rate `p` with
`708971684445 p ≤ 1 / 2` on the level `n` of the local tower (injection encoders, factories and
idle waits included), the controller decoding the logical record in time order and applying the
gates chosen on it. -/
theorem local_distill_statDist_le (n : ℕ)
    (ν : AdvNoise (snoisy (dlev A M F pos hpos n).lv.B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : 708971684445 * p ≤ 1 / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i *
        ((dlev A M F pos hpos n).lv.toI sigmaT).physLaw (ν.real i).val x)
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (dX A M F pos hpos).lv.B.L * lc n p +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (50017 * p) ^ (2 ^ F.dep)) := by
  have hσ := isDensity_sigmaL F (Rm := Rm)
  have hg := (dlev A M F pos hpos n).good.igood hσ
  let ν' : AdvNoise (cnoisy (dlev A M F pos hpos n).lv (dlev A M F pos hpos n).good hσ) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property,
        fun _ _ _ _ => rfl, by
        convert ILevel.isProbDist_physLaw hg (ν.real i).val using 1
        exact ILevel.lawG_const hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := local_distill_statDist_le_adv A M F pos hpos n ν' hp0 hp hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => ν.w i * z) (congrFun (ILevel.lawG_const hg (ν.real i).val) x).symm

/-- `lc n p = p_loc (p / p_loc) ^ (2 ^ n)` with `p_loc = 1 / 708971684445`. -/
theorem lc_eq_ploc (n : ℕ) (p : ℝ) :
    lc n p = 1 / 708971684445 * (p / (1 / 708971684445)) ^ (2 ^ n) := by
  rw [lc_eq]
  field_simp

end Main

/-! ### Any accuracy, with canonical positions on the line -/

section Accuracy

/-- Positions of the qubits of a circuit on a line, in the order of `Fintype.equivFin`. -/
noncomputable def canonPos {Out' : Type} (C : STower.Circuit Out') : C.Q → Fin (Fintype.card C.Q) :=
  Fintype.equivFin C.Q

theorem canonPos_injective {Out' : Type} (C : STower.Circuit Out') :
    Function.Injective (canonPos C) :=
  (Fintype.equivFin C.Q).injective

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm)

/-- The level `n` of the local distilled tower with `r` rounds of distillation, the logical
qubits on a line in a canonical order. -/
noncomputable abbrev clev (r n : ℕ) : JPlaced (compW A M (Fac.depth r)) (Rm × (Fac.depth r).Lv) :=
  dlev A M (Fac.depth r) (canonPos _) (canonPos_injective _) n

/-- **Universal fault tolerance on two lines of nearest-neighbour qubits, to any accuracy,
without noiseless magic states** (Gottesman, Theorem 10.4 with Sections 13.4, 14.7 and
15.2.2–15.2.3): for `0 ≤ p` with `708971684445 p < 1 / 2` and every `ε > 0` there are a number of
distillation rounds `r` and a level `n` such that, under every local stochastic Pauli noise of
rate at most `p` on the level `n` of the local distilled tower, whose every `CNOT` acts on
nearest neighbours of two lines (`isNN_jlocalized`, `isNN_ltower`), the outcome distribution is
within `ε` of the outcome distribution of `A` on perfect magic states. -/
theorem local_distill_lt {p ε : ℝ} (hp0 : 0 ≤ p) (hp : 708971684445 * p < 1 / 2)
    (hε : 0 < ε) :
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (clev A M r n).lv.B) I),
      (∀ L, ν.rate L ≤ p) →
      totalVariationDistance (fun x => ∑ i, ν.w i * ((clev A M r n).lv.toI sigmaT).physLaw (ν.real
          i).val x)
        (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  have hq : 105 * (50017 * p) < 1 := by linarith
  obtain ⟨r, hr⟩ := exists_mul_pow_two_pow_lt (Nat.cast_nonneg (Fintype.card Rm))
    (by positivity : (0 : ℝ) ≤ 105 * (50017 * p)) hq (half_pos hε)
  have hfac : (Fintype.card Rm : ℝ) * (105 ^ (2 ^ r - 1) * (50017 * p) ^ (2 ^ r)) < ε / 2 := by
    refine lt_of_le_of_lt ?_ hr
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_pow (105 : ℝ) (50017 * p)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by positivity)
  set T : ℝ :=
    (Fintype.card (dX A M (Fac.depth r) (canonPos _) (canonPos_injective _)).lv.B.L : ℝ)
  obtain ⟨n, hn⟩ := exists_mul_pow_two_pow_lt (by positivity : (0 : ℝ) ≤ T / 708971684445)
    (by positivity : (0 : ℝ) ≤ 708971684445 * p) (by linarith) (half_pos hε)
  refine ⟨r, n, fun ν hν => lt_of_le_of_lt (local_distill_statDist_le A M (Fac.depth r) _ _ n ν
    hp0 hp.le hν) ?_⟩
  rw [Fac.dep_depth, lc_eq]
  have e : T * ((708971684445 * p) ^ (2 ^ n) / 708971684445) =
      T / 708971684445 * (708971684445 * p) ^ (2 ^ n) := by ring
  rw [e]
  linarith

end Accuracy

/-! ### Example: the `T` gate with its magic state distilled inside the local tower -/

section Example

/-- **The `T` gate on two lines with its magic state distilled inside the tower** (non-vacuity):
the `T` injection `MTower.tInj` whose magic state is produced by `r` rounds of 15-to-1
distillation from raw states injected at every level, the whole laid out on two lines with
nearest-neighbour `CNOT`s at every level. At the rate `10⁻¹³` every accuracy is reached:
the outcome distribution tends to `((2 + √2) / 4, (2 - √2) / 4)`, impossible for Clifford
circuits on stabilizer inputs. -/
theorem tInj_local_distilled_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I]
      (ν : AdvNoise (snoisy (clev (MInj.withWaits MTower.tInj tMag) tMagicD r n).lv.B) I),
      (∀ L, ν.rate L ≤ 1 / 10 ^ 13) →
      totalVariationDistance (fun x => ∑ i, ν.w i * ((clev (MInj.withWaits MTower.tInj tMag) tMagicD
          r n).lv.toI
          sigmaT).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) < ε := by
  have e : (MInj.withWaits MTower.tInj tMag).adaptLaw (MInj.embed tMagicD.ι sigmaT) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 :=
    (MInj.adaptLaw_withWaits MTower.tInj tMag _).trans
      ((congrArg MTower.tInj.adaptLaw embed_tMag).trans MTower.tInj_adaptLaw)
  have h := local_distill_lt (MInj.withWaits MTower.tInj tMag) tMagicD (p := 1 / 10 ^ 13)
    (by norm_num) (by norm_num) hε
  rwa [e] at h

end Example

/-! ### The compiled circuit on two lines with distilled magic states -/

section Compiled

open CompilingMultiQubit CompilingBudget CompilingEmbedded SolovayKitaev MagicRealize CDist
open scoped Matrix.Norms.L2Operator

variable (κ : Type) [Fintype κ] [DecidableEq κ]

/-- **The compiled circuit on two lines with its magic states distilled inside the tower, from
any per-gate compiler** (Gottesman, Theorem 10.4 with Sections 13.4, 15.1.2 and
15.2.2–15.2.3): compile a circuit of `T ≥ 1` gates `V i ∈ U(2^|κ|)` on a register `ι` gate by gate
into Clifford + `T` words `w i` (`f δ` gates for accuracy `δ`), realize the whole word by the gate
symbols `gl` (`|gl| ≤ T f(ε/2T)`, every `T` by injection of a distilled magic state). For every
`p` with `708971684445 p < 1 / 2` there are `r` rounds of distillation and a level `n` such that,
under every local stochastic Pauli noise of rate at most `p` on the level `n` of the local
distilled tower — every `CNOT` on nearest neighbours of two lines — the physical output
distribution is within `ε` of `born (V |0…0⟩)`. -/
theorem compiled_local_distilled_of_compiler {f : ℝ → ℝ}
    (hreg : ∀ (U : Matrix.unitaryGroup (κ → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (κ → F2) (κ → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates κ) ∧
        ‖μ • l.prod - (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ)
    (ι : Type) [Fintype ι] [DecidableEq ι] {T : ℕ} (e : Fin T → κ → ι)
    (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ) {ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
      (∀ i, ((w i).length : ℝ) ≤ f (ε / (2 * T))) ∧
      ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * f (ε / (2 * T)) ∧
        ∀ {p : ℝ}, 0 ≤ p → 708971684445 * p < 1 / 2 → ∃ r n : ℕ,
          ∀ {I : Type} [Fintype I]
            (ν : AdvNoise (snoisy (clev (ccirc gl.get) (cmag gl.get) r n).lv.B) I),
            (∀ L, ν.rate L ≤ p) →
            totalVariationDistance (fun x => ∑ i, ν.w i *
                ((clev (ccirc gl.get) (cmag gl.get) r n).lv.toI sigmaT).physLaw (ν.real i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨w, hw, hlen, hsum, hψ⟩ := embedded_budget_of_compiler κ hreg ι e he V hT hε hε1
  have hms : ∀ M ∈ (List.ofFn w).flatten, M ∈ cliffordTRegisterGates ι := by
    intro M hM
    obtain ⟨l, hl, hMl⟩ := List.mem_flatten.mp hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hw i M hMl
  obtain ⟨gl, μ, hμ, hgl, hprod⟩ := exists_rgate_word _ hms
  have hgl' : (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) := by
    rw [← flatten_length, hgl]
  have hborn : born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)) =
      born (circuitOut (List.ofFn fun i => (w i).prod).prod (EuclideanSpace.single 0 1)) := by
    rw [← flatten_prod, hprod, born_circuitOut_smul hμ]
  have h0 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (ι → F2))‖ = 1 := by simp
  refine ⟨w, hw, hlen, gl, hgl'.trans_le hsum, fun {p} hp0 hp => ?_⟩
  obtain ⟨r, n, h⟩ := local_distill_lt (ccirc gl.get) (cmag gl.get) hp0 hp (half_pos hε)
  refine ⟨r, n, fun {I} _ ν hν => ?_⟩
  have h1 := h ν hν
  have e1 : (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) =
      born (circuitOut (List.ofFn fun i => (w i).prod).prod (EuclideanSpace.single 0 1)) :=
    (adaptLaw_ccirc_word gl).trans hborn
  rw [e1] at h1
  have h2 := (hψ _ h0).1
  have h3 := (totalVariationDistance_triangle _ (born (circuitOut (List.ofFn fun i =>
      (w i).prod).prod
    (EuclideanSpace.single 0 1))) _).trans_lt (add_lt_add h1 h2)
  linarith

variable [Nonempty κ]

/-- **The compiled circuit on two lines, end to end, unconditionally** (Solovay–Kitaev): as
`compiled_local_distilled_of_compiler` with `K log^κ (2T/ε)` gates per compiled gate, `K`
independent of the register. -/
theorem compiled_local_distilled_level :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
          ∀ {p : ℝ}, 0 ≤ p → 708971684445 * p < 1 / 2 → ∃ r n : ℕ,
            ∀ {I : Type} [Fintype I]
              (ν : AdvNoise (snoisy (clev (ccirc gl.get) (cmag gl.get) r n).lv.B) I),
              (∀ L, ν.rate L ≤ p) →
              totalVariationDistance (fun x => ∑ i, ν.w i *
                  ((clev (ccirc gl.get) (cmag gl.get) r n).lv.toI sigmaT).physLaw
                    (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_local_distilled_of_compiler κ
    (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

end Compiled

end DLocal
