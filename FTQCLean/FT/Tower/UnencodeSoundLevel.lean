/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeWellFormed
import FTQCLean.FT.Tower.UnencodeOutput
import FTQCLean.FT.Tower.Post.RecordMarginal

/-!
# Soundness of unencoding at every level

Preparation and unencoding at level `n + 1` is one step of unencoding applied to the circuit of
level `n` (`Gadgets.Unenc.lev`): the circuit of level `n` encoded once more, followed by one copy
of the decoding gadget on the block of every output qubit (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502 and Figure `fig:FTprep`; Aliferis–Gottesman–Preskill,
`quant-ph/0504218`, §5 and the decoding of a level-`n` block to the physical level). This file
proves soundness of unencoding at every level (`Gadgets.Unenc.isUnencodingSound_lev`) by
induction on the level, with the invariant that the sector of the residual is supported in the
bad region modulo the stabilizer space `S`.

The step of the induction applies the reduction of one step (`Gadgets.Unenc.exists_step_frame`)
to the circuit of level `n`: the residual of level `n + 1` agrees, at every output qubit outside
the bad region, with the residual of level `n` for the reduced faults `F₀` at the ideal record
shifted by the flip of a `Z`-type input error `v`, plus the residual of `v` without faults
(`OutCirc.stabTerm`). The induction hypothesis controls the first term; the second has its sector
in `S` by the per-level stabilizer hypothesis. The tracking rule of level `n + 1`
(`Gadgets.Unenc.frLev`) is the step rule of the decoding gadgets plus the rule of level `n` on the
decoded record.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.stepBlock`: the encoded circuit as a block on fresh qubits of one
  step of unencoding.
* `FTQCLean.Tower.Gadgets.Unenc.frLev`: the tracking rule of level `n`.
* `FTQCLean.Tower.Gadgets.Unenc.stabSpan`: the span of the sectors of the residuals without
  faults of `Z`-type input errors below level `n`.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.wellFormed_lev`: preparation and unencoding is well formed at
  every level.
* `FTQCLean.Tower.Gadgets.Unenc.isUnencodingSound_lev`: soundness of unencoding at every level.
* `FTQCLean.Tower.Gadgets.Unenc.isUnencodingSound_lev_stabSpan`: soundness modulo `stabSpan`,
  without the stabilizer hypothesis.
* `FTQCLean.Tower.Gadgets.Unenc.ancillaQuality_lev`: an ancilla pair prepared and unencoded at
  level `n` satisfies the hypothesis `CircuitMemory.AncillaQuality` of the gate stages, modulo a
  subspace `Sp` of the errors of the two blocks.

**Scope restriction (unencoding semantics):** the decoding gadget enters through its certificate
(`Gadgets.Unenc.IsDecoding`); the circuits of every level are well formed when the gadgets, the
decoding gadget and the logical circuit are (`Gadgets.Unenc.wellFormed_lev`); the noiseless
simulation and the code-space records of one level of encoding are the hypotheses of the
threshold theorem (`Gadgets.IsWellFormed.toleratesRate_iterate_of_isFT`); the records of the
copies of the decoding gadget are assumed to lie in the additivity set of the certificate after
the correction by the tracked frame at every level below `n`; the sector of the residual of a
`Z`-type input error without faults is assumed to lie in `S` at every level below `n`, or `S` is
taken to be the span of these sectors (`Gadgets.Unenc.stabSpan`); that its elements stabilize the
ideal output is a statement about states, which the frame semantics does not express (for a
circuit whose corrected output does not depend on the branch it stabilizes the output,
`Frag.toMatrix_cliffordAut_conj_branch`). Recorded in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets.Unenc

/-- Filtering the left summands out of a list of left summands followed by right summands. -/
theorem _root_.List.filter_map_inl_append {α β : Type*} (A : List α) (B : List β) {p : α ⊕ β → Bool}
    (h₁ : ∀ a, p (Sum.inl a) = true) (h₂ : ∀ b, p (Sum.inr b) = false) :
    (A.map Sum.inl ++ B.map Sum.inr).filter p = A.map Sum.inl := by
  simp [List.filter_append, List.filter_map, Function.comp_def, h₁, h₂]

variable {G : Gadgets} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]

/-! ### The encoded circuit as a block -/

/-- **The encoded circuit is a block on fresh qubits** of one step of unencoding: its locations
come first, on its own qubits. -/
noncomputable def stepBlock (Y : OutCirc Out O) :
    (U.step Y).circ.frag.Block (G.compile Y.circ).frag where
  loc := Function.Embedding.inl
  qubit := Function.Embedding.inl
  op_loc _ := rfl
  order_filter := List.filter_map_inl_append _ _
    (fun a => by simp only [decide_eq_true_eq]; exact ⟨a, rfl⟩)
    fun _ => by simp only [decide_eq_false_iff_not]; exact fun ⟨_, hc⟩ => Sum.inl_ne_inr hc
  fresh := by
    change ((G.compile Y.circ).frag.order.map Sum.inl ++
      ((univ : Finset O).toList ×ˢ U.frag.order).map Sum.inr).Pairwise _
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a ha _ _ h _ => ?_,
      List.pairwise_of_forall_mem_list fun _ _ b hb _ h' => ?_, fun a ha _ _ h _ => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact absurd rfl (h x)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨_, hc⟩ := h'
      exact absurd hc Sum.inl_ne_inr
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact absurd rfl (h x)

variable {U}

/-- A record of one step of unencoding of positive probability restricts to a record of the
encoded circuit of positive probability. -/
theorem recLaw_compile_ne_zero {Y : OutCirc Out O} {s : (U.step Y).circ.frag.Loc → F2}
    (hs : (U.step Y).circ.frag.recLaw s ≠ 0) :
    (G.compile Y.circ).frag.recLaw (fun l => s (Sum.inl l)) ≠ 0 :=
  (U.stepBlock Y).recLaw_ne_zero hs

omit [Fintype O] [DecidableEq O] in
/-- Under noiseless simulation, a record of the encoded circuit of positive probability decodes
to a record of positive probability. -/
theorem recLaw_decode_ne_zero_of_sum {C : Circ Out}
    (hlaw : ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀, (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    {s₁ : G.EncLoc C → F2} (h : (G.compile C).frag.recLaw s₁ ≠ 0) :
    C.frag.recLaw (G.decode C s₁) ≠ 0 := by
  have hnn : ∀ s, 0 ≤ (G.compile C).frag.recLaw s := fun s => by
    rw [Frag.recLaw_eq_nsq]
    exact Noiseless.nsq_nonneg _
  intro h0
  rw [← hlaw] at h0
  have hm : s₁ ∈ univ.filter fun x => G.decode C x = G.decode C s₁ := by simp
  exact h ((sum_eq_zero_iff_of_nonneg fun s _ => hnn s).1 h0 s₁ hm)

variable (t : ℕ) (U) (X : OutCirc Out O)

/-! ### The output qubits at every level -/

/-- **An output qubit outside the bad region is touched by no location of the fault path**, at
every level outside the failure event: at level `0` the fault path is empty; at level `n + 1` the
output qubit is an ancilla of its own copy of the decoding gadget. -/
theorem out_notMem_support : ∀ (n : ℕ) (Ψ : Finset (U.lev X n).circ.frag.Loc) (o : O),
    ¬ U.fail t X n Ψ → o ∉ U.region t X n Ψ → ∀ L ∈ Ψ,
      (U.lev X n).out o ∉ ((U.lev X n).circ.frag.op L).support
  | 0, _, _, hf, _, L, hL, _ => hf ⟨L, hL⟩
  | n + 1, Ψ, o, _, ho, L, hL, hm => by
    rcases L with x | ⟨o', y⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
      exact Sum.inl_ne_inr (hi.trans (U.step_out (U.lev X n) o))
    · by_cases h : o' = o
      · subst h
        refine ho (mem_union_right _ ?_)
        simp only [copies, mem_filter, mem_univ, true_and]
        exact ⟨y, hL⟩
      · exact U.copyEmb_notMem_support (U.lev X n) h y (Sum.inr U.out) hm

/-- **No measurement acts on an output qubit**, at every level, if none does in the logical
circuit and none of the decoding gadget acts on its output ancilla. -/
theorem not_isMeas_of_out_mem
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (hUmeas : ∀ y, Sum.inr U.out ∈ (U.frag.op y).support → ¬ (U.frag.op y).kind.IsMeas) :
    ∀ (n : ℕ) (o : O) (L : (U.lev X n).circ.frag.Loc),
      (U.lev X n).out o ∈ ((U.lev X n).circ.frag.op L).support →
        ¬ ((U.lev X n).circ.frag.op L).kind.IsMeas
  | 0, o, L, h => hmeas o L h
  | n + 1, o, L, hm => by
    rcases L with x | ⟨o', y⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
      exact absurd (hi.trans (U.step_out (U.lev X n) o)) Sum.inl_ne_inr
    · by_cases h : o' = o
      · subst h
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
        have hi' : U.copyEmb (U.lev X n) o' ((U.frag.op y).qubit i) =
            U.copyEmb (U.lev X n) o' (Sum.inr U.out) := hi
        refine hUmeas y ?_
        rw [← (U.copyEmb _ o').injective hi']
        exact Finset.mem_map_of_mem _ (mem_univ i)
      · exact absurd hm (U.copyEmb_notMem_support (U.lev X n) h y (Sum.inr U.out))

/-- **Preparation and unencoding is well formed at every level** (Gottesman `1310.2984v3`,
Definition 10.1 and Section 6), if the gadgets and the decoding gadget are well formed and the
logical circuit is well formed with output qubits that are acted on and never measured. -/
theorem wellFormed_lev (hG : G.IsWellFormed) (hU : U.IsWellFormed) (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas) :
    ∀ n, (U.lev X n).circ.frag.WellFormed
  | 0 => hX
  | n + 1 => U.wellFormed_step hG hU (wellFormed_lev hG hU hX hXout hmeas n)
      (U.exists_out_mem_support X hU hXout n) (U.not_isMeas_of_out_mem X hmeas hU.out_not_meas n)

/-! ### The tracking rule and the induction -/

/-- **The tracking rule of level `n`**: none at level `0`; at level `n + 1`, the step rule of the
decoding gadgets (`frStep`) plus the rule of level `n` on the decoded record of the encoded
part. -/
noncomputable def frLev (trX trZ : (U.frag.Loc → F2) → F2) :
    (n : ℕ) → ((U.lev X n).circ.frag.Loc → F2) → Symp O F2
  | 0 => fun _ => 0
  | n + 1 => fun r => U.frStep (U.lev X n) trX trZ r +
      frLev trX trZ n (G.decode (U.lev X n).circ fun l => r (Sum.inl l))

theorem f2_add_add_add_self (a b c : F2) : a + b + (c + a) = b + c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

variable {t U}

/-- **The step of the induction** (Gottesman `1310.2984v3`, Section 6, lines 449–502; AGP
`quant-ph/0504218`, §5 and §9). If unencoding is sound for the circuit `Y` with tracking rule
`fr`, bad region `reg` and failure event `fail`, where no measurement and, outside the failure
event, no location of the fault path outside the bad region touches an output qubit, then it is
sound for `U.step Y` with the tracking rule `frStep` plus `fr` on the decoded record, the bad
region of the reduced fault path together with the output qubits whose copy of the decoding
gadget is faulty, and the failure event of the reduced fault path. -/
theorem IsUnencodingSound.step {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) {Y : OutCirc Out O} (hW : Y.circ.frag.WellFormed)
    (hlaw : ∀ s₀, ∑ s₁ with G.decode Y.circ s₁ = s₀,
      (G.compile Y.circ).frag.recLaw s₁ = Y.circ.frag.recLaw s₀)
    (hR : ∀ s₁, (G.compile Y.circ).frag.recLaw s₁ ≠ 0 → G.RecordsIdeal R Rec Y.circ s₁)
    {fr : (Y.circ.frag.Loc → F2) → Symp O F2} {reg : Finset Y.circ.frag.Loc → Finset O}
    {fail : Finset Y.circ.frag.Loc → Prop}
    (hmeas : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬ (Y.circ.frag.op L).kind.IsMeas)
    (hout : ∀ Ψ o, ¬ fail Ψ → o ∉ reg Ψ → ∀ L ∈ Ψ, Y.out o ∉ (Y.circ.frag.op L).support)
    (hRU : ∀ s : (U.step Y).circ.frag.Loc → F2, (U.step Y).circ.frag.recLaw s ≠ 0 → ∀ o,
      (fun y => s (U.locCopy Y o y)) + U.frag.flipIn (extendInl
        ((decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))) 0 ∈ RU)
    {sec : Symp O F2 →+ (O → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {S : Submodule F2 (O → F2)}
    (hStab : ∀ v : Symp Y.circ.Q F2, Symp.x v = 0 → ∀ r, Y.circ.frag.recLaw r ≠ 0 →
      sec (Y.stabTerm fr v r) ∈ S)
    (h : IsUnencodingSound Y fr reg fail sec S) :
    IsUnencodingSound (U.step Y)
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l)))
      (fun Φ => reg (U.down t Y Φ) ∪ U.copies Y Φ) (fun Φ => fail (U.down t Y Φ)) sec S := by
  intro Φ F hF hfail s hs
  obtain ⟨F₀, v, hF₀, hv, hstep⟩ := exists_step_frame hFT hd hlog hT hU hW hF
  have hc := recLaw_compile_ne_zero hs
  obtain ⟨hdec, hout'⟩ := hstep s (hR _ hc)
  obtain ⟨d, hd_def⟩ : ∃ d, G.decode Y.circ (fun l => s (Sum.inl l)) = d := ⟨_, rfl⟩
  rw [hd_def] at hdec
  have hd0 : Y.circ.frag.recLaw d ≠ 0 := hd_def ▸ recLaw_decode_ne_zero_of_sum hlaw hc
  have hd1 : Y.circ.frag.recLaw (d + Y.circ.frag.flipIn v 0) ≠ 0 := by
    rwa [Frag.recLaw_add_flipIn _ hv]
  obtain ⟨x₀, hx₀, hP₀⟩ := h _ F₀ hF₀ hfail _ hd1
  refine ⟨x₀ + sec (Y.stabTerm fr v d), add_mem hx₀ (hStab v hv d hd0), fun q hq => ?_⟩
  by_contra hqR
  have hq1 : q ∉ reg (U.down t Y Φ) := fun h => hqR (mem_union_left _ h)
  have hq2 : q ∉ U.copies Y Φ := fun h => hqR (mem_union_right _ h)
  obtain ⟨ex, ez⟩ := hout' q hq2 (fun L hL => ⟨hmeas q L hL,
    fun hLd => hout _ q hfail hq1 L hLd hL⟩) (hRU s hs q)
  have hB : Y.stabTerm fr v d + Y.residual fr F₀ (d + Y.circ.frag.flipIn v 0) =
      Symp.comap Y.out (Y.circ.frag.outFrame v F₀) + (fr (d + Y.circ.frag.flipIn v F₀) + fr d) := by
    have h1 : Y.circ.frag.outFrame v F₀ = Y.circ.frag.outFrame v 0 + Y.circ.frag.outFrame 0 F₀ := by
      rw [← Frag.outFrame_add, add_zero, zero_add]
    rw [OutCirc.stabTerm, OutCirc.residual, h1, map_add, Frag.flipIn_eq_add_flip _ v F₀,
      ← add_assoc]
    f2_abel
  have hres : (U.step Y).residual
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) F s =
      (Symp.comap (U.step Y).out ((U.step Y).circ.frag.outFrame 0 F) +
        U.frStep Y trX trZ (s + (U.step Y).circ.frag.flip F) + U.frStep Y trX trZ s) +
        (fr (d + Y.circ.frag.flipIn v F₀) + fr d) := by
    rw [OutCirc.residual, hdec, hd_def]
    f2_abel
  have hxq : Symp.x ((U.step Y).residual
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) F s) q =
      Symp.x (Y.stabTerm fr v d + Y.residual fr F₀ (d + Y.circ.frag.flipIn v 0)) q := by
    rw [hres, hB, map_add, Pi.add_apply, ex]
    simp only [map_add, Pi.add_apply]
  have hzq : Symp.z ((U.step Y).residual
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) F s) q =
      Symp.z (Y.stabTerm fr v d + Y.residual fr F₀ (d + Y.circ.frag.flipIn v 0)) q := by
    rw [hres, hB, map_add, Pi.add_apply, ez]
    simp only [map_add, Pi.add_apply]
  apply hq1
  refine hP₀ q fun h0 => hq ?_
  rw [Pi.add_apply, Pi.add_apply, hsec _ _ q hxq hzq, map_add, Pi.add_apply,
    f2_add_add_add_self]
  rw [Pi.add_apply] at h0
  exact h0

variable (t U)

/-- **Soundness of unencoding at every level** (Gottesman `1310.2984v3`, Section 6, lines
449–502; FGL `1808.03821`, Lemma 5; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and §9).
Let the gadgets be fault tolerant for `t` errors for a code of distance at least `2 t + 1`, with
logical action `IsFrameLogical` and frame-aware rules (`IsTracked`), let the decoding gadget have
the certificate `IsDecoding`, let the gadgets and the decoding gadget be well formed
(`IsWellFormed`), the logical circuit well formed with output qubits that are acted on and never
measured, and let one level of encoding have noiseless simulation (`hlaw`) with code-space ideal
records (`hR`), the hypotheses of the threshold theorem. If at every level below `n` the records of
the copies of the decoding gadget lie in the additivity set of the certificate after the
correction by the tracked frame (`hRU`), `sec` is additive and local, and at every level below `n`
the sector of the residual of a `Z`-type input error without faults lies in `S` (`hStab`), then
unencoding is sound at level `n` for the tracking rule `frLev`: outside the failure event, the
sector of the residual is supported in the bad region modulo `S`. -/
theorem isUnencodingSound_lev {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hlaw : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀,
      (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hR : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
      G.RecordsIdeal R Rec C s₁)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (hRU : ∀ k < n, ∀ s : (U.lev X (k + 1)).circ.frag.Loc → F2,
      (U.lev X (k + 1)).circ.frag.recLaw s ≠ 0 → ∀ o,
        (fun y => s (U.locCopy (U.lev X k) o y)) + U.frag.flipIn (extendInl
          ((decState (G := G) (fun l => s (Sum.inl l)) (U.lev X k).circ.frag.order).1
            ((U.lev X k).out o))) 0 ∈ RU)
    {sec : Symp O F2 →+ (O → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {S : Submodule F2 (O → F2)}
    (hStab : ∀ k < n, ∀ v : Symp (U.lev X k).circ.Q F2, Symp.x v = 0 →
      ∀ r, (U.lev X k).circ.frag.recLaw r ≠ 0 →
        sec ((U.lev X k).stabTerm (U.frLev X trX trZ k) v r) ∈ S) :
    IsUnencodingSound (U.lev X n) (U.frLev X trX trZ n) (U.region t X n) (U.fail t X n) sec S := by
  have hW := U.wellFormed_lev X hG hUW hX hXout hmeas
  induction n with
  | zero =>
    intro Φ F hF hfail s _
    have hF0 : F = 0 := funext fun l => hF.1 l fun hl => hfail ⟨l, hl⟩
    subst hF0
    refine ⟨0, S.zero_mem, fun q hq => absurd ?_ hq⟩
    have h0 : (U.lev X 0).circ.frag.outFrame 0 0 = 0 := by
      have h := (U.lev X 0).circ.frag.outFrame_add 0 0 0 0
      rw [add_zero, add_zero] at h
      exact add_eq_left.mp h.symm
    simp [OutCirc.residual, frLev, h0]
  | succ n ih =>
    refine (ih (fun k hk => hRU k (Nat.lt_succ_of_lt hk))
      fun k hk => hStab k (Nat.lt_succ_of_lt hk)).step hFT hd hlog hT hU (hW n) (hlaw _ (hW n))
      (hR _ (hW n)) (U.not_isMeas_of_out_mem X hmeas hUW.out_not_meas n)
      (U.out_notMem_support t X n) (hRU n n.lt_succ_self) hsec (hStab n n.lt_succ_self)

variable {U}

/-- **The stabilizer span of level `n`**: the span of the sectors of the residuals without faults
(`OutCirc.stabTerm`) of `Z`-type input errors at the levels below `n`, at records of positive
probability. It is the least `S` for which the per-level stabilizer hypothesis of
`isUnencodingSound_lev` holds. -/
noncomputable def stabSpan (trX trZ : (U.frag.Loc → F2) → F2) (sec : Symp O F2 →+ (O → F2))
    (n : ℕ) : Submodule F2 (O → F2) :=
  Submodule.span F2 {x | ∃ k < n, ∃ v : Symp (U.lev X k).circ.Q F2, Symp.x v = 0 ∧
    ∃ r, (U.lev X k).circ.frag.recLaw r ≠ 0 ∧
      sec ((U.lev X k).stabTerm (U.frLev X trX trZ k) v r) = x}

variable (U)

/-- **Soundness of unencoding at every level modulo the stabilizer span** (Gottesman
`1310.2984v3`, Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and
§9): under the hypotheses of `isUnencodingSound_lev` other than the stabilizer hypothesis,
unencoding at level `n` is sound modulo `stabSpan`. That `stabSpan` consists of stabilizers of the
ideal output is a statement about the states of the circuits, not about their frames. -/
theorem isUnencodingSound_lev_stabSpan {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hlaw : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀,
      (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hR : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
      G.RecordsIdeal R Rec C s₁)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (hRU : ∀ k < n, ∀ s : (U.lev X (k + 1)).circ.frag.Loc → F2,
      (U.lev X (k + 1)).circ.frag.recLaw s ≠ 0 → ∀ o,
        (fun y => s (U.locCopy (U.lev X k) o y)) + U.frag.flipIn (extendInl
          ((decState (G := G) (fun l => s (Sum.inl l)) (U.lev X k).circ.frag.order).1
            ((U.lev X k).out o))) 0 ∈ RU)
    {sec : Symp O F2 →+ (O → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o) :
    IsUnencodingSound (U.lev X n) (U.frLev X trX trZ n) (U.region t X n) (U.fail t X n) sec
      (stabSpan X trX trZ sec n) :=
  U.isUnencodingSound_lev t X hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas n hRU hsec
    fun k hk v hv r hr => Submodule.subset_span ⟨k, hk, v, hv, r, hr, rfl⟩

open Classical in
/-- **An ancilla pair prepared and unencoded at level `n` satisfies `AncillaQuality`** (link 7 of
the constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 441–502; FGL
`1808.03821`, Lemma 5). Under the hypotheses of `isUnencodingSound_lev` for a subspace `Sp` of
the errors of the two blocks `Q ⊕ Q` (the stabilizer subspace of the ideal pair, which may
contain logical operators of each block, such as `Z̄ ⊗ Z̄` for the encoded Bell pair), with fault
paths with a local stochastic law of rate `p ≥ 0`, ideal records of probability zero of weight
zero, `t ≥ 1` and `C(A, t + 1) p ^ t ≤ 1/2`, the sector of the residual of the pair for the
tracking rule `frLev` satisfies `AncillaQuality` modulo `Sp` with the bad region, rate `2 |U| p`
and failure probability `|C₀| p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`.

The stabilizer hypothesis `hStab` (the sector of the residual of a `Z`-type input error without
faults lies in `Sp`) is expected only when the corrected output does not depend on the record:
then the input error acts on the ideal output as a stabilizer
(`Frag.toMatrix_cliffordAut_conj_branch`); in general `stabSpan ≤ Sp` is a statement about the
states of the circuits, recorded in `docs/paper-gaps/gottesman_unencoding.tex`. -/
theorem ancillaQuality_lev {Q : Type} [Fintype Q] [DecidableEq Q] {X : OutCirc Out (Q ⊕ Q)}
    {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hlaw : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀,
      (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hR : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
      G.RecordsIdeal R Rec C s₁)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (hRU : ∀ k < n, ∀ s : (U.lev X (k + 1)).circ.frag.Loc → F2,
      (U.lev X (k + 1)).circ.frag.recLaw s ≠ 0 → ∀ o,
        (fun y => s (U.locCopy (U.lev X k) o y)) + U.frag.flipIn (extendInl
          ((decState (G := G) (fun l => s (Sum.inl l)) (U.lev X k).circ.frag.order).1
            ((U.lev X k).out o))) 0 ∈ RU)
    {sec : Symp (Q ⊕ Q) F2 →+ (Q ⊕ Q → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {Sp : Submodule F2 (Q ⊕ Q → F2)}
    (hStab : ∀ k < n, ∀ v : Symp (U.lev X k).circ.Q F2, Symp.x v = 0 →
      ∀ r, (U.lev X k).circ.frag.recLaw r ≠ 0 →
        sec ((U.lev X k).stabTerm (U.frLev X trX trZ k) v r) ∈ Sp)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (U.lev X n).circ.Loc}
    {F : Ω → (U.lev X n).circ.Loc → Symp (U.lev X n).circ.Q F2}
    {s : Ω → (U.lev X n).circ.Loc → F2}
    (hadm : ∀ ω, (U.lev X n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (U.lev X n).circ.frag.recLaw (s ω) = 0 → μ ω = 0) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : SmallSetFlip.IsLocalStochasticSet μ Φ p) (ht : 1 ≤ t)
    (hc : G.levelRatio t p ≤ 1 / 2) :
    CircuitMemory.AncillaQuality μ Sp
      (fun ω => sec ((U.lev X n).residual (U.frLev X trX trZ n) (F ω) (s ω)))
      (fun ω => (U.unencodeGadget t X n).region (Φ ω)) (2 * Fintype.card U.frag.Loc * p)
      (Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1))) :=
  U.ancillaQuality_of_sound t n hμ0 hadm hs0 hp hΦ ht hc
    (U.isUnencodingSound_lev t X hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas n hRU hsec hStab)

end Gadgets.Unenc

end FTQCLean.Tower
