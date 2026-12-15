/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeWellFormed
import FTQCLean.FT.Tower.UnencodeOutput
import FTQCLean.FT.Tower.Post.RecordMarginal

/-!
# Soundness of one step of unencoding

One step of unencoding (`Gadgets.Unenc.step`) is a circuit encoded once more, followed by one copy
of the decoding gadget on the block of every output qubit (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502 and Figure `fig:FTprep`; Aliferis–Gottesman–Preskill,
`quant-ph/0504218`, §5 and the decoding of a level-`n` block to the physical level). This file
proves that one step preserves soundness of unencoding (`Gadgets.Unenc.IsUnencodingSound.step`):
the residual, a Pauli error with `X` and `Z` part, stays supported in the bad region (in both
parts) modulo the stabilizer space `S` of Pauli errors. The tower of preparation and unencoding
with storage steps iterates this step (`FT/Tower/WaitTower.lean`, `FT/Tower/WaitTowerLev.lean`).

The step applies the reduction of one step (`Gadgets.Unenc.exists_step_frame`) to the circuit:
the residual after the step agrees, at every output qubit outside the bad region, with the
residual before it for the reduced faults `F₀` at the ideal record shifted by the flip of a
`Z`-type input error `v`, plus the residual of `v` without faults (`OutCirc.stabTerm`). Soundness
before the step controls the first term; the second lies in `S` by the stabilizer hypothesis. The
step compares the `X` and the `Z` part of the two residuals at every output qubit outside the bad
region, so both parts are controlled at once. The tracking rule after the step is the step rule of
the decoding gadgets plus the rule before it on the decoded record.

The file also defines the recursion of `n` steps from a logical circuit without storage steps
(`Gadgets.Unenc.frLev`, with `Gadgets.Unenc.lev`), for its preparation property
(`Gadgets.Unenc.prepares_lev`).

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.stepBlock`: the encoded circuit as a block on fresh qubits of one
  step of unencoding.
* `FTQCLean.Tower.Gadgets.Unenc.frLev`: the tracking rule of `n` steps.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound.step`: one step preserves soundness.
* `FTQCLean.Tower.Gadgets.Unenc.wellFormed_lev`,
  `FTQCLean.Tower.Gadgets.Unenc.not_isMeas_of_out_mem`: `n` steps are well formed, and their
  output qubits are never measured.

**Scope restriction (unencoding semantics):** the decoding gadget enters through its certificate
(`Gadgets.Unenc.IsDecoding`); the circuit is well formed with output qubits that are never
measured; the noiseless simulation and the code-space records of one level of encoding are the
hypotheses of the threshold theorem (`Gadgets.IsWellFormed.toleratesRate_iterate_of_isFT`); the
records of the copies of the decoding gadget are assumed to lie in the additivity set of the
certificate after the correction by the tracked frame; the residual of a `Z`-type input error
without faults is assumed to lie in `S`. Recorded in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame CircuitMemory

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
    {S : Submodule F2 (Symp O F2)}
    (hStab : ∀ v : Symp Y.circ.Q F2, Symp.x v = 0 → ∀ r, Y.circ.frag.recLaw r ≠ 0 →
      Y.stabTerm fr v r ∈ S)
    (h : IsUnencodingSound Y fr reg fail S) :
    IsUnencodingSound (U.step Y)
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l)))
      (fun Φ => reg (U.down t Y Φ) ∪ U.copies Y Φ) (fun Φ => fail (U.down t Y Φ)) S := by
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
  refine ⟨x₀ + Y.stabTerm fr v d, add_mem hx₀ (hStab v hv d hd0), fun i hi => ?_⟩
  rw [mem_sympRegion_iff]
  by_contra hqR
  set q := Sum.elim id id i with hqdef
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
  have hi_eq : (U.step Y).residual
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) F s i =
      (Y.stabTerm fr v d + Y.residual fr F₀ (d + Y.circ.frag.flipIn v 0)) i := by
    clear_value q
    subst hqdef
    rcases i with j | j
    · exact hxq
    · exact hzq
  apply hq1
  refine mem_sympRegion_iff.1 (hP₀ i fun h0 => hi ?_)
  rw [Pi.add_apply, Pi.add_apply, hi_eq, Pi.add_apply, f2_add_add_add_self]
  rw [Pi.add_apply] at h0
  exact h0

end Gadgets.Unenc

end FTQCLean.Tower
