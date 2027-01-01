/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Knill.FlaggedDecoding

/-!
# Knill's `C4/C6` scheme: failed decodings, damage cones and the recursive Bell pair

In Knill's recursive scheme (Knill, Nature 434, 39 (2005); Gottesman, Section 16.1, titled only;
book lines L8921, L13867, L15313) the encoded Bell pairs of level `m + 1` are prepared by
level-`m` gadgets: a level-`m` Clifford computation (`FTQCLean.FT.Knill.Computation`) on the
level-`m` sub-blocks of the two Bell blocks. This file follows such a computation **through its
failures**, and delivers the level-`(m + 1)` block in the form that the flagged decoding of
`FTQCLean.FT.Knill.FlaggedDecoding` takes as input.

## Results

* `KnillConcat.knillOut_eq_rep`, `KnillConcat.act`, `KnillConcat.frames_eq_act` (**exact frame
  dynamics**): whatever the decodings, the frame of every block at every step is a normalizer
  frame plus the output errors of the previous step; its logical value `act t b` follows the ideal
  circuit, shifted by the decoded logical value `δ` of the record fault, and replaced by the
  random by-product when the decoding is flagged.
* `KnillConcat.cone`, `KnillConcat.act_eq_logi` (**damage confinement**): the logical value of a
  block is the ideal one unless the block is in the forward cone, through the transversal `CNOT`s,
  of a failed decoding. `KnillConcat.cone_fail_subset`: the cone of the failures is the cone of the
  flagged decodings (observed) and the cone of the wrong ones.
* `KnillConcat.delivered`, `KnillConcat.delivered_eq` (**the delivered level-`(m + 1)` block**):
  the frames of the level-`m` blocks `σ j` glued into a level-`(m + 1)` block are a harmless
  frame plus a frame covered (`KnillConcat.Cov`) by the sub-blocks in the flagged cone (`flagSet`),
  the sub-blocks in the wrong cone and the qubits of the output errors of the last step
  (`dmgSet`), when the computation starts from harmless frames and its ideal circuit is the
  preparation.
* `KnillConcat.decF_delivered_wit`: hence Knill's flagged decoding of the delivered block fails
  only through the witnesses `KnillConcat.witF` of those marks.
* `KnillConcat.prob_flagCone_le`, `KnillConcat.prob_wrongCone_le`,
  `KnillConcat.prob_support_deliveredErr_le` (**the rates of the marks, without
  post-selection**): under local stochastic noise of rate at most `q` per location, a sub-block is
  in the cone of a failure with probability at most `T k (eb (9 q) m).1`, in the cone of a wrong
  decoding with probability at most `T k (eb (9 q) m).2`, and a set `S` of qubits of the delivered
  block all carry output errors with probability at most `(2 q) ^ #S`.
* `KnillConcat.delivered_instance`: the fault-free run delivers the ideal block up to a harmless
  frame.

## Restrictions

* The ideal logical circuit is a Clifford circuit by transversal `CNOT`s and gate teleportation,
  whose logical frame starts at `0` (harmless inputs). That this circuit prepares the encoded
  `C6` (or `C4`) Bell pair of level `m + 1` from level-`m` `|0⟩`, `|+⟩` blocks is the Hilbert-space
  content of the encoder and is not proved here; the frame statements hold for any such circuit.
* The cones are crude (a failure anywhere in the run is charged to every block in the bound
  `T k`), and the per-sub-block rates are union bounds. The joint local stochasticity of the
  marks of distinct sub-blocks and of distinct levels (the hypothesis `hV` of
  `KnillConcat.prob_decF_ne_le`) needs disjoint locations of the gadgets: that layout of the full
  recursive simulation, the verified preparation (a single failed level-`m` gadget damages at most
  one sub-block of each Bell block) and repeat-until-success are not formalized.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

/-! ### One step with any decoding outcome -/

section Step

variable {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2)

/-- **The logical frame after a step** of Knill's teleportation through a pair twisted by `C`:
`C (ℓ + δ)` when the record fault decodes to `δ`, the random by-product `C (L ρ₀)` when the
decoding is flagged. -/
def stepLogi (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2) (ρ₀ : Symp (Pos n) F2)
    (ℓ : Symp (KA n) F2) (d : Option (Symp (KA n) F2)) : Symp (KA n) F2 :=
  C (d.elim (L n ρ₀) (ℓ + ·))

/-- **One step of Knill's scheme, whatever the decoding**: the output is the representative of
the logical frame `stepLogi` plus the errors of the second Bell block and of the correction. -/
theorem knillOut_eq_rep (C : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2)
    {ρ₀ l g : Symp (Pos n) F2} (hρ : ρ₀ ∈ N n) (hl : l ∈ N n) (a₂ corr : Symp (Pos n) F2) :
    knillOut rep C ρ₀ (ρ₀ + l + g) a₂ corr =
      rep (stepLogi C ρ₀ (L n l) (dec knillCorr n g)) + a₂ + corr := by
  have hdec : dec knillCorr n (ρ₀ + l + g) = (dec knillCorr n g).map (L n (ρ₀ + l) + ·) :=
    dec_add knillCorr n ((N n).add_mem hρ hl) g
  rcases hg : dec knillCorr n g with _ | δ
  · simp only [knillOut, hdec, hg, Option.map_none, Option.getD_none, map_zero, stepLogi,
      Option.elim_none, add_zero]
    abel
  · simp only [knillOut, hdec, hg, Option.map_some, Option.getD_some, stepLogi,
      Option.elim_some, map_add]
    f2_abel

end Step

/-! ### The run through its failures -/

section Circuit

variable {k : ℕ}

theorem layer_congr {ι : Type*} (cn : Option (Fin k × Fin k)) {e f : Fin k → Symp ι F2}
    (b : Fin k) (h : ∀ b' ∈ nb cn b, e b' = f b') : layer cn e b = layer cn f b := by
  rcases cn with _ | ⟨c, t⟩
  · exact h b (by simp [nb])
  · by_cases hb : b = c ∨ b = t
    · have h' : ∀ b' ∈ ({c, t} : Finset (Fin k)), e b' = f b' := by
        simpa only [nb, hb, ↓reduceIte] using h
      have hc := h' c (by simp)
      have ht := h' t (by simp)
      by_cases hbc : b = c
      · subst hbc
        simp [layer, hc, ht]
      · have hbt := hb.resolve_left hbc
        subst hbt
        simp [layer, hbc, hc, ht]
    · have h' : ∀ b' ∈ ({b} : Finset (Fin k)), e b' = f b' := by
        simpa only [nb, hb, ↓reduceIte] using h
      rw [not_or] at hb
      simpa [layer, hb.1, hb.2] using h' b (mem_singleton_self b)

theorem layer_zero {ι : Type*} (cn : Option (Fin k × Fin k)) :
    layer cn (0 : Fin k → Symp ι F2) = 0 := by
  have h := layer_add cn (0 : Fin k → Symp ι F2) 0
  rw [add_zero] at h
  calc layer cn 0 = (layer cn 0 + layer cn 0) - layer cn 0 := by abel
    _ = layer cn 0 - layer cn 0 := by rw [← h]
    _ = 0 := sub_self _

variable {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (G : ℕ → Gate k n)
  (ρ₀ : ℕ → Fin k → Symp (Pos n) F2) (l₀ : Fin k → Symp (Pos n) F2) (φ : Faults k n)

/-- **The ideal logical frame vanishes** when the inputs are harmless: the ideal circuit is a
preparation. -/
theorem logi_eq_zero (hl₀ : ∀ b, L n (l₀ b) = 0) : ∀ t, logi G l₀ t = 0
  | 0 => funext fun b => hl₀ b
  | t + 1 => by
    funext b
    change (G t).C b (layer (G t).cn (logi G l₀ t) b) = 0
    rw [logi_eq_zero hl₀ t, layer_zero, Pi.zero_apply, map_zero]

/-- **The actual logical frames of the run**: the ideal circuit, shifted by the decoded values of
the record faults, and replaced by the random by-product at a flagged decoding. -/
noncomputable def act : ℕ → Fin k → Symp (KA n) F2
  | 0 => fun b => L n (l₀ b)
  | t + 1 => fun b => stepLogi ((G t).C b) (ρ₀ t b) (layer (G t).cn (act t) b)
      (dec knillCorr n (recFaultAt G φ t b))

/-- **Exact frame dynamics.** Whatever the decodings, the frame of every block at step `t` is a
normalizer frame with the logical value `act t b`, plus the output errors of the previous step. -/
theorem frames_eq_act {rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2} (hrep : IsRep rep)
    (hρ : ∀ t b, ρ₀ t b ∈ N n) (hl₀ : ∀ b, l₀ b ∈ N n) : ∀ t,
    ∃ l : Fin k → Symp (Pos n) F2, (∀ b, l b ∈ N n ∧ L n (l b) = act G ρ₀ l₀ φ t b) ∧
      frames rep G ρ₀ l₀ φ t = l + errAt φ t
  | 0 => ⟨l₀, fun b => ⟨hl₀ b, rfl⟩, rfl⟩
  | t + 1 => by
    obtain ⟨l, hl, he⟩ := frames_eq_act hrep hρ hl₀ t
    refine ⟨fun b => rep (act G ρ₀ l₀ φ (t + 1) b), fun b => hrep _, ?_⟩
    funext b
    have hlay := layer_N (G t).cn (fun b => (hl b).1) b
    have hrec : record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b =
        ρ₀ t b + layer (G t).cn l b + recFaultAt G φ t b := by
      simp only [record, recFaultAt, pre, he, layer_add, Pi.add_apply]
      f2_abel
    have hL : (fun b => L n (l b)) = act G ρ₀ l₀ φ t := funext fun b => (hl b).2
    change knillOut rep ((G t).C b) (ρ₀ t b) (record G ρ₀ φ t (frames rep G ρ₀ l₀ φ t) b)
      (φ.a₂ t b) (φ.corr t b) = _
    rw [hrec, knillOut_eq_rep rep _ (hρ t b) hlay.1, hlay.2, hL]
    simp only [errAt, Pi.add_apply]
    change _ = rep (stepLogi ((G t).C b) (ρ₀ t b) (layer (G t).cn (act G ρ₀ l₀ φ t) b)
      (dec knillCorr n (recFaultAt G φ t b))) + (φ.a₂ t b + φ.corr t b)
    abel

/-- The decoding of the record fault of block `b` at step `t` fails. -/
def Fail (t : ℕ) (b : Fin k) : Prop := dec knillCorr n (recFaultAt G φ t b) ≠ some 0

/-- The decoding of the record fault of block `b` at step `t` is flagged (observed). -/
def Flagged (t : ℕ) (b : Fin k) : Prop := dec knillCorr n (recFaultAt G φ t b) = none

/-- The decoding of the record fault of block `b` at step `t` is wrong (not observed). -/
def Wrong (t : ℕ) (b : Fin k) : Prop :=
  dec knillCorr n (recFaultAt G φ t b) ≠ none ∧ dec knillCorr n (recFaultAt G φ t b) ≠ some 0

open scoped Classical in
/-- **The forward cone** of the events `P`: the blocks at step `t` that an event at an earlier
step reaches through the transversal `CNOT`s. -/
noncomputable def cone (P : ℕ → Fin k → Prop) : ℕ → Finset (Fin k)
  | 0 => ∅
  | t + 1 => univ.filter fun b => P t b ∨ ∃ b' ∈ nb (G t).cn b, b' ∈ cone P t

theorem mem_cone_succ {P : ℕ → Fin k → Prop} {t : ℕ} {b : Fin k} :
    b ∈ cone G P (t + 1) ↔ P t b ∨ ∃ b' ∈ nb (G t).cn b, b' ∈ cone G P t := by
  simp [cone]

theorem cone_mono {P Q : ℕ → Fin k → Prop} (h : ∀ t b, P t b → Q t b) :
    ∀ t, cone G P t ⊆ cone G Q t
  | 0 => by simp [cone]
  | t + 1 => fun b hb => by
    rw [mem_cone_succ] at hb ⊢
    rcases hb with hb | ⟨b', hb', hc⟩
    · exact Or.inl (h t b hb)
    · exact Or.inr ⟨b', hb', cone_mono h t hc⟩

theorem cone_or (P Q : ℕ → Fin k → Prop) :
    ∀ t, cone G (fun t b => P t b ∨ Q t b) t ⊆ cone G P t ∪ cone G Q t
  | 0 => by simp [cone]
  | t + 1 => fun b hb => by
    rw [mem_cone_succ] at hb
    rw [mem_union, mem_cone_succ, mem_cone_succ]
    rcases hb with (h | h) | ⟨b', hb', hc⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases mem_union.1 (cone_or P Q t hc) with h | h
      · exact Or.inl (Or.inr ⟨b', hb', h⟩)
      · exact Or.inr (Or.inr ⟨b', hb', h⟩)

/-- **A block in a cone at step `t` is reached by an event of an earlier step.** -/
theorem exists_of_mem_cone {P : ℕ → Fin k → Prop} : ∀ {t : ℕ} {b : Fin k}, b ∈ cone G P t →
    ∃ s < t, ∃ b', P s b'
  | 0, _, h => by simp [cone] at h
  | t + 1, b, h => by
    rcases (mem_cone_succ G).1 h with h | ⟨b', -, hc⟩
    · exact ⟨t, by omega, b, h⟩
    · obtain ⟨s, hs, b'', h'⟩ := exists_of_mem_cone hc
      exact ⟨s, by omega, b'', h'⟩

/-- **The cone of the failures is the cone of the flagged decodings and the cone of the wrong
ones.** -/
theorem cone_fail_subset (t : ℕ) :
    cone G (Fail G φ) t ⊆ cone G (Flagged G φ) t ∪ cone G (Wrong G φ) t := by
  refine (cone_mono G (Q := fun t b => Flagged G φ t b ∨ Wrong G φ t b) (fun t b h => ?_) t).trans
    (cone_or G _ _ t)
  by_cases hn : dec knillCorr n (recFaultAt G φ t b) = none
  · exact Or.inl hn
  · exact Or.inr ⟨hn, h⟩

theorem flagged_fail {t : ℕ} {b : Fin k} (h : Flagged G φ t b) : Fail G φ t b := by
  unfold Flagged at h
  unfold Fail
  rw [h]
  exact (Option.some_ne_none _).symm

/-- **Damage confinement.** Outside the forward cone of the failed decodings, the logical value of
every block is that of the ideal circuit. -/
theorem act_eq_logi : ∀ t b, b ∉ cone G (Fail G φ) t → act G ρ₀ l₀ φ t b = logi G l₀ t b
  | 0, _, _ => rfl
  | t + 1, b, hb => by
    rw [mem_cone_succ, not_or, not_exists] at hb
    have hd : dec knillCorr n (recFaultAt G φ t b) = some 0 := not_not.1 hb.1
    have hl : layer (G t).cn (act G ρ₀ l₀ φ t) b = layer (G t).cn (logi G l₀ t) b :=
      layer_congr _ b fun b' hb' => act_eq_logi t b' fun hc => hb.2 b' ⟨hb', hc⟩
    change stepLogi ((G t).C b) (ρ₀ t b) (layer (G t).cn (act G ρ₀ l₀ φ t) b)
      (dec knillCorr n (recFaultAt G φ t b)) = (G t).C b (layer (G t).cn (logi G l₀ t) b)
    rw [hd, hl]
    simp [stepLogi]

end Circuit

/-! ### The delivered block of the next level -/

section Deliver

variable {k : ℕ}

theorem glue_add {n : ℕ} (f g : Lev n → Symp (Pos n) F2) : glue (f + g) = glue f + glue g := by
  funext s
  rcases s with π | π <;> rfl

/-- **Harmless sub-blocks glue to a harmless block.** -/
theorem harmless_glue {n : ℕ} {f : Lev n → Symp (Pos n) F2} (hf : ∀ j, Harmless n (f j)) :
    Harmless (n + 1) (glue f) := by
  have hl : lift n (glue f) = 0 := by
    have h : (fun j => L n (res j (glue f))) = fun _ => 0 :=
      funext fun j => by rw [res_glue, (hf j).2]
    rw [lift_apply, h]
    funext s
    rcases s with ⟨j, a⟩ | ⟨j, a⟩ <;> rfl
  refine ⟨mem_N_succ.2 ⟨fun j => by rw [res_glue]; exact (hf j).1, by rw [hl]; exact zero_mem _⟩,
    ?_⟩
  rw [L_succ, hl]
  exact map_zero _

theorem harmless_zero (n : ℕ) : Harmless n 0 := ⟨zero_mem _, map_zero _⟩

/-- A frame below a damaged or flagged block is covered. -/
theorem cov_of_root : ∀ (n : ℕ) {D : Finset (Node n)} (u : Symp (Pos n) F2), root n ∈ D →
    Cov n D u
  | 0, _, _, h => Or.inr h
  | _ + 1, _, _, h => Or.inl h

/-- The support of a glued frame. -/
theorem mem_support_glue {n : ℕ} {f : Lev n → Symp (Pos n) F2} {π : Pos (n + 1)}
    (h : π ∈ Symp.support (glue f)) : tail π ∈ Symp.support (f (head π)) := by
  rw [Symp.mem_support] at h ⊢
  exact h

variable {n : ℕ} (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (G : ℕ → Gate k n)
  (ρ₀ : ℕ → Fin k → Symp (Pos n) F2) (l₀ : Fin k → Symp (Pos n) F2) (φ : Faults k n)
  (σ : Lev n → Fin k) (T : ℕ)

/-- **The delivered level-`(n + 1)` block**: the level-`n` blocks `σ j` at the end of the run,
as the sub-blocks of a level-`(n + 1)` block. -/
noncomputable def delivered : Symp (Pos (n + 1)) F2 :=
  glue fun j => frames rep G ρ₀ l₀ φ T (σ j)

/-- The output errors of the last step on the delivered block. -/
def deliveredErr : Symp (Pos (n + 1)) F2 := glue fun j => errAt φ T (σ j)

open scoped Classical in
/-- **The flagged sub-blocks** of the delivered block: those in the cone of a flagged decoding;
they are known from the observed flags. -/
noncomputable def flagSet : Finset (Node (n + 1)) :=
  (univ.filter fun j => σ j ∈ cone G (Flagged G φ) T).image fun j => child j (root n)

open scoped Classical in
/-- **The damaged nodes** of the delivered block: the sub-blocks in the cone of a wrong decoding
and the qubits of the output errors of the last step. -/
noncomputable def dmgSet : Finset (Node (n + 1)) :=
  (univ.filter fun j => σ j ∈ cone G (Wrong G φ) T).image (fun j => child j (root n)) ∪
    (Symp.support (deliveredErr φ σ T)).image (leaf (n + 1))

/-- **The delivered block.** If the run starts from harmless frames (its ideal circuit prepares
the block), the delivered level-`(n + 1)` block is a harmless frame plus a frame covered by its
flagged sub-blocks and its damaged nodes, whatever the faults. -/
theorem delivered_eq (hrep : IsRep rep) (hρ : ∀ t b, ρ₀ t b ∈ N n) (hl₀ : ∀ b, Harmless n (l₀ b)) :
    ∃ h v, Harmless (n + 1) h ∧ Cov (n + 1) (flagSet G φ σ T ∪ dmgSet G φ σ T) v ∧
      delivered rep G ρ₀ l₀ φ σ T = h + v := by
  classical
  obtain ⟨l, hl, he⟩ := frames_eq_act G ρ₀ l₀ φ hrep hρ (fun b => (hl₀ b).1) T
  have hlogi := logi_eq_zero G l₀ (fun b => (hl₀ b).2) T
  set C := cone G (Fail G φ) T
  set l' : Lev n → Symp (Pos n) F2 := fun j => if σ j ∈ C then 0 else l (σ j)
  set l'' : Lev n → Symp (Pos n) F2 := fun j => if σ j ∈ C then l (σ j) else 0
  refine ⟨glue l', glue l'' + deliveredErr φ σ T, harmless_glue fun j => ?_, ?_, ?_⟩
  · by_cases hj : σ j ∈ C
    · simp only [l', hj, ↓reduceIte]; exact harmless_zero n
    · simp only [l', hj, ↓reduceIte]
      refine ⟨(hl (σ j)).1, ?_⟩
      rw [(hl (σ j)).2, act_eq_logi G ρ₀ l₀ φ T (σ j) hj, hlogi, Pi.zero_apply]
  · have h1 : Cov (n + 1) (flagSet G φ σ T ∪ dmgSet G φ σ T) (glue l'') := by
      refine Or.inr fun j => ?_
      rw [res_glue]
      by_cases hj : σ j ∈ C
      · refine cov_of_root n _ (mem_nsub.2 ?_)
        rcases mem_union.1 (cone_fail_subset G φ T hj) with h | h
        · exact mem_union_left _ (mem_image.2 ⟨j, by simp [h], rfl⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨j, by simp [h], rfl⟩))
      · simp only [l'', hj, ↓reduceIte]
        exact cov_zero n _
    have h2 : Cov (n + 1) (flagSet G φ σ T ∪ dmgSet G φ σ T) (deliveredErr φ σ T) :=
      Cov.mono (fun β hβ => mem_union_right _ (mem_union_right _ hβ))
        (cov_support (n + 1) _)
    simpa only [union_self] using Cov.add h1 h2
  · have hsplit : (fun j => frames rep G ρ₀ l₀ φ T (σ j)) =
        l' + l'' + fun j => errAt φ T (σ j) := by
      funext j
      simp only [he, Pi.add_apply, l', l'']
      split_ifs <;> simp
    rw [delivered, hsplit, glue_add, glue_add, deliveredErr, add_assoc]

/-- **Knill's flagged decoding of the delivered block** fails only through witness sets of marks
of its flagged sub-blocks (for any flag set `E` containing them) and its damaged nodes. -/
theorem decF_delivered_wit (hrep : IsRep rep) (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hl₀ : ∀ b, Harmless n (l₀ b)) {E : Finset (Node (n + 1))} (hE : flagSet G φ σ T ⊆ E)
    (hfail : decF knillCorr (n + 1) E (delivered rep G ρ₀ l₀ φ σ T) ≠ some 0) :
    ∃ W ∈ (witF (n + 1)).1, ∀ μ ∈ W, Holds E (dmgSet G φ σ T) μ := by
  obtain ⟨h, v, hh, hv, heq⟩ := delivered_eq rep G ρ₀ l₀ φ σ T hrep hρ hl₀
  rw [heq, decF_add_harmless knillCorr E hh] at hfail
  exact (decF_wit (n + 1) E _ v (Cov.mono (union_subset_union hE subset_rfl) hv)).1 hfail

end Deliver

/-! ### The rates of the marks -/

section Prob

/-- The union bound over one finite family of events. -/
theorem sum_filter_le_sum_of_exists {Ω I : Type*} [Fintype Ω] [Fintype I] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (A : Ω → Prop) [DecidablePred A] (E : I → Ω → Prop)
    [∀ i, DecidablePred (E i)] (h : ∀ ω, A ω → ∃ i, E i ω) :
    ∑ ω with A ω, w ω ≤ ∑ i, ∑ ω with E i ω, w ω := by
  classical
  calc ∑ ω with A ω, w ω ≤ ∑ ω ∈ univ.biUnion fun i => univ.filter (E i), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw ω
        obtain ⟨i, hi⟩ := h ω (mem_filter.1 hω).2
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    _ ≤ _ := sum_biUnion_le_sum_of_nonneg _ _ _ hw

/-- **A decoding is wrong rarely**: if a frame `F Ψ` is supported on the positions whose window
meets the fault path, Knill's decoding of it is wrong with probability at most `(eb P n).2`. -/
theorem prob_dec_wrong_le {n : ℕ} {Ev : Type*} [Fintype Ev] [DecidableEq Ev]
    {w : Finset Ev → ℝ} {π : Ev → ℝ} (hw : IsLocalStochastic w π)
    (win : Pos n → Finset Ev) (hdisj : ∀ e x y, e ∈ win x → e ∈ win y → x = y) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ∀ x, ∑ e ∈ win x, π e ≤ P) (F : Finset Ev → Symp (Pos n) F2)
    (hF : ∀ Ψ x, x ∈ Symp.support (F Ψ) → ∃ e ∈ Ψ, e ∈ win x) :
    ∑ Ψ with dec knillCorr n (F Ψ) ≠ none ∧ dec knillCorr n (F Ψ) ≠ some 0, w Ψ ≤
      (eb P n).2 := by
  refine (prob_le_of_win hw win hdisj hP0 hP (wit n).2 _ fun Ψ hΨ => ?_).trans ?_
  · obtain ⟨W, hW, hWs⟩ := (dec_knill_wit n (F Ψ)).2 hΨ.1 hΨ.2
    exact ⟨W, hW, fun x hx => hF Ψ x (hWs hx)⟩
  · simpa [prod_const] using (sum_wit_le hP0 n).2

variable {k n T : ℕ} (G : ℕ → Gate k n) {w : Finset (Loc k n T) → ℝ} {p : Loc k n T → ℝ}
  {q : ℝ}

theorem sum_le_of_card_le (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q) {c : ℕ} (s : Finset (Loc k n T))
    (hs : #s ≤ c) : ∑ l ∈ s, p l ≤ c * q :=
  (sum_le_card_nsmul _ _ q fun l _ => hq l).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hq0)

open scoped Classical in
/-- **A record decoding fails rarely**, without post-selection. -/
theorem prob_fail_at_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (Loc k n T) → Faults k n} (hreal : PostSelected.IsRealization supp real)
    (t : Fin T) (b : Fin k) :
    ∑ Ψ with Fail G (real Ψ) t b, w Ψ ≤ (eb (9 * q) n).1 :=
  le_of_eq_of_le (sum_congr (by ext Ψ; rw [mem_filter, mem_filter]; rfl) fun _ _ => rfl)
  (prob_dec_ne_le hw (win G t b) (fun _ _ _ hx hy => (posOf_of_mem_win G hx).symm.trans
      (posOf_of_mem_win G hy)) (by positivity)
    (fun x => by simpa using sum_le_of_card_le hq hq0 _ (card_win_le G t b x))
    (fun Ψ => recFaultAt G (real Ψ) t b) fun Ψ _ hx => by
      obtain ⟨l, hl, hl'⟩ := support_recFaultAt G t b hx
      exact ⟨l, hreal Ψ hl, hl'⟩)

open scoped Classical in
/-- **A record decoding is wrong rarely**, without post-selection. -/
theorem prob_wrong_at_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (Loc k n T) → Faults k n} (hreal : PostSelected.IsRealization supp real)
    (t : Fin T) (b : Fin k) :
    ∑ Ψ with Wrong G (real Ψ) t b, w Ψ ≤ (eb (9 * q) n).2 :=
  le_of_eq_of_le (sum_congr (by ext Ψ; rw [mem_filter, mem_filter]; rfl) fun _ _ => rfl)
  (prob_dec_wrong_le hw (win G t b) (fun _ _ _ hx hy => (posOf_of_mem_win G hx).symm.trans
      (posOf_of_mem_win G hy)) (by positivity)
    (fun x => by simpa using sum_le_of_card_le hq hq0 _ (card_win_le G t b x))
    (fun Ψ => recFaultAt G (real Ψ) t b) fun Ψ _ hx => by
      obtain ⟨l, hl, hl'⟩ := support_recFaultAt G t b hx
      exact ⟨l, hreal Ψ hl, hl'⟩)

open scoped Classical in
/-- The probability of a cone, from the probabilities of its events. -/
theorem prob_cone_le (hw : IsLocalStochastic w p) {real : Finset (Loc k n T) → Faults k n}
    (P : Faults k n → ℕ → Fin k → Prop) {ε : ℝ}
    (hP : ∀ (t : Fin T) (b : Fin k), ∑ Ψ with P (real Ψ) t b, w Ψ ≤ ε) (b : Fin k) :
    ∑ Ψ with b ∈ cone G (P (real Ψ)) T, w Ψ ≤ T * k * ε := by
  refine (sum_filter_le_sum_of_exists hw.nonneg _
    (fun (tb : Fin T × Fin k) Ψ => P (real Ψ) tb.1 tb.2) fun Ψ hΨ => ?_).trans ?_
  · obtain ⟨s, hs, b', h⟩ := exists_of_mem_cone G hΨ
    exact ⟨(⟨s, hs⟩, b'), h⟩
  · rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun t _ => sum_le_sum fun b _ => hP t b).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

open scoped Classical in
/-- **The rate of a flagged-or-damaged sub-block of the delivered block**: the block `b` is in
the cone of a failed decoding with probability at most `T k (eb (9 q) n).1`. -/
theorem prob_failCone_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (Loc k n T) → Faults k n} (hreal : PostSelected.IsRealization supp real)
    (b : Fin k) :
    ∑ Ψ with b ∈ cone G (Fail G (real Ψ)) T, w Ψ ≤ T * k * (eb (9 * q) n).1 :=
  prob_cone_le G hw (fun φ => Fail G φ) (prob_fail_at_le G hw hq hq0 hreal) b

open scoped Classical in
/-- **The rate of a flagged sub-block.** -/
theorem prob_flagCone_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (Loc k n T) → Faults k n} (hreal : PostSelected.IsRealization supp real)
    (b : Fin k) :
    ∑ Ψ with b ∈ cone G (Flagged G (real Ψ)) T, w Ψ ≤ T * k * (eb (9 * q) n).1 :=
  (sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => mem_filter.2 ⟨mem_univ _,
    cone_mono G (fun t b (h : Flagged G (real Ψ) t b) => flagged_fail G (real Ψ) h) T
      (mem_filter.1 hΨ).2⟩) fun Ψ _ _ => hw.nonneg Ψ).trans
    (prob_failCone_le G hw hq hq0 hreal b)

open scoped Classical in
/-- **The rate of a damaged (wrong) sub-block**: the block `b` is in the cone of a wrong decoding
with probability at most `T k (eb (9 q) n).2`. -/
theorem prob_wrongCone_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    {real : Finset (Loc k n T) → Faults k n} (hreal : PostSelected.IsRealization supp real)
    (b : Fin k) :
    ∑ Ψ with b ∈ cone G (Wrong G (real Ψ)) T, w Ψ ≤ T * k * (eb (9 * q) n).2 :=
  prob_cone_le G hw (fun φ => Wrong G φ) (prob_wrong_at_le G hw hq hq0 hreal) b

theorem block_of_mem_prevLocs {t : ℕ} {b' : Fin k} {x : Pos n} {l : Loc k n T}
    (hl : l ∈ prevLocs t b' x) : ∃ s, l = .inl (b', x, s) := by
  unfold prevLocs at hl
  split_ifs at hl
  · exact ⟨_, mem_singleton.1 hl⟩
  · rcases mem_insert.1 hl with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, mem_singleton.1 h⟩
  · simp at hl

open scoped Classical in
/-- **The output errors of the delivered block are local stochastic**: for distinct sub-blocks
`σ`, a set `S` of qubits of the delivered level-`(n + 1)` block all carry output errors with
probability at most `(2 q) ^ #S`. The delivered block is the input model of the next level:
ideal up to Pauli errors. -/
theorem prob_support_deliveredErr_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q)
    (hq0 : 0 ≤ q) {real : Finset (Loc k n T) → Faults k n}
    (hreal : PostSelected.IsRealization supp real) {σ : Lev n → Fin k}
    (hσ : Function.Injective σ) (S : Finset (Pos (n + 1))) :
    ∑ Ψ with S ⊆ Symp.support (deliveredErr (real Ψ) σ T), w Ψ ≤ (2 * q) ^ #S := by
  have h := prob_le_of_win (P := 2 * q) hw
    (fun π : Pos (n + 1) => prevLocs (T := T) T (σ (head π)) (tail π))
    (fun e x y hx hy => by
      obtain ⟨s, rfl⟩ := block_of_mem_prevLocs hx
      obtain ⟨s', hs'⟩ := block_of_mem_prevLocs hy
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hs'
      have h1 := hσ hs'.1
      exact Prod.ext h1 hs'.2.1)
    (by positivity)
    (fun x => by simpa using sum_le_of_card_le hq hq0 _ (card_prevLocs_le (T := T) _ _ _)) {S}
    (fun Ψ => S ⊆ Symp.support (deliveredErr (real Ψ) σ T)) fun Ψ hΨ =>
      ⟨S, mem_singleton_self _, fun x hx => by
        have hx' : tail x ∈ Symp.support (errAt (real Ψ) T (σ (head x))) :=
          mem_support_glue (f := fun j => errAt (real Ψ) T (σ j)) (hΨ hx)
        obtain ⟨l, hl, hl'⟩ := support_errAt (T := T) le_rfl hx'
        exact ⟨l, hreal Ψ hl, hl'⟩⟩
  rwa [sum_singleton] at h

end Prob

/-! ### The hypotheses are satisfiable -/

/-- **The fault-free run delivers the ideal block up to a harmless frame**: no flags, no
damage. -/
theorem delivered_instance {k n : ℕ} (G : ℕ → Gate k n) (σ : Lev n → Fin k) (T : ℕ) :
    flagSet G (zeroFaults k n) σ T = ∅ ∧ dmgSet G (zeroFaults k n) σ T = ∅ ∧
      ∃ rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2, IsRep rep ∧
        ∃ h v, Harmless (n + 1) h ∧ Cov (n + 1) ∅ v ∧
          delivered rep G (fun _ _ => 0) 0 (zeroFaults k n) σ T = h + v := by
  have herr : ∀ t, errAt (zeroFaults k n) t = 0 := by
    intro t
    rcases t with _ | t
    · rfl
    · change (0 : Fin k → Symp (Pos n) F2) + 0 = 0
      rw [add_zero]
  have hinj : ∀ (cn : Option (Fin k × Fin k)),
      inj cn ((0, 0) : Symp (Pos n) F2 × Symp (Pos n) F2) = 0 := by
    intro cn
    rcases cn with _ | ⟨c, d⟩
    · rfl
    · funext b
      simp only [inj, Pi.zero_apply]
      split_ifs <;> rfl
  have hflip : bellFlip (⟨0, 0, 0, 0⟩ : BellFaults (Pos n)) = 0 := by
    funext s
    rcases s with x | x <;> rfl
  have hd : ∀ t b, dec knillCorr n (recFaultAt G (zeroFaults k n) t b) = some 0 := by
    intro t b
    have : recFaultAt G (zeroFaults k n) t b = 0 := by
      change pre G (zeroFaults k n) t (errAt (zeroFaults k n) t) b + 0 +
        bellFlip ⟨0, 0, 0, 0⟩ = 0
      rw [hflip, herr, pre, layer_zero]
      change (0 + inj (G t).cn ((0, 0) : Symp (Pos n) F2 × Symp (Pos n) F2)) b + 0 + 0 = 0
      rw [hinj]
      simp
    rw [this, dec_zero_frame]
  have hF : ∀ t, cone G (Flagged G (zeroFaults k n)) t = ∅ := fun t =>
    eq_empty_of_forall_notMem fun b hb => by
      obtain ⟨s, -, b', h⟩ := exists_of_mem_cone G hb
      exact absurd (h.symm.trans (hd s b')) (by simp)
  have hW : ∀ t, cone G (Wrong G (zeroFaults k n)) t = ∅ := fun t =>
    eq_empty_of_forall_notMem fun b hb => by
      obtain ⟨s, -, b', h⟩ := exists_of_mem_cone G hb
      exact h.2 (hd s b')
  have hE : deliveredErr (zeroFaults k n) σ T = 0 := by
    funext s
    rcases T with _ | T <;> rcases s with π | π <;> rfl
  have h1 : flagSet G (zeroFaults k n) σ T = ∅ := by simp [flagSet, hF]
  have h2 : dmgSet G (zeroFaults k n) σ T = ∅ := by simp [dmgSet, hW, hE]
  obtain ⟨rep, hrep⟩ := exists_rep n
  refine ⟨h1, h2, rep, hrep, ?_⟩
  have := delivered_eq rep G (fun _ _ => 0) 0 (zeroFaults k n) σ T hrep (fun _ _ => zero_mem _)
    fun _ => harmless_zero n
  rwa [h1, h2, union_self] at this

end KnillConcat
