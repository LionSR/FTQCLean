/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Correction
import Mathlib.Data.List.ReduceOption

/-!
# Compiling logical circuits into teleported gates

A circuit of Hadamard, `T`, `T†` and controlled-NOT gates on logical qubits, in several blocks of a
CSS code, becomes a computation by teleported gates. Each gate takes two steps on at most two
blocks: the encoded gate, and one of two possible corrections.

## Main statements

* `MagicRealize.actOf`: the active blocks of a step. `MagicRealize.core`: the logical gates of a
  step.
* `MagicRealize.IsEncoder.exists_step`: the words of a step.
* `MagicRealize.IsEncoder.exists_compiled`: the words of all steps are the gates and corrections of
  a `ConstantOverheadProtocol.Compiled`, and the final state is the encoded state after the circuit.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 6 and 7.
-/

open Finset Matrix STower ConstantOverheadTeleport ConstantOverheadProtocol

namespace MagicRealize

section Sites

variable {A B : Type} [DecidableEq A]

/-- The qubits of a gate. -/
def RGate.sites : RGate A → Finset A
  | .had a => {a}
  | RGate.t a => {a}
  | .tdg a => {a}
  | .cx c u _ => {c, u}

theorem RGate.card_sites_le (g : RGate A) : #g.sites ≤ 2 := by
  cases g with
  | cx c u h => exact card_le_two
  | _ => exact (card_singleton _).le.trans one_le_two

theorem sites_fixW {g g' : RGate A} (h : g' ∈ fixW g) : g'.sites = g.sites := by
  cases g <;> simp_all [fixW, RGate.sites]

/-- A gate whose qubits have the property `p`, on the qubits with `p`. -/
theorem RGate.exists_map_eq {p : A → Prop} (g : RGate A) (h : ∀ a ∈ g.sites, p a) :
    ∃ g' : RGate {a // p a}, g'.map (Function.Embedding.subtype p) = g := by
  cases g with
  | had a => exact ⟨.had ⟨a, h a (mem_singleton_self a)⟩, rfl⟩
  | t a => exact ⟨.t ⟨a, h a (mem_singleton_self a)⟩, rfl⟩
  | tdg a => exact ⟨.tdg ⟨a, h a (mem_singleton_self a)⟩, rfl⟩
  | cx c u h' => exact ⟨.cx ⟨c, h c (mem_insert_self _ _)⟩
      ⟨u, h u (mem_insert_of_mem (mem_singleton_self _))⟩ fun e => h' (congrArg Subtype.val e), rfl⟩

theorem exists_map_eq {p : A → Prop} : ∀ G : List (RGate A), (∀ g ∈ G, ∀ a ∈ g.sites, p a) →
    ∃ G' : List (RGate {a // p a}), G'.map (RGate.map (Function.Embedding.subtype p)) = G
  | [], _ => ⟨[], rfl⟩
  | g :: G, h => by
    obtain ⟨g', h1⟩ := g.exists_map_eq (h g List.mem_cons_self)
    obtain ⟨G', h2⟩ := exists_map_eq G fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact ⟨g' :: G', by rw [List.map_cons, h1, h2]⟩

end Sites

section Compile

variable {β Q κ : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- The gates of the `j`-th layer of the logical circuit: one gate, or none, as after the end. -/
def seg (L : List (Option (RGate (Fin n)))) (j : ℕ) : List (RGate (Fin n)) := L[j]?.join.toList

/-- The logical gates of the step `t`. In an even step it is the gate of the circuit, in an odd step
its correction (`i = 1`) or nothing. -/
def core (L : List (Option (RGate (Fin n)))) (t : ℕ) (i : Fin 2) : List (RGate (Fin n)) :=
  if t % 2 = 0 then seg L (t / 2) else if i = 0 then [] else (seg L (t / 2)).flatMap fixW

/-- The blocks of the step `t`: those of the gate. -/
def actOf (s : Fin n → β × κ) (L : List (Option (RGate (Fin n)))) (t : ℕ) (b : β) : Prop :=
  ∃ g ∈ seg L (t / 2), ∃ a ∈ g.sites, (s a).1 = b

omit [DecidableEq β] in
theorem card_actOf_le (s : Fin n → β × κ) (L : List (Option (RGate (Fin n)))) (t : ℕ)
    [DecidablePred (actOf s L t)] : #(univ.filter (actOf s L t)) ≤ 2 := by
  classical
  rcases h : L[t / 2]?.join with - | g
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ => ?_)]
    · exact Nat.zero_le _
    · rintro ⟨g, hg, -⟩
      rw [seg, h] at hg
      exact absurd hg List.not_mem_nil
  · refine (card_le_card (t := g.sites.image fun a => (s a).1) fun b hb => ?_).trans
      (card_image_le.trans g.card_sites_le)
    obtain ⟨g', hg', a, ha, rfl⟩ := (mem_filter.1 hb).2
    rw [seg, h, Option.toList_some, List.mem_singleton] at hg'
    subst hg'
    exact mem_image_of_mem _ ha

omit [Fintype β] [DecidableEq β] in
theorem not_actOf (s : Fin n → β × κ) (L : List (Option (RGate (Fin n)))) {t : ℕ}
    (h : L.length ≤ t / 2) (b : β) : ¬ actOf s L t b := by
  rintro ⟨g, hg, -⟩
  rw [seg, List.getElem?_eq_none h, Option.join_none] at hg
  exact absurd hg List.not_mem_nil

omit [Fintype β] [DecidableEq β] in
theorem mem_core {s : Fin n → β × κ} {L : List (Option (RGate (Fin n)))} {t : ℕ} {i : Fin 2}
    {g : RGate (Fin n)} (hg : g ∈ core L t i) {a : Fin n} (ha : a ∈ g.sites) :
    actOf s L t (s a).1 := by
  rw [core] at hg
  split_ifs at hg with h1 h2
  · exact ⟨g, hg, a, ha, rfl⟩
  · exact absurd hg List.not_mem_nil
  · obtain ⟨g', hg', h⟩ := List.mem_flatMap.1 hg
    exact ⟨g', hg', a, sites_fixW h ▸ ha, rfl⟩

/-- The physical qubit that carries the logical qubit `a` before the encoder. -/
def site (s : Fin n ↪ β × κ) (l : κ → Q) (hl : Function.Injective l) : Fin n ↪ β × Q :=
  ⟨fun a => ((s a).1, l (s a).2), fun _ _ h => s.injective (Prod.ext (Prod.ext_iff.1 h).1
    (hl (Prod.ext_iff.1 h).2))⟩

omit [Fintype Q] [DecidableEq Q] in
theorem length_encAll {β' : Type} [Fintype β'] (W : List (RGate Q)) :
    (encAll (β := β') W).length = Fintype.card β' * W.length := by
  rw [encAll, encW, List.length_flatMap]
  simp

theorem length_core_le (L : List (Option (RGate (Fin n)))) (t : ℕ) (i : Fin 2) :
    (core L t i).length ≤ 2 := by
  have h : (seg L (t / 2)).length ≤ 1 := by
    rw [seg]
    cases L[t / 2]?.join <;> simp
  rw [core]
  split_ifs
  · omega
  · exact Nat.zero_le _
  · rw [seg]
    rcases L[t / 2]?.join with - | g
    · exact Nat.zero_le _
    · cases g <;> simp [fixW]

variable {C : CSSCode Q} {W : List (RGate Q)} {l : κ → Q} {g : κ → Q → F2}

/-- **The words of the steps.** The word of step `t` acts on the active blocks, preserves the code,
and is the encoded version of the logical gates `core L t i`. -/
theorem IsEncoder.exists_step (hE : IsEncoder C W l g) (s : Fin n ↪ β × κ)
    (L : List (Option (RGate (Fin n)))) (t : ℕ) (i : Fin 2) [DecidablePred (actOf s L t)] :
    ∃ G : List (RGate ({b // actOf s L t b} × Q)),
      G.length ≤ 2 * (2 * W.length) + 2 ∧
      (∀ χ ∈ (blockCSS {b // actOf s L t b} C).toStabCode.codeSpace,
        wordMat G *ᵥ χ ∈ (blockCSS {b // actOf s L t b} C).toStabCode.codeSpace) ∧
      liftMat (actE Q (actOf s L t)) (wordMat G) * wordMat (encAll W) =
        wordMat (encAll W) * wordMat ((core L t i).map (RGate.map (site s l hE.inj))) := by
  obtain ⟨G', hG'⟩ := exists_map_eq (p := fun a => actOf s L t (s a).1) (core L t i)
    fun g hg a ha => mem_core hg ha
  let j : {a // actOf s L t (s a).1} ↪ {b // actOf s L t b} × Q :=
    ⟨fun a => (⟨(s a).1, a.property⟩, l (s a).2), fun a a' h => by
      refine Subtype.ext ((site s l hE.inj).injective ?_)
      exact Prod.ext (congrArg Subtype.val (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2⟩
  refine ⟨encoded W (G'.map (RGate.map j)), ?_, fun χ hχ => ?_, ?_⟩
  · have h1 : Fintype.card {b // actOf s L t b} ≤ 2 := by
      rw [Fintype.card_subtype]
      exact card_actOf_le s L t
    have h2 := length_core_le L t i
    rw [← hG', List.length_map] at h2
    rw [encoded, List.length_append, List.length_append, length_invWord, length_encAll,
      List.length_map]
    have h3 := Nat.mul_le_mul_right W.length h1
    omega
  · exact hE.encoded_mem j (fun a => ⟨_, _, rfl⟩) G' hχ
  · rw [liftMat_encoded_mul, List.map_map, ← hG', List.map_map]
    congr 2
    exact List.map_congr_left fun g _ => (RGate.map_map _ _ g).trans
      (RGate.map_map (Function.Embedding.subtype _) (site s l hE.inj) g).symm

end Compile

section Cliff

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem IsCliff.inv {M N : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsCliff M) (h : N * M = 1) :
    IsCliff N := by
  have h' : M * N = 1 := mul_eq_one_comm.1 h
  refine ⟨fun P => ?_, fun P => ?_⟩
  · obtain ⟨P', e⟩ := hM.2 P
    refine ⟨P', ?_⟩
    calc N * Pauli.toMatrix P = N * (Pauli.toMatrix P * M) * N := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h', Matrix.mul_one]
      _ = _ := by rw [e, ← Matrix.mul_assoc, h, Matrix.one_mul]
  · obtain ⟨P', e⟩ := hM.1 P
    refine ⟨P', ?_⟩
    calc Pauli.toMatrix P * N = N * (M * Pauli.toMatrix P) * N := by
          rw [← Matrix.mul_assoc, h, Matrix.one_mul]
      _ = _ := by rw [e, Matrix.mul_assoc, Matrix.mul_assoc, h', Matrix.mul_one]

theorem exists_pauliOn (P : Pauli Q) : ∃ (f : Symp Q F2) (c : ℂ), ‖c‖ = 1 ∧
    ∀ Ψ, Pauli.toMatrix P *ᵥ Ψ = c • pauliOn f Ψ := by
  obtain ⟨c, hc, h⟩ := exists_unit_of_toSymp_eq (P := (GenPauli.ofSymp P.toSymp : Pauli Q)) (R :=
    P)
    (by simp)
  exact ⟨P.toSymp, c, hc, fun Ψ => by rw [h, Matrix.smul_mulVec, pauliOn]⟩

/-- An identity of operators with Pauli operators, on states. -/
theorem exists_of_mul_eq {M N : Matrix (Q → F2) (Q → F2) ℂ} {f : Symp Q F2} {P' : Pauli Q}
    (h : M * Pauli.toMatrix (GenPauli.ofSymp f) = Pauli.toMatrix P' * N) :
    ∃ (f' : Symp Q F2) (c : ℂ), ‖c‖ = 1 ∧ ∀ Ψ, M *ᵥ pauliOn f Ψ = c • pauliOn f' (N *ᵥ Ψ) := by
  obtain ⟨f', c, hc, h'⟩ := exists_pauliOn P'
  exact ⟨f', c, hc, fun Ψ => by
    rw [pauliOn, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, h']⟩

theorem isCliff_core {n : ℕ} (j : Fin n ↪ Q) (L : List (Option (RGate (Fin n)))) (t : ℕ)
    (i : Fin 2) : IsCliff (wordMat ((core L (2 * t + 1) i).map (RGate.map j))) := by
  rw [core, ite_eq_right (by omega)]
  split_ifs
  · rw [List.map_nil, wordMat_nil]; exact .one
  · rw [seg]
    rcases L[(2 * t + 1) / 2]?.join with - | g
    · simpa [wordMat_nil] using IsCliff.one (Q := Q)
    · have h := isCliff_fixW (g.map j)
      have e : fixW (g.map j) = (fixW g).map (RGate.map j) := by cases g <;> rfl
      rw [e] at h
      simpa using h

theorem exists_core_correction {n : ℕ} (j : Fin n ↪ Q) (L : List (Option (RGate (Fin n)))) (t : ℕ)
    (P : Pauli Q) : ∃ (i : Fin 2) (P' : Pauli Q),
      wordMat ((core L (2 * t + 1) i).map (RGate.map j)) *
        wordMat ((core L (2 * t) 0).map (RGate.map j)) * Pauli.toMatrix P =
          Pauli.toMatrix P' * wordMat ((core L (2 * t) 0).map (RGate.map j)) := by
  simp only [core, show (2 * t) % 2 = 0 by omega, show ¬ (2 * t + 1) % 2 = 0 by omega,
    show 2 * t / 2 = t by omega, show (2 * t + 1) / 2 = t by omega,
    seg, ↓reduceIte]
  rcases L[t]?.join with - | g
  · exact ⟨0, P, by simp [wordMat_nil]⟩
  · obtain ⟨i, P', h⟩ := exists_correction (g.map j) P
    have e : fixW (g.map j) = (fixW g).map (RGate.map j) := by cases g <;> rfl
    refine ⟨i, P', ?_⟩
    rw [e] at h
    simpa [wordMat_cons, wordMat_nil, apply_ite (List.map (RGate.map j))] using h

end Cliff

section Compile

variable {β Q κ : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] {n : ℕ}
  {C : CSSCode Q} {V : List (Gate Q)} {l : κ → Q} {g : κ → Q → F2}

/-- **Every circuit of Hadamard, `T`, `T†` and controlled-NOT gates on encoded qubits compiles**
into teleported gates with corrections: two steps for a gate, with two possible words in a step. A
layer `none` of the circuit has no gate and also takes two steps. -/
theorem IsEncoder.exists_compiled (hE : IsEncoder C (V.flatMap ofGate) l g) (s : Fin n ↪ β × κ)
    (L : List (Option (RGate (Fin n)))) [∀ t, DecidablePred (actOf s L t)] :
    ∃ G : ∀ t, Fin 2 → List (RGate ({b // actOf s L t b} × Q)),
      (∀ t i, (G t i).length ≤ 4 * (V.flatMap ofGate).length + 2) ∧
      (∀ t i, ∀ χ ∈ (blockCSS {b // actOf s L t b} C).toStabCode.codeSpace,
        wordMat (G t i) *ᵥ χ ∈ (blockCSS {b // actOf s L t b} C).toStabCode.codeSpace) ∧
      ∃ R : Compiled (Q := Q) (actOf s L) 2, (∀ j, R.U j = wordMat (G (2 * j) 0)) ∧
        (∀ j i, R.W j i = wordMat (G (2 * j + 1) i)) ∧
        (∀ t i, liftMat (actE Q (actOf s L t)) (wordMat (G t i)) *
            wordMat (encAll (V.flatMap ofGate)) = wordMat (encAll (V.flatMap ofGate)) *
              wordMat ((core L t i).map (RGate.map (site s l hE.inj)))) ∧
        ∀ N, L.length ≤ N →
          R.target (wordMat (encAll (V.flatMap ofGate)) *ᵥ Pi.single 0 1) N =
            wordMat (encAll (V.flatMap ofGate)) *ᵥ
              (wordMat (L.reduceOption.map (RGate.map (site s l hE.inj))) *ᵥ Pi.single 0 1) := by
  choose G hG1 hG2 hG3 using fun t i => hE.exists_step s L t i
  set E := wordMat (encAll (β := β) (V.flatMap ofGate)) with hEdef
  set K : ℕ → Fin 2 → Matrix (β × Q → F2) (β × Q → F2) ℂ := fun t i =>
    wordMat ((core L t i).map (RGate.map (site s l hE.inj))) with hK
  set E' := wordMat (invWord (encAll (β := β) (V.flatMap ofGate))) with hE'def
  have h1 : E' * E = 1 := wordMat_invWord_mul _
  have h1' : E * E' = 1 := wordMat_mul_invWord _
  have hEc : IsCliff E := isCliff_encAll V
  have hEc' : IsCliff E' := hEc.inv h1
  have hX : ∀ t i, liftMat (actE Q (actOf s L t)) (wordMat (G t i)) = E * K t i * E' :=
    fun t i => by rw [← hG3 t i, Matrix.mul_assoc, h1', Matrix.mul_one]
  have hop : ∀ t i Ψ, blockOp (actOf s L) t (wordMat (G t i)) Ψ = (E * K t i * E') *ᵥ Ψ :=
    fun t i Ψ => by rw [blockOp_eq, hX]
  have hcorr : ∀ (j : ℕ) (f : Symp (β × Q) F2), ∃ (i : Fin 2) (f' : Symp (β × Q) F2) (c : ℂ),
      ‖c‖ = 1 ∧ ∀ Ψ, (E * K (2 * j + 1) i * E') *ᵥ ((E * K (2 * j) 0 * E') *ᵥ pauliOn f Ψ) =
        c • pauliOn f' ((E * K (2 * j) 0 * E') *ᵥ Ψ) := fun j f => by
    obtain ⟨P₁, e1⟩ := hEc'.1 (GenPauli.ofSymp f)
    obtain ⟨i, P₂, e2⟩ := exists_core_correction (site s l hE.inj) L j P₁
    obtain ⟨P₃, e3⟩ := hEc.1 P₂
    obtain ⟨f', c, hc, h⟩ := exists_of_mul_eq (f := f) (P' := P₃)
      (M := E * K (2 * j + 1) i * E' * (E * K (2 * j) 0 * E')) (N := E * K (2 * j) 0 * E') (by
        calc _ = E * (K (2 * j + 1) i * (E' * E) * K (2 * j) 0) *
              (E' * Pauli.toMatrix (GenPauli.ofSymp f)) := by simp only [Matrix.mul_assoc]
          _ = E * (K (2 * j + 1) i * K (2 * j) 0 * Pauli.toMatrix P₁) * E' := by
            rw [h1, Matrix.mul_one, e1]; simp only [Matrix.mul_assoc]
          _ = E * Pauli.toMatrix P₂ * (K (2 * j) 0 * E') := by
            rw [e2]; simp only [Matrix.mul_assoc, hK]
          _ = _ := by rw [e3]; simp only [Matrix.mul_assoc])
    exact ⟨i, f', c, hc, fun Ψ => by rw [Matrix.mulVec_mulVec, h]⟩
  have hconj : ∀ (j : ℕ) (i : Fin 2) (f : Symp (β × Q) F2), ∃ (f' : Symp (β × Q) F2) (c : ℂ),
      ‖c‖ = 1 ∧ ∀ Ψ, (E * K (2 * j + 1) i * E') *ᵥ pauliOn f Ψ =
        c • pauliOn f' ((E * K (2 * j + 1) i * E') *ᵥ Ψ) := fun j i f => by
    obtain ⟨P', h⟩ := ((hEc.mul (isCliff_core (site s l hE.inj) L j i)).mul hEc').1
      (GenPauli.ofSymp f)
    exact exists_of_mul_eq h
  choose corr push c hc hcorr using hcorr
  choose conj c' hc' hconj using hconj
  let R : Compiled (Q := Q) (actOf s L) 2 :=
    { U := fun j => wordMat (G (2 * j) 0)
      W := fun j i => wordMat (G (2 * j + 1) i)
      corr := corr
      push := push
      conj := conj
      corr_spec := fun j f => ⟨c j f, hc j f, fun Ψ => by
        rw [hop, hop, hop]; exact hcorr j f Ψ⟩
      conj_spec := fun j i f => ⟨c' j i f, hc' j i f, fun Ψ => by
        rw [hop, hop]; exact hconj j i f Ψ⟩ }
  refine ⟨G, fun t i => (hG1 t i).trans (by omega), hG2, R, fun _ => rfl, fun _ _ => rfl, hG3,
    fun N hN => ?_⟩
  have key : ∀ j, R.target (E *ᵥ Pi.single 0 1) j =
      E *ᵥ (wordMat ((L.take j).reduceOption.map (RGate.map (site s l hE.inj))) *ᵥ
        Pi.single 0 1) := by
    intro j
    induction j with
    | zero =>
      rw [List.take_zero, List.reduceOption_nil, List.map_nil, wordMat_nil, Matrix.one_mulVec]
      rfl
    | succ j ih =>
      refine (hop (2 * j) 0 _).trans ?_
      rw [ih, List.take_add_one, List.reduceOption_append, List.map_append, wordMat_append,
        Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have e : core L (2 * j) 0 = L[j]?.toList.reduceOption := by
        rw [core, ite_eq_left (by omega), seg, show 2 * j / 2 = j by omega]
        rcases L[j]? with - | (- | g) <;> rfl
      simp only [hK, e]
  rw [key, List.take_of_length_le hN]

/-- The encoded state of a circuit is in the code space. -/
theorem IsEncoder.encAll_word_mem {W : List (RGate Q)} (hE : IsEncoder C W l g)
    (s : Fin n ↪ β × κ) (L : List (RGate (Fin n))) :
    wordMat (encAll W) *ᵥ (wordMat (L.map (RGate.map (site s l hE.inj))) *ᵥ Pi.single 0 1) ∈
      (blockCSS β C).toStabCode.codeSpace := by
  refine StabCode.mem_codeSpace.2 fun P hP => ?_
  obtain ⟨w, hw, h⟩ := hE.exists_stab hP
  have h1 : Commute (wordMat (L.map (RGate.map (site s l hE.inj))))
      (Pauli.toMatrix (Pauli.ofZ w)) := by
    rw [wordMat_map]
    exact commute_ofZ_of_disjoint _ _ fun a => hw _ _
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ _ (wordMat _),
    ← h1.eq, ← Matrix.mulVec_mulVec]
  congr 2
  funext y
  rw [Pauli.toMatrix_ofZ_mulVec_apply]
  by_cases hy : y = 0
  · simp [hy]
  · rw [Pi.single_eq_of_ne hy, mul_zero]

theorem vecNormSq_ket0 {W : List (RGate Q)} :
    vecNormSq (wordMat (encAll (β := β) W) *ᵥ Pi.single 0 1) = 1 := by
  rw [vecNormSq_wordMat, vecNormSq_eq_sum_norm_sq, sum_eq_single 0 (fun y _ h => by
    rw [Pi.single_eq_of_ne h, norm_zero, zero_pow two_ne_zero]) fun h => (h (mem_univ _)).elim,
    Pi.single_eq_same, norm_one, one_pow]

/-- A word on some blocks maps a product of states of the blocks to a product. -/
theorem wordMat_encW_prod (W : List (RGate Q)) (φ : (Q → F2) → ℂ) : ∀ (L : List β), L.Nodup →
    ∀ y, (wordMat (encW W L) *ᵥ fun x => ∏ b, φ fun q => x (b, q)) y =
      ∏ b, (if b ∈ L then wordMat W *ᵥ φ else φ) fun q => y (b, q) := by
  suffices h : ∀ (L : List β), L.Nodup → ∀ f : β → (Q → F2) → ℂ, (∀ b ∈ L, f b = φ) → ∀ y,
      (wordMat (encW W L) *ᵥ fun x => ∏ b, f b fun q => x (b, q)) y =
        ∏ b, (if b ∈ L then wordMat W *ᵥ φ else f b) fun q => y (b, q) from
    fun L hL y => h L hL (fun _ => φ) (fun _ _ => rfl) y
  intro L
  induction L with
  | nil =>
    intro _ f _ y
    rw [encW, List.flatMap_nil, wordMat_nil, Matrix.one_mulVec]
    simp
  | cons b L ih =>
    intro hL f hf y
    obtain ⟨hb, hL⟩ := List.nodup_cons.1 hL
    have h1 : (liftMat (blk b) (wordMat W) *ᵥ fun x => ∏ b, f b fun q => x (b, q)) =
        fun x => ∏ b', Function.update f b (wordMat W *ᵥ φ) b' fun q => x (b', q) := by
      funext x
      rw [liftMat_mulVec (blk b).injective, ← mul_prod_erase univ _ (mem_univ b),
        Function.update_self]
      have h2 : ∀ a : Q → F2, (∏ b', f b' fun q => Function.extend (blk b) a x (b', q)) =
          φ a * ∏ b' ∈ univ.erase b, f b' fun q => x (b', q) := fun a => by
        rw [← mul_prod_erase univ _ (mem_univ b), hf b List.mem_cons_self]
        refine congrArg₂ _ (congrArg φ (funext fun q => (blk b).injective.extend_apply a x q))
          (prod_congr rfl fun b' hb' => congrArg _ (funext fun q => ?_))
        exact Function.extend_apply' _ _ _ fun ⟨q', h⟩ =>
          (mem_erase.1 hb').1 (congrArg Prod.fst h).symm
      simp only [h2]
      rw [Matrix.mulVec, dotProduct, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_assoc]
      refine congrArg₂ _ rfl (congrArg _ (prod_congr rfl fun b' hb' => ?_))
      rw [Function.update_of_ne (mem_erase.1 hb').1]
    rw [wordMat_encW_cons, ← Matrix.mulVec_mulVec, h1, ih hL _ fun b' hb' => ?_]
    · refine prod_congr rfl fun b' _ => ?_
      by_cases h : b' = b
      · subst h
        simp [hb]
      · simp [h]
    · have h2 : b' ≠ b := fun h => hb (h ▸ hb')
      rw [Function.update_of_ne h2, hf b' (List.mem_cons_of_mem _ hb')]

/-- **The encoded state of `|0…0⟩` is a product**: every block has the output of the word `W`. -/
theorem encAll_ket0_eq_prod (W : List (RGate Q)) (y : β × Q → F2) :
    (wordMat (encAll W) *ᵥ Pi.single 0 1) y =
      ∏ b, (wordMat W *ᵥ Pi.single 0 1) fun q => y (b, q) := by
  have h : (Pi.single 0 1 : (β × Q → F2) → ℂ) =
      fun x => ∏ b, (Pi.single 0 1 : (Q → F2) → ℂ) fun q => x (b, q) := by
    funext x
    by_cases hx : x = 0
    · subst hx
      simp only [Pi.single_eq_same, Pi.zero_apply]
      exact (prod_eq_one fun b _ => Pi.single_eq_same (M := fun _ : Q → F2 => ℂ) 0 1).symm
    · obtain ⟨⟨b, q⟩, hq⟩ := Function.ne_iff.1 hx
      rw [Pi.single_eq_of_ne hx, prod_eq_zero (mem_univ b)]
      exact Pi.single_eq_of_ne (fun h => hq (congrFun h q)) _
  rw [h, encAll, wordMat_encW_prod W _ _ (nodup_toList _)]
  simp

end Compile

end MagicRealize
