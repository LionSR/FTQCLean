/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program
import FTQCLean.FT.Universal.LinCons
import FTQCLean.FT.Universal.LinFac

/-!
# A parallel schedule of the composite of a consumer with its factories

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.7.2 (distilled
magic states feeding the `T` gates) and Theorem 10.4 (size `O(T polylog (T / ε))`, wait
locations included, Definition 10.1).

The composite `DistillTower.comp A M F` lists one factory per magic qubit and then the
consumer. Here the factory of the magic qubit `r` runs at the steps `o r + θF`, just in time:
it takes `D` steps and its output is the magic qubit `M.ι r`, which the consumer touches only
in the `E` steps from `o r + D`. The factories and the consumer act on their own qubits except
for the magic qubits and read only their own records, so this is a valid schedule; each magic
qubit waits at most `D + E` steps. For a word in time steps the factories have depth `r`,
`D = 245 r`, `E = 3`, and the factory of the gate `i` starts at the step `3 σ i`.

## Main definitions

* `FProg.compTime`: the steps of the composite.
* `FProg.wordLabTime`: the steps of the circuit with feed-forward of a word in time steps.

## Main statements

* `FProg.opSched_comp`, `FProg.sum_opSpan_comp_le`: the composite.
* `FProg.opSched_wordLabTime`, `FProg.sum_opSpan_wordLabTime_le`: the word.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist

section Comp

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]

/-- **The steps of the composite**: the factory of the magic qubit `r` from the step `o r`, the
consumer at its own steps. -/
def compTime (A : FCircuit Out) (F : Fac) (θA : A.C.L → ℕ) (θF : F.L → ℕ) (o : Rm → ℕ) :
    (Rm × F.L) ⊕ A.C.L → ℕ :=
  Sum.elim (fun rl => o rl.1 + θF rl.2) θA

omit [Fintype Rm] [DecidableEq Rm] in
/-- **The qubits of a location moved along an injective map** are the images of its qubits. -/
theorem supp_opMap {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).supp = op.supp.map ι := by
  cases op <;> rfl

omit [Fintype Rm] [DecidableEq Rm] in
/-- **A qubit of the consumer in a factory** is the magic qubit of that factory. -/
theorem gr_eq_inl {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac} {r : Rm} {a : F.Q}
    {b : A.C.Q} (h : gr A M F r a = .inl b) : M.ι r = b := by
  unfold gr at h
  split_ifs at h
  exact Sum.inl_injective h

omit [Fintype Rm] [DecidableEq Rm] in
/-- **A qubit of its own in a factory** belongs to that factory. -/
theorem gr_eq_inr {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac} {r r' : Rm} {a a' : F.Q}
    (h : gr A M F r a = .inr (r', a')) : r = r' ∧ a = a' := by
  unfold gr at h
  split_ifs at h
  exact Prod.mk.inj (Sum.inr_injective h)

omit [DecidableEq Rm] in
/-- **The locations of the composite**: those of the factories and those of the consumer. -/
theorem mem_compProg {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac}
    {x : ((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q))} (hx : x ∈ compProg A M F) :
    (∃ r, ∃ y ∈ F.prog, x = (.inl (r, y.1), y.2.map (gr A M F r) (gr_injective A M F r))) ∨
      ∃ y ∈ A.C.prog, x = (.inr y.1, y.2.map Sum.inl Sum.inl_injective) := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨_, y, hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Or.inr ⟨y, hy, rfl⟩

omit [Fintype Rm] [DecidableEq Rm] in
/-- **The flag of a location of a factory** reads only the records of its own factory. -/
theorem phIndep_compPh_inl (A : FCircuit Out) (F : Fac) {z : (Rm × F.L) ⊕ A.C.L} {r : Rm}
    {l : F.L} (h : ∀ l', z = .inl (r, l') → PhIndep F.ph l' l) :
    PhIndep (compPh A F) z (.inl (r, l)) := by
  intro κ κ' hκ
  change F.ph (fun m => κ (.inl (r, m))) l = F.ph (fun m => κ' (.inl (r, m))) l
  by_cases hz : ∃ l', z = .inl (r, l')
  · obtain ⟨l', rfl⟩ := hz
    exact h l' rfl _ _ fun w hw => hκ _ fun e => hw (Prod.mk.inj (Sum.inl_injective e)).2
  · exact congrArg (fun f => F.ph f l) (funext fun m => hκ _ fun e => hz ⟨m, e.symm⟩)

omit [Fintype Rm] [DecidableEq Rm] in
/-- **The flag of a location of the consumer** reads only the records of the consumer. -/
theorem phIndep_compPh_inr (A : FCircuit Out) (F : Fac) {z : (Rm × F.L) ⊕ A.C.L} {l : A.C.L}
    (h : ∀ l', z = .inr l' → PhIndep A.ph l' l) :
    PhIndep (compPh A F) z (.inr l) := by
  intro κ κ' hκ
  change A.ph (κ ∘ Sum.inr) l = A.ph (κ' ∘ Sum.inr) l
  rcases z with rl | l'
  · exact congrArg (fun f => A.ph f l) (funext fun m => hκ _ Sum.inr_ne_inl)
  · exact h l' rfl _ _ fun w hw => hκ _ fun e => hw (Sum.inr_injective e)

/-- **The schedule of the composite is valid** when the factories finish before the consumer
touches their magic qubits. -/
theorem opSched_comp (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {θA : A.C.L → ℕ}
    {θF : F.L → ℕ} {o : Rm → ℕ} {D : ℕ} (hA : OpSched A.ph θA A.C.prog)
    (hF : OpSched F.ph θF F.prog) (hD : ∀ l, θF l < D)
    (hw : ∀ r, ∀ x ∈ A.C.prog, M.ι r ∈ x.2.supp → o r + D ≤ θA x.1) :
    OpSched (comp A M F).ph (compTime A F θA θF o) (comp A M F).C.prog := by
  unfold OpSched
  change (compProg A M F).Pairwise _
  rw [compProg, List.pairwise_append, List.pairwise_flatMap]
  refine ⟨⟨fun k _ => ?_, ?_⟩, ?_, ?_⟩
  · rw [facBlk, List.pairwise_map]
    refine hF.imp fun {x y} h hle => ?_
    have h' := h (by simp only [compTime, Sum.elim_inl] at hle; omega)
    refine ⟨?_, phIndep_compPh_inl A F fun l' e => ?_, phIndep_compPh_inl A F fun l' e => ?_⟩
    · rw [supp_opMap, supp_opMap]
      exact h'.1.map (gr_injective A M F _)
    · obtain rfl := (Prod.mk.inj (Sum.inl_injective e)).2
      exact h'.2.1
    · obtain rfl := (Prod.mk.inj (Sum.inl_injective e)).2
      exact h'.2.2
  · refine (List.nodup_finRange _).imp fun {k k'} hne => ?_
    have hr : (eR (Rm := Rm)).symm k ≠ (eR (Rm := Rm)).symm k' := fun e => hne (by simpa using e)
    intro x hx y hy _
    rw [facBlk] at hx hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
    refine ⟨?_, phIndep_compPh_inl A F fun l' e => ?_, phIndep_compPh_inl A F fun l' e => ?_⟩
    · rw [supp_opMap, supp_opMap]
      intro q h1 h2
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, -, e⟩ := List.mem_map.mp h2
      exact hr (gr_eq_imp A M F e).symm
    · exact absurd (Prod.mk.inj (Sum.inl_injective e)).1 hr
    · exact absurd (Prod.mk.inj (Sum.inl_injective e)).1 (Ne.symm hr)
  · rw [consBlk, List.pairwise_map]
    refine hA.imp fun {x y} h hle => ?_
    have h' := h (by simpa only [compTime, Sum.elim_inr] using hle)
    refine ⟨?_, phIndep_compPh_inr A F fun l' e => ?_, phIndep_compPh_inr A F fun l' e => ?_⟩
    · rw [supp_opMap, supp_opMap]
      exact h'.1.map Sum.inl_injective
    · obtain rfl := Sum.inr_injective e
      exact h'.2.1
    · obtain rfl := Sum.inr_injective e
      exact h'.2.2
  · intro x hx y hy hle
    obtain ⟨k, -, hx⟩ := List.mem_flatMap.mp hx
    rw [facBlk] at hx
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hy
    refine ⟨?_, phIndep_compPh_inr A F fun l' e => absurd e Sum.inl_ne_inr,
      phIndep_compPh_inl A F fun l' e => absurd e Sum.inr_ne_inl⟩
    rw [supp_opMap, supp_opMap]
    intro q h1 h2
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp h1
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h2
    obtain rfl := gr_eq_inl e.symm
    have := hw _ y hy' hb
    have := hD x.1
    simp only [compTime, Sum.elim_inl, Sum.elim_inr] at hle
    omega

/-- **The spans of the composite**: those of the consumer and, per magic qubit, those of the
factory plus the window `D + E` of the magic qubit. -/
theorem sum_opSpan_comp_le (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {θA : A.C.L → ℕ}
    {θF : F.L → ℕ} {o : Rm → ℕ} {D E : ℕ} (hD : ∀ l, θF l < D)
    (hw : ∀ r, ∀ x ∈ A.C.prog, M.ι r ∈ x.2.supp → o r + D ≤ θA x.1)
    (hE : ∀ r, ∀ x ∈ A.C.prog, M.ι r ∈ x.2.supp → θA x.1 < o r + D + E) :
    ∑ q, opSpan (compTime A F θA θF o) (comp A M F).C.prog q ≤
      ∑ q, opSpan θA A.C.prog q + Fintype.card Rm * (∑ q, opSpan θF F.prog q + D + E) := by
  have h1 : ∀ q : A.C.Q, opSpan (compTime A F θA θF o) (comp A M F).C.prog (.inl q) ≤
      opSpan θA A.C.prog q + ∑ r, if M.ι r = q then D + E else 0 := by
    intro q
    by_cases hq : ∃ r, M.ι r = q
    · obtain ⟨r, rfl⟩ := hq
      have hle : D + E ≤ ∑ r', if M.ι r' = M.ι r then D + E else 0 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun r' => if M.ι r' = M.ι r then D + E else 0) (fun _ _ => Nat.zero_le _)
          (mem_univ r))
        simp
      refine (opSpan_le_of_forall _ (a := o r) (b := o r + D + E) fun x hx hqx => ?_).trans
        (by omega)
      rcases mem_compProg hx with ⟨r', y, -, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [supp_opMap] at hqx
        obtain ⟨a, -, e⟩ := List.mem_map.mp hqx
        obtain rfl := M.inj (gr_eq_inl e)
        have := hD y.1
        simp only [compTime, Sum.elim_inl]
        omega
      · rw [supp_opMap] at hqx
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hqx
        obtain rfl := Sum.inl_injective e
        have := hw r y hy hb
        have := hE r y hy hb
        simp only [compTime, Sum.elim_inr]
        omega
    · refine (opSpan_le_of_pair _ fun x hx y hy hqx hqy => ?_).trans (Nat.le_add_right _ _)
      rcases mem_compProg hx with ⟨r, x, -, rfl⟩ | ⟨x, hx', rfl⟩
      · rw [supp_opMap] at hqx
        obtain ⟨a, -, e⟩ := List.mem_map.mp hqx
        exact absurd ⟨r, gr_eq_inl e⟩ hq
      rcases mem_compProg hy with ⟨r, y, -, rfl⟩ | ⟨y, hy', rfl⟩
      · rw [supp_opMap] at hqy
        obtain ⟨a, -, e⟩ := List.mem_map.mp hqy
        exact absurd ⟨r, gr_eq_inl e⟩ hq
      rw [supp_opMap] at hqx hqy
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hqx
      obtain rfl := Sum.inl_injective e
      obtain ⟨b', hb', e'⟩ := List.mem_map.mp hqy
      obtain rfl := Sum.inl_injective e'
      simpa only [compTime, Sum.elim_inr] using sub_le_opSpan θA hx' hy' hb hb'
  have h2 : ∀ p : Rm × F.Q, opSpan (compTime A F θA θF o) (comp A M F).C.prog (.inr p) ≤
      opSpan θF F.prog p.2 := by
    rintro ⟨r, a⟩
    refine opSpan_le_of_pair _ fun x hx y hy hqx hqy => ?_
    rcases mem_compProg hx with ⟨r₁, x, hx', rfl⟩ | ⟨x, -, rfl⟩
    · rcases mem_compProg hy with ⟨r₂, y, hy', rfl⟩ | ⟨y, -, rfl⟩
      · rw [supp_opMap] at hqx hqy
        obtain ⟨a₁, ha₁, e₁⟩ := List.mem_map.mp hqx
        obtain ⟨a₂, ha₂, e₂⟩ := List.mem_map.mp hqy
        obtain ⟨rfl, rfl⟩ := gr_eq_inr e₁
        obtain ⟨rfl, rfl⟩ := gr_eq_inr e₂
        have := sub_le_opSpan θF hx' hy' ha₁ ha₂
        simp only [compTime, Sum.elim_inl]
        omega
      · rw [supp_opMap] at hqy
        obtain ⟨b, -, e⟩ := List.mem_map.mp hqy
        exact absurd e Sum.inl_ne_inr
    · rw [supp_opMap] at hqx
      obtain ⟨b, -, e⟩ := List.mem_map.mp hqx
      exact absurd e Sum.inl_ne_inr
  rw [Fintype.sum_sum_type]
  have e1 : ∑ q : A.C.Q, (opSpan θA A.C.prog q + ∑ r, if M.ι r = q then D + E else 0) =
      ∑ q, opSpan θA A.C.prog q + Fintype.card Rm * (D + E) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp
  have e2 : ∑ p : Rm × F.Q, opSpan θF F.prog p.2 =
      Fintype.card Rm * ∑ q, opSpan θF F.prog q := by
    rw [Fintype.sum_prod_type]
    simp
  have hs1 := (Finset.sum_le_sum fun q (_ : q ∈ (univ : Finset A.C.Q)) => h1 q).trans e1.le
  have hs2 :=
    (Finset.sum_le_sum fun p (_ : p ∈ (univ : Finset (Rm × F.Q))) => h2 p).trans e2.le
  have e : Fintype.card Rm * (∑ q, opSpan θF F.prog q + D + E) =
      Fintype.card Rm * ∑ q, opSpan θF F.prog q + Fintype.card Rm * (D + E) := by ring
  omega

end Comp

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The steps of the circuit with feed-forward of a word in time steps** with `r` rounds of
distillation: the consumer from the step `245 r`, the factory of the `T` gate `i` from the step
`3 σ i`, finishing when the consumer reads its output. -/
noncomputable def wordLabTime (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    (wordCirc gl r).C.L → ℕ :=
  compTime (ccirc gl.get) (Fac.depth r) (consTime gl.get σ (245 * r)) (facTime r)
    fun i => 3 * σ i.val

/-- **The schedule of the circuit of a word in time steps is valid.** -/
theorem opSched_wordLabTime {gl : List (RGate ι)} {σ : Fin gl.length → ℕ}
    (hσ : WSched gl.get σ) (r : ℕ) :
    OpSched (wordCirc gl r).ph (wordLabTime gl σ r) (wordCirc gl r).C.prog := by
  refine opSched_comp (ccirc gl.get) (cmag gl.get) (Fac.depth r) (opSched_consTime hσ _)
    (opSched_facTime r) (facTime_lt r) fun i x hx hq => ?_
  have := (consTime_tQ (B := 245 * r) (σ := σ) i hx hq).1
  omega

/-- **The spans of the circuit of a word in time steps**: linear in the spans of the word, the
number of qubits and the number of gates times `15 ^ r`. -/
theorem sum_opSpan_wordLabTime_le (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    ∑ q, opSpan (wordLabTime gl σ r) (wordCirc gl r).C.prog q ≤
      3 * ∑ j, wspan gl.get σ j + 4 * Fintype.card ι + 3 * gl.length +
        gl.length * (750 * 15 ^ r + 245 * r + 3) := by
  have h1 := sum_opSpan_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (θA := consTime gl.get σ (245 * r)) (o := fun i => 3 * σ i.val) (E := 3) (facTime_lt r)
    (fun i x hx hq => by have := (consTime_tQ (B := 245 * r) (σ := σ) i hx hq).1; omega)
    (fun i x hx hq => by have := (consTime_tQ (B := 245 * r) (σ := σ) i hx hq).2; omega)
  have h2 := sum_opSpan_consTime_le gl.get σ (245 * r)
  have h3 := sum_opSpan_facTime_le r
  have h5 : Fintype.card (TIdx gl.get) *
      (∑ q, opSpan (facTime r) (Fac.depth r).prog q + 245 * r + 3) ≤
        gl.length * (750 * 15 ^ r + 245 * r + 3) :=
    Nat.mul_le_mul (card_TIdx_le gl.get) (by omega)
  exact h1.trans (Nat.add_le_add h2 h5)

end Word

end FProg

end MemTower

end HilbertMB
