/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.Waits
import FTQCLean.FT.Generic.Locality.StripCore

/-!
# The locations of the levels of a concatenated stabilizer code on two lines

The locations of the levels of a concatenation (`StabKit.towA`) act on qubits, or on registers that
hold the logical qubits of the blocks. The only location on more than one of them is the `CNOT`, so
that a circuit of every level can be arranged on two lines (Gottesman, Section 15.2.2,
Figure 15.3).

## Main statements

* `StabKit.routable_towA`: every location on more than one system is a `CNOT` of two qubits.
* `StabKit.waits_towA`: every system has a wait location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open HilbertStrip KitMeas SteaneKit Kit MemEC

variable {u : Prop} {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ] [DecidableEq Λ]

/-! ### `CNOT`s on numbered qubits -/

/-- The two qubits of a `CNOT`. -/
def cxE {a b : V} (h : a ≠ b) : Fin 2 ↪ V :=
  posOf (u := True) (R := Unit) (.cx a b) trivial fun x y e => by
    cases e
    exact h

omit [Fintype V] in
theorem map_cxE {a b : V} (h : a ≠ b) : univ.map (cxE h) = {a, b} :=
  map_posOf (u := True) (R := Unit) (.cx a b) trivial _

theorem lift_cxQ {m : ℕ} (e : Fin m ↪ V) (a b : Fin m) : lift e (cxQ a b) = cxQ (e a) (e b) :=
  (lift_eq_liftI e _).trans (liftI_cxQ e.injective a b)

/-- **An operator on numbered registers, placed**, is the operator on their qubits, placed. -/
theorem lift_curry {X : Type} [DecidableEq X] {α : Type} [Fintype α] (κ : α ↪ V)
    (M : Matrix (α × Λ → X) (α × Λ → X) ℂ) :
    lift κ (M.submatrix (Equiv.curry α Λ X).symm (Equiv.curry α Λ X).symm) =
      (lift (κ.prodMap (Function.Embedding.refl Λ)) M).submatrix (Equiv.curry V Λ X).symm
        (Equiv.curry V Λ X).symm := by
  ext x y
  rw [submatrix_apply, lift_apply, lift_apply, submatrix_apply]
  refine if_congr ⟨?_, fun h v hv => ?_⟩ rfl rfl
  · rintro h ⟨v, l⟩ hv
    exact congrFun (h v fun a ha => hv (a, l) (Prod.ext ha rfl)) l
  · exact funext fun l => h (v, l) fun a ha => hv a.1 (congrArg Prod.fst ha)

/-! ### The locations on more than one system -/

variable {Rd : Type} (rdL : F2 → Rd)

/-- **The only location on two qubits is the `CNOT`.** -/
theorem routable_alph : (alph u rdL).Routable isInj := by
  intro V _ _
  have key : ∀ a b : V, (cxQ (a, ()) (b, ())).submatrix
      ((Equiv.prodPUnit V).symm.arrowCongr (Equiv.refl F2))
        ((Equiv.prodPUnit V).symm.arrowCongr (Equiv.refl F2)) = cxQ a b := fun a b => by
    have h1 := lift_eq_liftI (Equiv.prodPUnit V).symm.toEmbedding (cxQ a b)
    have h2 := h1.trans (liftI_cxQ (Equiv.prodPUnit V).symm.injective a b)
    ext x y
    refine (congrFun (congrFun h2.symm _) _).trans ?_
    rw [lift_apply]
    exact ite_eq_left fun c hc => absurd rfl (hc c.1)
  refine ⟨Unit, inferInstance, inferInstance, (Equiv.prodPUnit V).symm.arrowCongr (Equiv.refl F2),
    fun p h => ⟨SSh.cx, cxE h, ()⟩, fun p h => ⟨rfl, map_cxE h, fun w => ?_⟩, fun σ => ?_⟩
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro N (h' | ⟨o, -, rfl⟩)
    · exact h'.elim
    · exact Submodule.subset_span ((lift_cxQ (cxE h) 0 1).trans (key p.1.1 p.2.1).symm)
  · cases σ with
    | cx =>
      refine .inr ⟨rfl, ⟨()⟩, fun κ => ⟨(κ (0 : Fin 2), ()), (κ (1 : Fin 2), ()),
        fun h => absurd (κ.injective h) (show (0 : Fin 2) ≠ 1 by decide), ?_, fun p w => ?_⟩⟩
      · ext v
        simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton, eq_comm (a := v)]
        exact Fin.exists_fin_two
      · rw [key]
        exact Submodule.mem_map.2 ⟨_, Submodule.subset_span (.inr ⟨(), rfl, rfl⟩),
          lift_cxQ κ (0 : Fin 2) (1 : Fin 2)⟩
    | _ => exact .inl rfl

/-- **The only location on two registers is the `CNOT`** of a qubit of one and a qubit of the
other. -/
theorem routable_reg : ((alph u rdL).reg Λ).Routable fun σ => isInj σ.1 := by
  intro V _ _
  refine ⟨Λ, inferInstance, inferInstance, (Equiv.curry V Λ F2).symm, fun p h =>
    ⟨⟨SSh.cx, _, regEmb (Equiv.refl (V × Λ)) (cxE fun h' => h (congrArg Prod.fst h'))⟩,
      regPos (Equiv.refl (V × Λ)) (cxE fun h' => h (congrArg Prod.fst h')), ()⟩,
    fun p h => ⟨rfl, ?_, fun w => ?_⟩, ?_⟩
  · refine (map_regPos (Equiv.refl (V × Λ)) (cxE fun h' => h (congrArg Prod.fst h'))).trans ?_
    rw [map_cxE, image_insert, image_singleton]
    rfl
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro N (h' | ⟨o, -, rfl⟩)
    · exact h'.elim
    · refine Submodule.subset_span ((lift_regPos (Equiv.refl (V × Λ))
        (cxE fun h' => h (congrArg Prod.fst h')) (cxQ (0 : Fin 2) 1)).trans ?_)
      rw [lift_cxQ]
      rfl
  · rintro ⟨τ, a, e⟩
    have h1 : (alph u rdL).ar τ = 1 → a = 1 := fun h => by
      have h2 := Fintype.card_le_of_surjective (fun i => (e.val i).1) e.property
      rw [Fintype.card_fin, Fintype.card_fin] at h2
      have h3 := (e.val ⟨0, by omega⟩).1.isLt
      omega
    cases τ with
    | cx =>
      by_cases h : (e.val (0 : Fin 2)).1 = (e.val (1 : Fin 2)).1
      · refine .inl (show a = 1 from ?_)
        have h2 : ∀ b : Fin a, b = (e.val (0 : Fin 2)).1 := fun b => by
          obtain ⟨i, rfl⟩ := e.property b
          revert i
          exact Fin.forall_fin_two.2 ⟨rfl, h.symm⟩
        have h3 := Fintype.card_le_one_iff.2 fun b b' : Fin a => (h2 b).trans (h2 b').symm
        rw [Fintype.card_fin] at h3
        have h4 := (e.val (0 : Fin 2)).1.isLt
        omega
      · refine .inr ⟨rfl, ⟨()⟩, fun κ => ⟨(κ (e.val (0 : Fin 2)).1,
          (e.val (0 : Fin 2)).2), (κ (e.val (1 : Fin 2)).1, (e.val (1 : Fin 2)).2),
          fun h' => h (κ.injective h'), ?_, fun p w => ?_⟩⟩
        · ext v
          simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton, eq_comm (a := v)]
          constructor
          · rintro ⟨b, rfl⟩
            obtain ⟨i, rfl⟩ := e.property b
            revert i
            exact Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩
          · rintro (h2 | h2)
            exacts [⟨_, h2⟩, ⟨_, h2⟩]
        · refine Submodule.mem_map.2 ⟨_, Submodule.subset_span (.inr ⟨(), rfl, rfl⟩), ?_⟩
          refine (lift_curry κ (lift e.val (cxQ (0 : Fin 2) (1 : Fin 2)))).trans ?_
          exact congrArg (fun M : Matrix (V × Λ → F2) (V × Λ → F2) ℂ =>
              M.submatrix (Equiv.curry V Λ F2).symm (Equiv.curry V Λ F2).symm)
            ((lift_trans e.val (κ.prodMap (Function.Embedding.refl Λ)) _).symm.trans
              (lift_cxQ (e.val.trans (κ.prodMap (Function.Embedding.refl Λ))) (0 : Fin 2)
                (1 : Fin 2)))
    | _ => exact .inl (h1 rfl)

/-- **At every level the only location on two systems is the `CNOT`.** -/
theorem routable_towA (k : ℕ) (u : Prop) : ∀ m, (towA k u m).Routable (towInj k u m)
  | 0 => routable_alph _
  | _ + 1 => routable_reg _

/-- **At every level every system has a wait location.** -/
theorem waits_towA {k : ℕ} (hk : 0 < k) (u : Prop) : ∀ m, (towA k u m).Waits (towPauli k u m)
  | 0 => fun _ _ _ z => ⟨⟨SSh.pauli, unary z, ((0 : F2), (0 : F2))⟩, rfl, map_unary z,
      locSp_pauli_le_one z⟩
  | m + 1 => fun _ _ _ z =>
      haveI := nonempty_lam hk m
      ⟨regWait (Classical.arbitrary (Lam k m)) z, rfl, map_regWait _ z, locSp_regWait_le_one _ z⟩

/-- At every level a location acts on at least one system. -/
theorem towA_ar_pos (k : ℕ) (u : Prop) : ∀ m (σ : (towA k u m).Sh), 0 < (towA k u m).ar σ
  | 0 => ar_pos
  | _ + 1 => Alphabet.reg_ar_pos ar_pos

end StabKit

end HilbertMB
