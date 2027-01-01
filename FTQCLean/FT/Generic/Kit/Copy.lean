/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.KitFT
import FTQCLean.FT.Generic.Kit.Level
/-!
# A circuit inside another and the realizations cut from it

A copy of a circuit `G` inside a circuit `C₁`: the systems, the locations, the outcomes and the
memories of `G` among those of `C₁`, with the instruments of `G` placed. Along the locations of
the copy the memory of `C₁` follows that of `G`. If the Kraus operators of a realization of `C₁`
at these locations are cut to the systems of `G` and an environment, in a way that keeps them
trace preserving and ideal off the fault path, they form a realization of `G` whose operators and
outcomes along the copy are those of `C₁`.

## Main definitions and statements

* `Kit.Copy`: a circuit inside another.
* `Kit.Copy.runMem_map`: the memory along the copy.
* `Kit.Copy.cutReal`: the realization of `G` cut from a realization of `C₁`.
* `Kit.Copy.pOp_map`, `Kit.Copy.pOut_map`: its Kraus operators and outcomes along the copy.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]
  {n₁ n₂ : ℕ} {V V' M₁ M₂ O₁ O₂ : Type} [Fintype V] [DecidableEq V]
  [Fintype V'] [DecidableEq V']

/-- **A copy of the circuit `G` on the systems `V` inside the circuit `C₁` on the systems
`V'`**: the systems of `G` embedded in those of `C₁`, its locations as locations of `C₁` in time
order with the same outcomes, its memories as memories of `C₁`; at each location the instrument
selected in `C₁` is that of `G` placed, and before the last location of `G` the memory of `C₁`
follows that of `G`. -/
structure Copy (C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁) (G : CMCircuit n₂ (V → Lb) M₂ O₂) where
  /-- The systems of `G` among those of `C₁`. -/
  ι : V ↪ V'
  /-- The locations of `G` among those of `C₁`. -/
  g : Fin (n₂ + 2) → Fin (n₁ + 2)
  g_mono : StrictMono g
  /-- The outcomes of a location of `C₁` as those of the location of `G`. -/
  eO : ∀ i, C₁.O (g i) ≃ G.O i
  /-- The memories of `G` as memories of `C₁`. -/
  ext : M₂ → M₁
  gate_eq : ∀ i s o, C₁.gate (g i) (ext s) o = lift ι (G.gate i s (eO i o))
  upd_eq : ∀ i s o, i ≠ Fin.last (n₂ + 1) → C₁.upd (g i) (ext s) o = ext (G.upd i s (eO i o))

namespace Copy

variable {C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁} {G : CMCircuit n₂ (V → Lb) M₂ O₂}
  (D : Copy C₁ G) {F' : Finset (Fin (n₁ + 2))}

/-- The instrument of `C₁` at the location of `i` selected together with the instrument `ins`
of `G`. -/
noncomputable def ins [Nonempty M₂] (i : Fin (n₂ + 2))
    (ins : G.O i → Matrix (V → Lb) (V → Lb) ℂ) : C₁.O (D.g i) → Matrix (V' → Lb) (V' → Lb) ℂ :=
  C₁.gate (D.g i) (D.ext (Classical.epsilon fun s => G.gate i s = ins))

/-- The instrument of `C₁` selected with an instrument of `G` is the one selected by the
memory. -/
theorem ins_gate [Nonempty M₂] (i : Fin (n₂ + 2)) (s : M₂) :
    D.ins i (G.gate i s) = C₁.gate (D.g i) (D.ext s) := by
  have h : G.gate i (Classical.epsilon fun s' => G.gate i s' = G.gate i s) = G.gate i s :=
    Classical.epsilon_spec (p := fun s' => G.gate i s' = G.gate i s) ⟨s, rfl⟩
  funext o
  rw [ins, D.gate_eq, D.gate_eq, h]

/-- The outcomes along the locations of a list of `G` in `C₁` as outcomes in `G`. -/
def opathEquiv : ∀ l : List (Fin (n₂ + 2)), C₁.OPath (l.map D.g) ≃ G.OPath l
  | [] => Equiv.refl _
  | i :: l => Equiv.prodCongr (D.eO i) (opathEquiv l)

/-- **Along a list of locations of `G` the memory of `C₁` follows that of `G`**, read through
`proj`. -/
theorem runMem_map (proj : M₁ → M₂)
    (hproj : ∀ i s o, proj (C₁.upd (D.g i) (D.ext s) o) = G.upd i s (D.eO i o))
    (hext : ∀ s, proj (D.ext s) = s) (l : List (Fin (n₂ + 2))) (hl : l.Pairwise (· < ·))
    (s : M₂) (o : C₁.OPath (l.map D.g)) :
    proj (C₁.runMem (l.map D.g) (D.ext s) o) = G.runMem l s (D.opathEquiv l o) := by
  induction l generalizing s with
  | nil => exact hext s
  | cons i l ih =>
    obtain ⟨a, o⟩ := o
    change proj (C₁.runMem (l.map D.g) (C₁.upd (D.g i) (D.ext s) a) o) =
      G.runMem l (G.upd i s (D.eO i a)) (D.opathEquiv l o)
    rcases eq_or_ne l [] with rfl | hne
    · exact hproj i s a
    · obtain ⟨i', hi'⟩ := List.exists_mem_of_ne_nil l hne
      rw [D.upd_eq i s a (Fin.ne_last_of_lt (List.rel_of_pairwise_cons hl hi'))]
      exact ih hl.of_cons _ o

/-- The faulty locations of `G` are as many as the faulty locations of `C₁` among its
locations. -/
theorem card_filter :
    #(univ.filter fun i => D.g i ∈ F') = nFaults F' ((List.finRange (n₂ + 2)).map D.g) := by
  rw [nFaults, ← card_map ⟨D.g, D.g_mono.injective⟩]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, List.mem_map,
    List.mem_finRange]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hx, i, rfl⟩
    exact ⟨i, hx, rfl⟩

variable {E R : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
  (r : C₁.ViewRealization E F') [Nonempty M₂]
  (cut : Matrix ((V' → Lb) × E) ((V' → Lb) × E) ℂ → Matrix ((V → Lb) × R) ((V → Lb) × R) ℂ)
  (tp : ∀ i s, ∑ k, (cut (r.op (D.g i) (D.ins i (G.gate i s)) k))ᴴ *
    cut (r.op (D.g i) (D.ins i (G.gate i s)) k) = 1)
  (ideal : ∀ i, D.g i ∉ F' → ∀ s, IdealCM (G.gateK i s)
    ⟨r.I (D.g i), fun k => cut (r.op (D.g i) (D.ins i (G.gate i s)) k)⟩
    (fun k => D.eO i (r.outc (D.g i) (D.ins i (G.gate i s)) k))) (e₀ : R)

/-- **The realization of `G` cut from a realization of `C₁`** along a map `cut` of the Kraus
operators: at each location the operators of the location of `C₁` at the instrument selected
with that of `G`, cut, reporting the same outcomes; its faulty locations are those whose
location of `C₁` is faulty; the environment starts in the basis state `e₀`. -/
noncomputable def cutReal : G.ViewRealization R (univ.filter fun i => D.g i ∈ F') where
  env := vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  I i := r.I (D.g i)
  op i ins k := cut (r.op (D.g i) (D.ins i ins) k)
  outc i ins k := D.eO i (r.outc (D.g i) (D.ins i ins) k)
  tp := tp
  ideal i hi s := ideal i (by simpa using hi) s

/-- The outcomes of the cut realization are those of `C₁`. -/
theorem cutReal_outc (i : Fin (n₂ + 2)) (s : M₂) (k : r.I (D.g i)) :
    (D.cutReal r cut tp ideal e₀).outc i (G.gate i s) k =
      D.eO i (r.outc (D.g i) (C₁.gate (D.g i) (D.ext s)) k) := by
  change D.eO i (r.outc (D.g i) (D.ins i (G.gate i s)) k) = _
  rw [D.ins_gate]

/-- The paths of `r` through the locations of a list of `G` as paths of the cut realization. -/
def pidxEquiv : ∀ l : List (Fin (n₂ + 2)),
    r.PIdx (l.map D.g) ≃ (D.cutReal r cut tp ideal e₀).PIdx l
  | [] => Equiv.refl _
  | _ :: l => Equiv.prodCongr (Equiv.refl _) (pidxEquiv l)

/-- **Along a list of locations of `G`, the Kraus operators of `r` are those of the cut
realization, placed**, for a placement `P` of the cut operators that is multiplicative. -/
theorem pOp_map {P : Matrix ((V → Lb) × R) ((V → Lb) × R) ℂ → Matrix ((V' → Lb) × E) _ ℂ}
    (hP1 : P 1 = 1) (hPmul : ∀ X Y, P (X * Y) = P X * P Y)
    (hP : ∀ i s k, P (cut (r.op (D.g i) (D.ins i (G.gate i s)) k)) =
      r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k)
    (l : List (Fin (n₂ + 2))) (hl : l.Pairwise (· < ·)) (s : M₂) (p : r.PIdx (l.map D.g)) :
    r.pOp (l.map D.g) (D.ext s) p =
      P ((D.cutReal r cut tp ideal e₀).pOp l s (D.pidxEquiv r cut tp ideal e₀ l p)) := by
  induction l generalizing s with
  | nil => exact hP1.symm
  | cons i l ih =>
    obtain ⟨k, p⟩ := p
    change r.pOp (l.map D.g) (C₁.upd (D.g i) (D.ext s)
          (r.outc (D.g i) (C₁.gate (D.g i) (D.ext s)) k)) p *
          r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k =
      P ((D.cutReal r cut tp ideal e₀).pOp l
          (G.upd i s ((D.cutReal r cut tp ideal e₀).outc i (G.gate i s) k))
          (D.pidxEquiv r cut tp ideal e₀ l p) * cut (r.op (D.g i) (D.ins i (G.gate i s)) k))
    rw [hPmul, hP, D.cutReal_outc]
    congr 1
    rcases eq_or_ne l [] with rfl | hne
    · exact hP1.symm
    · obtain ⟨i', hi'⟩ := List.exists_mem_of_ne_nil l hne
      rw [D.upd_eq i s _ (Fin.ne_last_of_lt (List.rel_of_pairwise_cons hl hi'))]
      exact ih hl.of_cons _ p

/-- **Along a list of locations of `G`, the outcomes of the cut realization are those of
`r`.** -/
theorem pOut_map (l : List (Fin (n₂ + 2))) (hl : l.Pairwise (· < ·)) (s : M₂)
    (p : r.PIdx (l.map D.g)) :
    (D.cutReal r cut tp ideal e₀).pOut l s (D.pidxEquiv r cut tp ideal e₀ l p) =
      D.opathEquiv l (r.pOut (l.map D.g) (D.ext s) p) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨k, p⟩ := p
    refine Prod.ext (D.cutReal_outc r cut tp ideal e₀ i s k) ?_
    change (D.cutReal r cut tp ideal e₀).pOut l
        (G.upd i s ((D.cutReal r cut tp ideal e₀).outc i (G.gate i s) k))
        (D.pidxEquiv r cut tp ideal e₀ l p) =
      D.opathEquiv l (r.pOut (l.map D.g) (C₁.upd (D.g i) (D.ext s)
        (r.outc (D.g i) (C₁.gate (D.g i) (D.ext s)) k)) p)
    rw [D.cutReal_outc]
    rcases eq_or_ne l [] with rfl | hne
    · rfl
    · obtain ⟨i', hi'⟩ := List.exists_mem_of_ne_nil l hne
      rw [D.upd_eq i s _ (Fin.ne_last_of_lt (List.rel_of_pairwise_cons hl hi'))]
      exact ih hl.of_cons _ p

end Copy

end Kit

end HilbertMB
