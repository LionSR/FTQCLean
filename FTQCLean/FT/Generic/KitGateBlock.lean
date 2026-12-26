/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitBlocks
import FTQCLean.FT.Generic.KitStabMagicHam
import FTQCLean.FT.Generic.KitStabPrep
import FTQCLean.FT.Universal.GateBlock

/-!
# The magic states of a gate prepared and distilled just before the gate

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Sections 13.3-13.5 and 15.8.3. A block for a gate of a Clifford + `T` word acts on the register and
on ancilla qubits: it prepares its ancillas, distils the magic states of the gate and applies the
gate (`MemTower.FProg.wordProg` for the gate alone, on its one or two qubits). On the good fault
paths it applies the gate to the register, whatever the state of the ancillas is before the block.
So the blocks of the gates of a word can be run one after another on the same ancillas. The number
of ancillas depends on the number of rounds of distillation, but not on the length of the word, and
the number of locations of a block does not depend on the size of the register.

## Main definitions

* `StabKit.HasBlock`: a program that applies an operator to the register, with ancillas.

## Main statements

* `StabKit.HasBlock.mul`: one block after another.
* `StabKit.hasBlock_gate`: **the block of a gate.**
* `StabKit.hasBlock_word`: **the blocks of the gates of a word.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3-13.5, 15.8.2 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V Mm I : Type} [Fintype V]
  [DecidableEq V]

/-- **A location without a fault** maps `E` into `J`, if the operators of its outcomes do. -/
theorem act_locSp_le {σ : A.Sh} {pos : Fin (A.ar σ) ↪ V} {p : A.P σ} {w : A.Ov σ}
    {E J : Submodule ℂ ((V → Lb) → ℂ)}
    (h : ∀ o, A.vis σ o = w → ∀ x ∈ E, lift pos (A.gate σ p o) *ᵥ x ∈ J) :
    act ((locSp σ False p w).map (liftA pos).toLinearMap) E ≤ J := by
  refine act_le.2 fun N hN x hx => ?_
  obtain ⟨N, hN, rfl⟩ := hN
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain hN | ⟨o, ho, rfl⟩ := hN
    · exact hN.elim
    exact h o ho x hx
  | zero =>
    rw [map_zero, zero_mulVec]
    exact Submodule.zero_mem _
  | add N N' _ _ h h' =>
    rw [map_add, add_mulVec]
    exact Submodule.add_mem _ h h'
  | smul c N _ h =>
    rw [map_smul, smul_mulVec]
    exact Submodule.smul_mem _ c h

/-- The runs through locations that preserve `E` preserve `E`. -/
theorem LocData.act_ops_le (D : LocData A V Mm I) {F : I → Prop} {v : ∀ i, A.Ov (D.sh i)}
    {E : Submodule ℂ ((V → Lb) → ℂ)} : ∀ (l : List I) (m : Mm),
    (∀ i ∈ l, ∀ m, act ((locSp (D.sh i) (F i) (D.sel i m) (v i)).map
      (liftA (D.pos i)).toLinearMap) E ≤ E) → act (D.ops F v l m) E ≤ E
  | [], _, _ => (act_one E).le
  | i :: l, m, h => act_mul_le (h i List.mem_cons_self m)
      (act_ops_le D l _ fun j hj => h j (List.mem_cons_of_mem _ hj))

end Kit

namespace MemTower.FProg

open DistillTower

/-! ### An operator on some of the qubits -/

section Place

variable {Q κ₀ κ α : Type} [Fintype Q] [DecidableEq Q] [Fintype κ₀] [DecidableEq κ₀] [Fintype κ]
  [DecidableEq κ] [Fintype α] [DecidableEq α]

/-- **An operator that applies `U` to a register, placed on some qubits of a larger register and
on ancillas in `|0⟩`**, applies `U` to these qubits. -/
theorem lift_mulVec_mem_prodSub {x : Q ↪ κ ⊕ α} {reg : κ₀ → Q} {f : κ₀ → κ}
    (hf : Function.Injective f) (hx : ∀ i, x (reg i) = .inl (f i))
    (hx' : ∀ q, (¬ ∃ i, reg i = q) → ∃ y, x q = .inr y) {N : Matrix (Q → F2) (Q → F2) ℂ}
    {U : Matrix (κ₀ → F2) (κ₀ → F2) ℂ} {w : ({q // ¬ ∃ i, reg i = q} → F2) → ℂ}
    (hN : ∀ φ, N *ᵥ regInp reg φ = fun τ => (U *ᵥ φ) (τ ∘ reg) * w fun q => τ q.val)
    {ψ : (κ → F2) → ℂ} {X : (κ ⊕ α → F2) → ℂ} (hX : X ∈ prodSub Sum.inl ψ)
    (h0 : ∀ τ, ∀ q, (¬ ∃ i, reg i = q) → τ (x q) ≠ 0 → X τ = 0) :
    Kit.lift x N *ᵥ X ∈ prodSub Sum.inl (liftM f U *ᵥ ψ) := by
  classical
  obtain ⟨u, rfl⟩ := hX
  let cl : (κ ⊕ α → F2) → κ ⊕ α → F2 := fun σ b =>
    if ∃ q, (¬ ∃ i, reg i = q) ∧ x q = b then 0 else σ b
  refine Set.mem_of_eq_of_mem ?_ (mem_prodSub (reg := (Sum.inl : κ → κ ⊕ α))
    (φ := liftM f U *ᵥ ψ) (w := fun σ => (u fun b => cl σ b.val) * w fun q => σ (x q.val))
    fun τ τ' h => ?_)
  · funext σ
    -- the state of the register for given other qubits
    let φ : (κ₀ → F2) → ℂ := fun z => ψ (Function.extend f z (σ ∘ Sum.inl))
    have h1 : ∀ y : Q → F2, ψ (Function.extend x y σ ∘ Sum.inl) *
        (u fun b => Function.extend x y σ b.val) = (u fun b => cl σ b.val) * regInp reg φ y := by
      intro y
      by_cases hy : ∀ q, (¬ ∃ i, reg i = q) → y q = 0
      · have h2 : MemTower.clr reg y = 0 := funext fun q => by
          change (if ∃ i, reg i = q then 0 else y q) = 0
          split_ifs with h
          · rfl
          · exact hy q h
        have h3 : Function.extend x y σ ∘ Sum.inl =
            Function.extend f (y ∘ reg) (σ ∘ Sum.inl) := funext fun k => by
          by_cases hk : ∃ i, f i = k
          · obtain ⟨i, rfl⟩ := hk
            rw [hf.extend_apply, Function.comp_apply, ← hx, x.injective.extend_apply]
            rfl
          · rw [Function.extend_apply' _ _ _ hk, Function.comp_apply, Function.extend_apply']
            · rfl
            · rintro ⟨q, hq⟩
              by_cases h : ∃ i, reg i = q
              · obtain ⟨i, rfl⟩ := h
                exact hk ⟨i, Sum.inl_injective ((hx i).symm.trans hq)⟩
              · obtain ⟨z, hz⟩ := hx' q h
                exact Sum.inl_ne_inr (hq.symm.trans hz)
        have h4 : (fun b : {b : κ ⊕ α // ¬ ∃ i, Sum.inl i = b} => Function.extend x y σ b.val) =
            fun b => cl σ b.val := funext fun b => by
          change _ = if _ then _ else _
          split_ifs with h
          · obtain ⟨q, hq, hb⟩ := h
            rw [← hb, x.injective.extend_apply]
            exact hy q hq
          · refine Function.extend_apply' _ _ _ ?_
            rintro ⟨q, hq⟩
            by_cases hq' : ∃ i, reg i = q
            · obtain ⟨i, rfl⟩ := hq'
              exact b.property ⟨f i, (hx i).symm.trans hq⟩
            · exact h ⟨q, hq', hq⟩
        rw [h3, h4, regInp, ite_eq_left h2, mul_comm]
      · push Not at hy
        obtain ⟨q, hq, hy⟩ := hy
        rw [← not_exists] at hq
        have h2 := h0 (Function.extend x y σ) q hq (by rwa [x.injective.extend_apply])
        have h3 : MemTower.clr reg y ≠ 0 := fun h => hy (by
          have h4 : (if ∃ i, reg i = q then 0 else y q) = 0 := congrFun h q
          rwa [ite_eq_right hq] at h4)
        rw [regInp, ite_eq_right h3, mul_zero]
        exact h2
    have h5 : (liftM f U *ᵥ ψ) (σ ∘ Sum.inl) = (U *ᵥ φ) ((σ ∘ x) ∘ reg) := by
      rw [liftM_mulVec hf]
      have h6 : (σ ∘ x) ∘ reg = (σ ∘ Sum.inl) ∘ f := funext fun i => congrArg σ (hx i)
      rw [h6]
      rfl
    rw [Kit.lift_mulVec]
    refine (sum_congr rfl fun y _ => (congrArg _ (h1 y)).trans (mul_left_comm _ _ _)).trans ?_
    rw [← mul_sum, h5]
    refine (congrArg _ (congrFun (hN φ) (σ ∘ x))).trans ?_
    exact mul_left_comm _ _ _
  · have h1 : cl τ = cl τ' ∨ True := .inr trivial
    have h2 : (fun b : {b : κ ⊕ α // ¬ ∃ i, Sum.inl i = b} => cl τ b.val) =
        fun b => cl τ' b.val := funext fun b => by
      change (if _ then _ else _) = if _ then _ else _
      exact if_congr Iff.rfl rfl (h _ fun i hi => b.property ⟨i, hi⟩)
    have h3 : (fun q : {q // ¬ ∃ i, reg i = q} => τ (x q.val)) = fun q => τ' (x q.val) :=
      funext fun q => by
        obtain ⟨z, hz⟩ := hx' q.val q.property
        rw [hz]
        exact h _ fun i => Sum.inl_ne_inr
    simp only [h2, h3]

/-- The state `φ` of a register beside qubits in `|0⟩`. -/
theorem regInp_mem_prodSub (reg : κ → Q) (φ : (κ → F2) → ℂ) : regInp reg φ ∈ prodSub reg φ := by
  classical
  refine Set.mem_of_eq_of_mem ?_ (mem_prodSub (reg := reg) (φ := φ)
    (w := fun τ => if MemTower.clr reg τ = 0 then 1 else 0) fun τ τ' h => ?_)
  · funext τ
    rw [regInp]
    split_ifs <;> simp
  · refine if_congr (iff_of_eq (congrArg (· = 0) (funext fun q => ?_))) rfl rfl
    exact ite_congr rfl (fun _ => rfl) fun hq => h q fun i hi => hq ⟨i, hi⟩

/-- An operator on an ancilla keeps the state of the register. -/
theorem place1_inr_mulVec_mem (j : α) (K : Matrix F2 F2 ℂ) {ψ : (κ → F2) → ℂ}
    {X : (κ ⊕ α → F2) → ℂ} (hX : X ∈ prodSub Sum.inl ψ) :
    BlockCode.place1 (.inr j) K *ᵥ X ∈ prodSub Sum.inl ψ := by
  obtain ⟨u, rfl⟩ := hX
  refine Set.mem_of_eq_of_mem ?_ (mem_prodSub (reg := (Sum.inl : κ → κ ⊕ α)) (φ := ψ)
    (w := fun τ => ∑ z, K (τ (.inr j)) z * u fun b => Function.update τ (.inr j) z b.val)
    fun τ τ' h => ?_)
  · funext τ
    rw [place1_mulVec_apply, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have h1 : Function.update τ (.inr j) z ∘ Sum.inl = τ ∘ Sum.inl :=
      funext fun k => Function.update_of_ne Sum.inl_ne_inr _ _
    rw [h1]
    exact mul_left_comm _ _ _
  · refine sum_congr rfl fun z _ => ?_
    have h1 : (fun b : {b : κ ⊕ α // ¬ ∃ i, Sum.inl i = b} =>
        Function.update τ (.inr j) z b.val) = fun b => Function.update τ' (.inr j) z b.val := by
      funext b
      by_cases hb : b.val = .inr j
      · rw [hb, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hb, Function.update_of_ne hb]
        exact h _ fun i hi => b.property ⟨i, hi⟩
    rw [h1, h _ fun i => Sum.inl_ne_inr]

end Place

end MemTower.FProg

namespace SteaneKit

open Kit MemEC MemTower HilbertStrip

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {S : QSpec Q n Out}

/-- **The operators of the runs of a confined circuit** map its input into the subspace of the final
memory. -/
theorem mulVec_mem_of_runsIn (h : ∀ j, InjOK u (S.kind j).op) {Φ : Finset (Fin (n + 2))}
    {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} (hr : S.RunsIn Φ E)
    (v : ∀ j, (alphabet u).Ov ((circOf S h).prog.data.sh j)) {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : N ∈ (circOf S h).prog.data.ops (· ∈ Φ) v (List.finRange (n + 2)) 0) :
    N *ᵥ S.input ∈ E ((circOf S h).prog.data.memL v (List.finRange (n + 2)) 0) := by
  let oo : ∀ j, (S.kind j).op.O := fun j =>
    toO (S.kind j).op (h j) ((alphabet u).rep ((circOf S h).prog.data.sh j) (v j))
  have hl : ((List.finRange (n + 2)).map fun j => ((S.kind j).op, j ∈ Φ, ovb _ (v j))) =
      S.steps Φ oo :=
    List.map_congr_left fun j _ => by
      rw [show ovb _ (v j) = (S.kind j).op.bit (oo j) from
        ((bit_toO (S.kind j).op (h j) _).trans
          (congrArg (ovb _) ((alphabet u).vis_rep _ (v j)))).symm]
  have h1 : (circOf S h).prog.data.memL v (List.finRange (n + 2)) 0 = runMem (S.steps Φ oo) 0 :=
    (memL_circOf S h (· ∈ Φ) _ _ _).trans (congrArg (runMem · 0) hl)
  have h2 : N ∈ runOps (S.steps Φ oo) 0 :=
    (congrArg (N ∈ runOps · 0) hl).mp ((ops_circOf S h (· ∈ Φ) _ _ _).le hN)
  rw [h1]
  exact hr oo N h2

end SteaneKit

namespace StabKit

open HilbertStrip Kit KitMeas SteaneKit MemEC MemTower FProg MagicRealize DistillTower CDist

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### Blocks -/

/-- **A program that applies `W` to the register**, with `a` ancillas in any state before and after
it: it has at most `K` locations, the faults of the good fault paths are at locations that do not
act on the register, and the fault paths that are not good have the total amplitude
`(1 + q) ^ N (1 + QHam.malCost r ω) ^ k - 1`, `N` being the number of its locations, `q` the rate of
the ordinary ones and `ω` that of the preparations of the raw magic states. -/
def HasBlock (W : Matrix (κ → F2) (κ → F2) ℂ) (a r k K : ℕ) : Prop :=
  ∃ (I M : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype M) (_ : DecidableEq M) (m0 : M)
    (D : LocData (alph True fun _ => ()) (κ ⊕ Fin a) M I) (l : List I) (𝒢 : Set (Finset I)),
    l.Nodup ∧ (∀ i, i ∈ l) ∧ 2 ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
      (∀ Φ ∈ 𝒢, ∀ v ψ, act (D.ops (· ∈ Φ) v l m0) (prodSub Sum.inl ψ) ≤
        prodSub Sum.inl (W *ᵥ ψ)) ∧
      (∀ Φ ∈ 𝒢, ∀ i ∈ Φ, ∀ c (b : κ), D.pos i c ≠ .inl b) ∧
      ∀ {q ω : ℝ}, 0 ≤ q → 0 ≤ ω →
        AmpLE.{w} 𝒢 (fun i => if isInj (D.sh i) = true then ω else q)
          ((1 + q) ^ Fintype.card I * (1 + QHam.malCost r ω) ^ k - 1)

theorem one_le_blockCost {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (N r k : ℕ) :
    1 ≤ (1 + q) ^ N * (1 + QHam.malCost r ω) ^ k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_pow₀ (by linarith [QHam.malCost_nonneg r hω]))

theorem rate_nonneg {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (b : Bool) :
    0 ≤ if b = true then ω else q := by
  split_ifs <;> assumption

/-- **One block after another**, on the same ancillas. -/
theorem HasBlock.mul {W W' : Matrix (κ → F2) (κ → F2) ℂ} {a r k k' K K' : ℕ}
    (h : HasBlock.{w} W a r k K) (h' : HasBlock.{w} W' a r k' K') :
    HasBlock.{w} (W' * W) a r (k + k') (K + K') := by
  obtain ⟨I, M, _, _, _, _, m0, D, l, 𝒢, hn, hl, h2, hc, hg, hf, hA⟩ := h
  obtain ⟨I', M', _, _, _, _, m0', D', l', 𝒢', hn', hl', h2', hc', hg', hf', hA'⟩ := h'
  refine ⟨I ⊕ I', M × M', inferInstance, inferInstance, inferInstance, inferInstance, (m0, m0'),
    D.both D', l.map .inl ++ l'.map .inr, {Φ | Φ.toLeft ∈ 𝒢 ∧ Φ.toRight ∈ 𝒢'},
    LocData.nodup_both hn hn', LocData.mem_both hl hl', ?_, ?_, fun Φ hΦ v ψ => ?_,
    fun Φ hΦ i hi => ?_, fun {q ω} hq hω => ?_⟩
  · rw [Fintype.card_sum]
    exact h2.trans (Nat.le_add_right _ _)
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hc hc'
  · rw [← mulVec_mulVec]
    refine LocData.act_ops_both (E' := prodSub Sum.inl (W *ᵥ ψ)) ?_ ?_
    · refine (act_mono (LocData.ops_congr_fault D _ _ _ fun i _ => ?_).le le_rfl).trans
        (hg _ hΦ.1 _ ψ)
      exact mem_toLeft.symm
    · refine (act_mono (LocData.ops_congr_fault D' _ _ _ fun i _ => ?_).le le_rfl).trans
        (hg' _ hΦ.2 _ _)
      exact mem_toRight.symm
  · rcases i with i | i
    · exact hf _ hΦ.1 i (mem_toLeft.2 hi)
    · exact hf' _ hΦ.2 i (mem_toRight.2 hi)
  · have h3 := (hA hq hω).sum (hA' hq hω) (fun _ => rate_nonneg hq hω _)
      (fun _ => rate_nonneg hq hω _) (sub_nonneg.2 (one_le_blockCost hq hω _ _ _))
    have h4 : (fun x => if isInj ((D.both D').sh x) = true then ω else q) =
        Sum.elim (fun i => if isInj (D.sh i) = true then ω else q)
          fun i => if isInj (D'.sh i) = true then ω else q := by
      funext x
      cases x <;> rfl
    rw [h4]
    refine Eq.mp (congrArg _ ?_) h3
    rw [Fintype.card_sum, pow_add, pow_add]
    ring

/-! ### Preparations -/

/-- **Preparations of `|0⟩`** on the ancillas `y j`. -/
noncomputable def prepData {a : ℕ} {J : Type} (y : J → Fin a) :
    LocData (alph True fun _ => ()) (κ ⊕ Fin a) Unit J where
  sh _ := SSh.prep
  pos j := unary (.inr (y j))
  sel _ _ := ()
  upd _ m _ := m

section Prep

variable {a : ℕ} {J : Type} (y : J → Fin a)

/-- Preparations of ancillas keep the state of the register. -/
theorem act_ops_prepData_le (v) (l : List J) (m : Unit) (ψ : (κ → F2) → ℂ) :
    act ((prepData (κ := κ) y).ops (fun _ => False) v l m) (prodSub Sum.inl ψ) ≤
      prodSub Sum.inl ψ := by
  refine LocData.act_ops_le _ l m fun j _ m => ?_
  refine act_locSp_le (A := alph True fun _ => ()) (σ := SSh.prep) (p := ()) fun o _ x hx => ?_
  have h1 : Kit.lift (unary (.inr (y j) : κ ⊕ Fin a))
      ((alph True fun _ : F2 => ()).gate SSh.prep () o) =
        BlockCode.place1 (.inr (y j)) (ket0bra o) := liftI_const_place1 _ (ket0bra o)
  exact h1 ▸ place1_inr_mulVec_mem (y j) (ket0bra o) hx

/-- **Preparations of ancillas** leave them in `|0⟩`. -/
theorem act_ops_prepData_zeroOn (v) (l : List J) (m : Unit) :
    act ((prepData (κ := κ) y).ops (fun _ => False) v l m) ⊤ ≤
      zeroOn {b | ∃ j ∈ l, (.inr (y j) : κ ⊕ Fin a) = b} := by
  have h1 := act_ops_prep_le (prepData (κ := κ) y) v (fun j => .inr (y j)) l m ∅
    fun j _ _ T => act_locSp_prep_le (u := True) (rdL := fun _ => ())
      (Sum.inr (y j) : κ ⊕ Fin a) (v j) T
  refine (act_mono le_rfl fun x _ => ?_).trans (h1.trans fun x hx τ b hb => hx τ b (.inr hb))
  exact fun _ _ h => absurd h (Set.notMem_empty _)

omit [Fintype κ] [DecidableEq κ] in
/-- The total amplitude of the fault paths with a fault at a preparation. -/
theorem ampLE_prepData [Fintype J] [DecidableEq J] (q ω : ℝ) :
    AmpLE.{w} {(∅ : Finset J)}
      (fun j => if isInj ((prepData (κ := κ) y).sh j) = true then ω else q)
        ((1 + q) ^ Fintype.card J - 1) := by
  refine Eq.mp (congrArg _ ?_) (ampLE_empty _)
  exact congrArg (· - 1) ((prod_congr rfl fun j _ => congrArg (1 + ·)
    (ite_eq_right Bool.false_ne_true)).trans (prod_const _))

end Prep

/-- **A block that does nothing.** -/
theorem hasBlock_one {a : ℕ} (ha : 0 < a) (r : ℕ) :
    HasBlock.{w} (1 : Matrix (κ → F2) (κ → F2) ℂ) a r 0 2 := by
  refine ⟨Fin 2, Unit, inferInstance, inferInstance, inferInstance, inferInstance, (),
    prepData fun _ => ⟨0, ha⟩, List.finRange 2, {∅}, List.nodup_finRange 2, List.mem_finRange,
    le_rfl, le_rfl, fun Φ hΦ v ψ => ?_, fun Φ hΦ i hi => ?_, fun {q ω} _ _ => ?_⟩
  · obtain rfl : Φ = ∅ := hΦ
    rw [one_mulVec]
    exact (act_mono (LocData.ops_congr_fault _ _ _ _ fun i _ =>
      iff_of_false (notMem_empty i) not_false).le le_rfl).trans (act_ops_prepData_le _ _ _ _ ψ)
  · obtain rfl : Φ = ∅ := hΦ
    exact absurd hi (notMem_empty i)
  · rw [pow_zero, mul_one]
    exact ampLE_prepData _ q ω

/-! ### The block of a gate -/

section Gate

variable (g : RGate κ) (r : ℕ)

/-- The qubits of the program of a gate. -/
abbrev GateQ : Type := GQ [gateLoc g] r

/-- The ancillas of the program of a gate. -/
abbrev GateAnc : Type := {q : GateQ g r // ¬ ∃ i, gReg [gateLoc g] r i = q}

omit [Fintype κ] [DecidableEq κ] in
theorem nonempty_gateQ : Nonempty (GateQ g r) :=
  ⟨gReg [gateLoc g] r ⟨0, by cases g <;> exact Nat.succ_pos _⟩⟩

/-- The program of a gate: the distillation of its magic states and the gate, on a register in any
state. -/
noncomputable def gateProg : KSpec (alph True fun _ => ()) (Fin (gateAr g) → F2) :=
  haveI := nonempty_gateQ g r
  (ofQSpec ((wordProg [gateLoc g] r).withRegister (gReg_injective [gateLoc g] r) ket0
    ket0_norm)).withRd (fun _ => ()) fun m _ i => m (gReg [gateLoc g] r i)

variable {g r} {a : ℕ} (y : GateQ g r ↪ Fin a)

open Classical in
/-- **The place of a qubit of the program of a gate**: the qubits of the gate are those of the
register, the others are ancillas. -/
noncomputable def gatePlace : GateQ g r ↪ κ ⊕ Fin a where
  toFun q := if h : ∃ i, gReg [gateLoc g] r i = q then .inl (gatePos g h.choose) else .inr (y q)
  inj' q q' h := by
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · rw [← h1.choose_spec, ← h2.choose_spec, gatePos_injective g (Sum.inl_injective h)]
    · exact y.injective (Sum.inr_injective h)

omit [Fintype κ] [DecidableEq κ] in
theorem gatePlace_reg (i) : gatePlace y (gReg [gateLoc g] r i) = .inl (gatePos g i) := by
  have h : ∃ j, gReg [gateLoc g] r j = gReg [gateLoc g] r i := ⟨i, rfl⟩
  exact (dite_eq_left h).trans (congrArg (fun j => Sum.inl (gatePos g j))
    (gReg_injective _ r h.choose_spec))

omit [Fintype κ] [DecidableEq κ] in
theorem gatePlace_anc {q : GateQ g r} (h : ¬ ∃ i, gReg [gateLoc g] r i = q) :
    gatePlace y q = .inr (y q) := dite_eq_right h

omit [Fintype κ] [DecidableEq κ] in
/-- **The runs of the program of a gate** on good fault paths. -/
theorem mulVec_gateProg {Φ : Finset (Fin ((gateProg g r).n + 2))}
    (hΦ : Φ ∈ goodPaths (gcons [gateLoc g].get) (gmag [gateLoc g].get) (Fac.depth r)) (v)
    {N : Matrix (GateQ g r → F2) (GateQ g r → F2) ℂ}
    (hN : N ∈ (gateProg g r).circ.prog.data.ops (· ∈ Φ) v (List.finRange ((gateProg g r).n + 2))
      (gateProg g r).circ.m0) :
    ∃ w : (GateAnc g r → F2) → ℂ, ∀ φ, N *ᵥ regInp (gReg [gateLoc g] r) φ =
      fun τ => ((gateLoc g).mat *ᵥ φ) (τ ∘ gReg [gateLoc g] r) * w fun q => τ q.val := by
  have h1 : wordMat [gateLoc g] = (gateLoc g).mat := by simp [wordMat]
  refine exists_mulVec_regInp_eq (gReg_injective _ r) (RGate.mat_mem_unitaryGroup _) fun φ hφ => ?_
  rw [← h1]
  refine mulVec_mem_of_runsIn (S := (wordProg [gateLoc g] r).withRegister
    (gReg_injective [gateLoc g] r) φ hφ) (fun _ => injOK_true _)
    (runsIn_wordProgIn [gateLoc g] r hφ hΦ) v ?_
  exact (LocData.ops_withRd (fun _ => ()) (circOf ((wordProg [gateLoc g] r).withRegister
    (gReg_injective [gateLoc g] r) φ hφ) fun _ => injOK_true _).prog.data (· ∈ Φ) v _ _).le hN

omit [Fintype κ] [DecidableEq κ] in
/-- A wait instead of a preparation is on the same qubit. -/
theorem supp_unK {Q : Type} [DecidableEq Q] (R : Finset Q) (a : QK Q) :
    (unK R a).supp = a.supp := by
  cases a with
  | prep q =>
    rw [unK_prep]
    split_ifs <;> rfl
  | _ => rfl

omit [Fintype κ] [DecidableEq κ] in
/-- **The faults of a good fault path** are at preparations of raw magic states, which do not act on
the register. -/
theorem pos_gateProg_ne {Φ : Finset (Fin ((gateProg g r).n + 2))}
    (hΦ : Φ ∈ goodPaths (gcons [gateLoc g].get) (gmag [gateLoc g].get) (Fac.depth r)) {j}
    (hj : j ∈ Φ) (c) (i) :
    (gateProg g r).circ.prog.data.pos j c ≠ gReg [gateLoc g] r i := fun h => by
  have := nonempty_gateQ g r
  let P := (wordProg [gateLoc g] r).withRegister (gReg_injective [gateLoc g] r) ket0 ket0_norm
  have h1 : gReg [gateLoc g] r i ∈ (ofQSpec P).circ.layout.blk j :=
    mem_map.2 ⟨c, mem_univ c, h⟩
  obtain ⟨q, hq, hjq⟩ := (isInj_kindOfList_progKs_iff _ _ _).1 (hΦ.1 j hj)
  have h2 : P.layout.blk j = (wordProg [gateLoc g] r).layout.blk j := supp_unK _ _
  have h3 : P.layout.blk j = {Sum.inl q} := h2.trans (blk_prog_resetLoc _ _ hjq)
  have h5 := (congrFun (blk_ofQSpec P) j).trans h3
  obtain ⟨y, -, hy⟩ := mem_image.1 hq
  have h4 : Sum.inl (Sum.inl i) = q := Sum.inl_injective (mem_singleton.1 (h5.le h1))
  rw [← h4] at hy
  by_cases hl : (Fac.depth r).leaf y.2 = (Fac.depth r).out
  · exact Sum.inr_ne_inl (Sum.inl_injective ((ite_eq_left hl).symm.trans hy))
  · exact Sum.inr_ne_inl ((ite_eq_right hl).symm.trans hy)

/-- **The block of a gate** (Gottesman, Sections 13.3-13.5): the preparation of its ancillas, the
distillation of its magic states and the gate. -/
theorem hasBlock_gate (g : RGate κ) (r : ℕ) {a : ℕ} (ha : locU r 1 2 ≤ a) :
    HasBlock.{w} g.mat a r 1 (2 * locU r 1 2) := by
  classical
  have hle : lenG [gateLoc g] r + 2 ≤ locU r 1 2 := by
    refine (lenG_add_two_le [gateLoc g] r).trans ?_
    have h := gateAr_le g
    rw [Fintype.card_fin, locU, locU]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _
  have hQ : Fintype.card (GateQ g r) ≤ locU r 1 2 :=
    (card_GQ_le _ r).trans ((Nat.le_add_right _ _).trans hle)
  obtain ⟨y⟩ : Nonempty (GateQ g r ↪ Fin a) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hQ.trans ha)
  have hn : (gateProg g r).n = lenG [gateLoc g] r := rfl
  refine ⟨GateAnc g r ⊕ Fin ((gateProg g r).n + 2), Unit × (gateProg g r).M, inferInstance,
    inferInstance, inferInstance, inferInstance, ((), (gateProg g r).circ.m0),
    (prepData fun q : GateAnc g r => y q.val).both
      ((gateProg g r).circ.prog.data.along (gatePlace y)),
    (univ : Finset (GateAnc g r)).toList.map .inl ++ (List.finRange _).map .inr,
    {Φ | Φ.toLeft ∈ ({∅} : Set (Finset (GateAnc g r))) ∧
      Φ.toRight ∈ goodPaths (gcons [gateLoc g].get) (gmag [gateLoc g].get) (Fac.depth r)},
    LocData.nodup_both (nodup_toList _) (List.nodup_finRange _),
    LocData.mem_both (fun i => mem_toList.2 (mem_univ i)) List.mem_finRange, ?_, ?_,
    fun Φ hΦ v ψ => ?_, fun Φ hΦ i hi c b h => ?_, fun {q ω} hq hω => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [Fintype.card_sum, Fintype.card_fin, hn, two_mul]
    exact Nat.add_le_add ((Fintype.card_subtype_le _).trans hQ) hle
  · refine LocData.act_ops_both (E' := prodSub Sum.inl ψ ⊓
      zeroOn {b | ∃ q : GateAnc g r, (.inr (y q.val) : κ ⊕ Fin a) = b}) ?_ ?_
    · have h1 : ∀ m, (prepData (κ := κ) fun q : GateAnc g r => y q.val).ops
          (fun i => .inl i ∈ Φ) (fun i => v (.inl i)) (univ : Finset (GateAnc g r)).toList m =
            (prepData (κ := κ) fun q : GateAnc g r => y q.val).ops
          (fun _ => False) (fun i => v (.inl i)) (univ : Finset (GateAnc g r)).toList m := fun m =>
        LocData.ops_congr_fault _ _ _ _ fun i _ => iff_of_false (fun h => by
          have h2 : i ∈ Φ.toLeft := mem_toLeft.2 h
          rw [show Φ.toLeft = ∅ from hΦ.1] at h2
          exact notMem_empty _ h2) not_false
      rw [h1]
      refine le_inf (act_ops_prepData_le _ _ _ _ ψ) ((act_mono le_rfl le_top).trans
        ((act_ops_prepData_zeroOn _ _ _ _).trans fun x hx τ b hb => ?_))
      obtain ⟨q, hq⟩ := hb
      exact hx τ b ⟨q, mem_toList.2 (mem_univ q), hq⟩
    · refine act_le.2 fun N hN X hX => ?_
      have h1 := ((LocData.ops_along (gateProg g r).circ.prog.data (gatePlace y) _ _ _ _).trans
        (congrArg (Submodule.map _) (LocData.ops_congr_fault _ (G := (· ∈ Φ.toRight)) _ _ _
          fun i _ => mem_toRight.symm))).le hN
      obtain ⟨N, hN', rfl⟩ := h1
      obtain ⟨w, hw⟩ := mulVec_gateProg hΦ.2 _ hN'
      rw [← liftM_gateLoc g]
      refine lift_mulVec_mem_prodSub (x := gatePlace y) (gatePos_injective g) (gatePlace_reg y)
        (fun q hq => ⟨_, gatePlace_anc y hq⟩) hw hX.1 fun τ q hq hτ => ?_
      exact hX.2 τ _ ⟨⟨q, hq⟩, (gatePlace_anc y hq).symm⟩ hτ
  · rcases i with i | i
    · have h2 : i ∈ Φ.toLeft := mem_toLeft.2 hi
      rw [show Φ.toLeft = ∅ from hΦ.1] at h2
      exact notMem_empty _ h2
    · by_cases hq : ∃ i', gReg [gateLoc g] r i' = (gateProg g r).circ.prog.data.pos i c
      · obtain ⟨i', hi'⟩ := hq
        exact pos_gateProg_ne hΦ.2 (mem_toRight.2 hi) c i' hi'.symm
      · exact Sum.inr_ne_inl ((gatePlace_anc y hq).symm.trans h)
  · have hA := ampLE_wordProg.{w} [gateLoc g] r hq hω
    have hA' : AmpLE.{w} (L := Fin ((gateProg g r).n + 2)) (goodPaths (gcons [gateLoc g].get)
        (gmag [gateLoc g].get) (Fac.depth r)) (fun j => if isInj ((gateProg g r).circ.prog.sh j) =
          true then ω else q)
        ((1 + q) ^ ((gateProg g r).n + 2) * (1 + QHam.malCost r ω) ^ 1 - 1) := by
      have := nonempty_gateQ g r
      have h1 : (fun j => if isInj ((gateProg g r).circ.prog.sh j) = true then ω else q) =
          fun j => if (wordProg [gateLoc g] r).injKind j = true then ω else q := funext fun j =>
        congrArg (fun b : Bool => if b = true then ω else q)
          ((isInj_sh_ofQSpec ((wordProg [gateLoc g] r).withRegister (gReg_injective [gateLoc g] r)
            ket0 ket0_norm) j).trans (decide_eq_decide.2 (isInj_unK _ _)))
      rw [h1]
      exact hA
    have h3 := (ampLE_prepData.{w} (κ := κ) (fun q : GateAnc g r => y q.val) q ω).sum hA'
      (fun _ => rate_nonneg hq hω _) (fun _ => rate_nonneg hq hω _)
      (sub_nonneg.2 (one_le_blockCost hq hω _ _ _))
    have h4 : (fun x => if isInj (((prepData (κ := κ) fun q : GateAnc g r => y q.val).both
        ((gateProg g r).circ.prog.data.along (gatePlace y))).sh x) = true then ω else q) =
          Sum.elim (fun j => if isInj ((prepData (κ := κ) fun q : GateAnc g r => y q.val).sh j) =
            true then ω else q) fun i => if isInj ((gateProg g r).circ.prog.sh i) = true then ω
              else q := by
      funext x
      cases x <;> rfl
    rw [h4]
    refine Eq.mp (congrArg _ ?_) h3
    rw [Fintype.card_sum, Fintype.card_fin, pow_add]
    ring

end Gate

/-- **The blocks of the gates of a word**, one after another on the same ancillas. -/
theorem hasBlock_word {a r : ℕ} (ha : locU r 1 2 ≤ a) : ∀ gl : List (RGate κ),
    HasBlock.{w} (wordMat gl) a r gl.length (2 + gl.length * (2 * locU r 1 2))
  | [] => by
    have h0 : 0 < a := lt_of_lt_of_le (by unfold locU; omega) ha
    have h1 : wordMat ([] : List (RGate κ)) = 1 := by simp [wordMat]
    rw [h1, List.length_nil, Nat.zero_mul]
    exact hasBlock_one h0 r
  | g :: gl => by
    have h1 : wordMat (g :: gl) = wordMat gl * g.mat := by simp [wordMat]
    rw [h1]
    refine Eq.mp (congrArg₂ (HasBlock _ a r) ?_ ?_)
      ((hasBlock_gate g r ha).mul (hasBlock_word ha gl))
    · rw [List.length_cons, add_comm]
    · rw [List.length_cons]
      ring

end StabKit

end HilbertMB
