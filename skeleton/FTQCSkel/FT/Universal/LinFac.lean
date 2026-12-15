/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillFactory
import FTQCLean.FT.Universal.PlainComp
import FTQCSkel.FT.Universal.LinProg

/-!
# A parallel schedule of the magic-state factories

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.7.2 (the
`15`-to-`1` distillation, `r` rounds, eqs. (14.58) to (14.60)) and Theorem 10.4 (size
`O(T polylog (T / ε))`, wait locations included, Definition 10.1).

The factory `Fac.depth (r + 1)` runs fifteen copies of `Fac.depth r` and then the
distillation gadget `DistillCircuit.prog` (`245` locations). The copies act on disjoint qubits
and read only their own records, so they run side by side; the gadget runs one location per
step after them. The factory of depth `r` takes `245 r` steps, its output qubit is touched
only in the last `245` of them, and the spans of its qubits sum to at most `750 (15 ^ r - 1)`:
the qubits of a round wait at most `374` steps (the output of a copy, until the gadget reads
it), so the number of wait locations of a factory is linear in its number of locations.

## Main definitions

* `FProg.gT`: the step of a location of the gadget (its position in the gadget).
* `FProg.facTime`: the steps of the factory of depth `r`.

## Main statements

* `FProg.facTime_lt`, `FProg.opSched_facTime`: the factory runs in `245 r` steps, with a valid
  schedule.
* `FProg.le_facTime_of_out`: the output qubit is touched only in the last round.
* `FProg.sum_opSpan_facTime_le`: the spans of the qubits of the factory.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower DistillTower DistillCircuit

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- **The step of a location of the distillation gadget**: its position in
`DistillCircuit.prog` (stages `0` to `11` of `15`, `5`, `5`, `75`, `15`, `15`, `15`, `15`, `75`,
`4`, `4`, `2` locations). -/
noncomputable def gT : DL → ℕ
  | .prepC p => idx p
  | .prepI i => 15 + i.val
  | .hadI i => 20 + i.val
  | .fan i p => 25 + 15 * i.val + idx p
  | .tel p => 100 + idx p
  | .mz p => 115 + idx p
  | .sc p => 130 + idx p
  | .sd p => 145 + idx p
  | .unfan i p => 160 + 15 * i.val + idx p
  | .hadT k => 235 + k.val
  | .ms k => 239 + k.val
  | .zc k => 243 + k.val

/-- The gadget takes `245` steps. -/
theorem gT_lt (d : DL) : gT d < 245 := by
  cases d with
  | prepC p => have := idx_lt p; simp only [gT]; omega
  | prepI i => have := i.isLt; simp only [gT]; omega
  | hadI i => have := i.isLt; simp only [gT]; omega
  | fan i p => have := i.isLt; have := idx_lt p; simp only [gT]; omega
  | tel p => have := idx_lt p; simp only [gT]; omega
  | mz p => have := idx_lt p; simp only [gT]; omega
  | sc p => have := idx_lt p; simp only [gT]; omega
  | sd p => have := idx_lt p; simp only [gT]; omega
  | unfan i p => have := i.isLt; have := idx_lt p; simp only [gT]; omega
  | hadT k => have := k.isLt; simp only [gT]; omega
  | ms k => have := k.isLt; simp only [gT]; omega
  | zc k => have := k.isLt; simp only [gT]; omega

/-- **The steps of the factory of depth `r`**: the fifteen copies of depth `r - 1` side by
side at their own steps, then the gadget one location per step from the step `245 (r - 1)`. -/
noncomputable def facTime : ∀ r, (Fac.depth r).L → ℕ
  | 0 => fun _ => 0
  | r + 1 => fun l =>
    (Sum.elim (fun pl => facTime r pl.2) (fun d => 245 * r + gT d) :
      {x : Fin 4 → ZMod 2 // x ≠ 0} × (Fac.depth r).L ⊕ DL → ℕ) l

/-- **The factory of depth `r` runs in `245 r` steps.** -/
theorem facTime_lt : ∀ (r : ℕ) (l : (Fac.depth r).L), facTime r l < 245 * r
  | 0, l => (l : Empty).elim
  | r + 1, .inl pl => by
    have := facTime_lt r pl.2
    change facTime r pl.2 < 245 * (r + 1)
    omega
  | r + 1, .inr d => by
    have := gT_lt d
    change 245 * r + gT d < 245 * (r + 1)
    omega

/-! ### The schedule -/

/-- **The steps of the gadget along its labels** are `0, 1, …, 244`. -/
theorem map_gT_labs : labs.map gT = List.range 245 := by
  simp only [labs, List.map_append, List.map_map, List.map_flatMap, Function.comp_def, gT, idx,
    Equiv.symm_apply_apply]
  decide +kernel

/-- **The steps of the gadget increase along its program.** -/
theorem pairwise_gT_prog {R : Type} :
    (DistillCircuit.prog : List (DL × Op (DQ R))).Pairwise fun x y => gT x.1 < gT y.1 := by
  rw [← List.pairwise_map (f := Prod.fst) (R := fun a b => gT a < gT b), map_fst_prog,
    ← List.pairwise_map (f := gT) (R := (· < ·)), map_gT_labs]
  exact List.pairwise_lt_range

/-- **The gadget touches a magic input only at the stages `4` and `5`**, before its step
`130`. -/
theorem gT_lt_of_mag_mem {R : Type} {x : DL × Op (DQ R)} (hx : x ∈ DistillCircuit.prog)
    {p : Q15} (hp : DQ.mag p ∈ x.2.supp) : gT x.1 < 130 := by
  simp only [DistillCircuit.prog, st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11,
    layerL, fanL, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
    true_and] at hx
  rcases hx with ((((((((((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨i, k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) |
    ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨i, k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩ <;>
    simp only [gT, idx, Equiv.symm_apply_apply] <;> (try omega) <;>
    (try (simp only [fanOp] at hp; split_ifs at hp)) <;> simp [Op.supp] at hp

section Step

variable (F : Fac)

/-- The qubits of a location of the copy `p` are the images of the qubits of the location of
the factory. -/
theorem supp_map_subQ (p : Q15) (op : Op F.Q) :
    (op.map (subQ F p) (subQ_injective F p)).supp = op.supp.map (subQ F p) := by
  cases op <;> rfl

/-- **A location of the next round on the qubit `u`**: a location of a copy `p`, and then `u`
is the image of a qubit of the location of the factory, or a location of the gadget. -/
theorem mem_stepProg_supp {x : (Q15 × F.L ⊕ DL) × Op (DQ (Q15 × F.Q))} (hx : x ∈ stepProg F)
    {u : DQ (Q15 × F.Q)} (hu : u ∈ x.2.supp) :
    (∃ p, ∃ y ∈ F.prog, ∃ q ∈ y.2.supp, x.1 = .inl (p, y.1) ∧ u = subQ F p q) ∨
      ∃ y ∈ (DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q)))), x.1 = .inr y.1 ∧
        u ∈ y.2.supp := by
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_flatMap, subProg, List.mem_map] at hx
    obtain ⟨k, -, y, hy, rfl⟩ := hx
    rw [supp_map_subQ] at hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact Or.inl ⟨ptE k, y, hy, q, hq, rfl, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Or.inr ⟨y, hy, rfl, hu⟩

/-- **The flag of a location of a copy reads only the records of its copy**, and inside the copy
only what the flag of the factory reads. -/
theorem phIndep_stepPh_inl {p p' : Q15} {l l' : F.L} (h : p = p' → PhIndep F.ph l l') :
    PhIndep (stepPh F) (.inl (p, l)) (.inl (p', l')) := by
  intro κ κ' hκ
  change F.ph (fun w => κ (.inl (p', w))) l' = F.ph (fun w => κ' (.inl (p', w))) l'
  by_cases hp : p = p'
  · subst hp
    exact h rfl _ _ fun w hw => hκ _ fun e => hw (Prod.mk.inj (Sum.inl_injective e)).2
  · exact congrArg (F.ph · l') (funext fun w =>
      hκ _ fun e => hp (Prod.mk.inj (Sum.inl_injective e)).1.symm)

/-- **The schedule of one more round**: the copies at the steps of a schedule of the factory
ending before the step `T`, the gadget one location per step from the step `T`. -/
theorem opSched_step {θ : F.L → ℕ} {T : ℕ} (hθ : OpSched F.ph θ F.prog) (hT : ∀ l, θ l < T) :
    OpSched (stepPh F) (Sum.elim (fun pl => θ pl.2) fun d => T + gT d) (stepProg F) := by
  unfold OpSched stepProg
  rw [List.pairwise_append, List.pairwise_flatMap]
  refine ⟨⟨fun k _ => ?_, ?_⟩, ?_, ?_⟩
  · rw [subProg, List.pairwise_map]
    refine hθ.imp fun {x y} h hle => ?_
    obtain ⟨hd, h1, h2⟩ := h hle
    refine ⟨?_, phIndep_stepPh_inl F fun _ => h1, phIndep_stepPh_inl F fun _ => h2⟩
    rw [supp_map_subQ, supp_map_subQ]
    exact hd.map (subQ_injective F _)
  · refine (List.nodup_finRange 15).imp fun {k k'} hk x hx y hy _ => ?_
    have hp : ptE k ≠ ptE k' := ptE.injective.ne hk
    simp only [subProg, List.mem_map] at hx hy
    obtain ⟨x, -, rfl⟩ := hx
    obtain ⟨y, -, rfl⟩ := hy
    refine ⟨?_, phIndep_stepPh_inl F fun e => absurd e hp,
      phIndep_stepPh_inl F fun e => absurd e.symm hp⟩
    rw [supp_map_subQ, supp_map_subQ]
    intro a ha ha'
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q', -, e⟩ := List.mem_map.mp ha'
    exact hp (subQ_eq_imp F e).symm
  · rw [List.pairwise_map]
    refine pairwise_gT_prog.imp fun {x y} h hle => absurd hle ?_
    change ¬ T + gT y.1 ≤ T + gT x.1
    omega
  · intro x hx y hy hle
    simp only [List.mem_flatMap, subProg, List.mem_map] at hx hy
    obtain ⟨k, -, x, -, rfl⟩ := hx
    obtain ⟨y, -, rfl⟩ := hy
    have := hT x.1
    change T + gT y.1 ≤ θ x.1 at hle
    omega

end Step

/-- **The schedule of the factory is valid.** -/
theorem opSched_facTime (r : ℕ) :
    OpSched (Fac.depth r).ph (facTime r) (Fac.depth r).prog := by
  induction r with
  | zero => exact List.Pairwise.nil
  | succ r ih => exact opSched_step (Fac.depth r) ih (facTime_lt r)

/-- **The output qubit is touched only in the last round**: from the step `245 r` on, for the
factory of depth `r + 1`. -/
theorem le_facTime_of_out (r : ℕ) {x : (Fac.depth (r + 1)).L × Op (Fac.depth (r + 1)).Q}
    (hx : x ∈ (Fac.depth (r + 1)).prog) (hq : (Fac.depth (r + 1)).out ∈ x.2.supp) :
    245 * r ≤ facTime (r + 1) x.1 := by
  rcases mem_stepProg_supp (Fac.depth r) hx hq with ⟨p, y, -, q, -, -, e⟩ | ⟨y, -, hxy, -⟩
  · change DQ.info 0 = _ at e
    unfold subQ at e
    split_ifs at e
  · rw [hxy]
    change 245 * r ≤ 245 * r + gT y.1
    omega

/-! ### The spans -/

/-- **A bound on the steps between any two locations on `q`** bounds the span of `q`. -/
theorem opSpan_le_of_sub_le {L Q : Type} [DecidableEq L] [DecidableEq Q] (θ : L → ℕ)
    {P : List (L × Op Q)} {q : Q} {c : ℕ}
    (h : ∀ x ∈ P, ∀ y ∈ P, q ∈ x.2.supp → q ∈ y.2.supp → θ y.1 - θ x.1 ≤ c) :
    opSpan θ P q ≤ c := by
  refine Finset.sup_le fun l hl => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hl
  simp only [labelsOn, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h1 h2
  obtain ⟨x, ⟨hx, hqx⟩, ex⟩ := h1
  obtain ⟨y, ⟨hy, hqy⟩, ey⟩ := h2
  rw [← ex, ← ey]
  exact h x hx y hy hqx hqy

/-- **A window containing every step on `q`** bounds the span of `q`. -/
theorem opSpan_le_of_window {L Q : Type} [DecidableEq L] [DecidableEq Q] (θ : L → ℕ)
    {P : List (L × Op Q)} {q : Q} {a b : ℕ}
    (h : ∀ x ∈ P, q ∈ x.2.supp → a ≤ θ x.1 ∧ θ x.1 ≤ b) : opSpan θ P q ≤ b - a :=
  opSpan_le_of_sub_le θ fun x hx y hy hqx hqy => by
    have := h x hx hqx
    have := h y hy hqy
    omega

/-- **The spans of one more round**: with the copies at the steps `θ` before the step `T`, the
output of the factory touched from the step `T - 245` on, and the gadget one location per step
from the step `T`, the spans sum to at most fifteen times those of the factory plus `10490`: a
qubit `env (p, q)` keeps the span of `q`, the magic input `p` spans at most `374` steps, a code
or information qubit at most `244`. -/
theorem sum_opSpan_step (F : Fac) {θ : F.L → ℕ} {T : ℕ} (hT : ∀ l, θ l < T)
    (hout : ∀ y ∈ F.prog, F.out ∈ y.2.supp → T ≤ θ y.1 + 245) :
    ∑ q, opSpan (Sum.elim (fun pl => θ pl.2) fun d => T + gT d) (stepProg F) q ≤
      15 * ∑ q, opSpan θ F.prog q + 10490 := by
  set θ' : Q15 × F.L ⊕ DL → ℕ := Sum.elim (fun pl => θ pl.2) fun d => T + gT d with hθ'
  have hg : ∀ u : DQ (Q15 × F.Q), (∀ p q, u ≠ subQ F p q) →
      opSpan θ' (stepProg F) u ≤ 244 := by
    intro u hu
    refine (opSpan_le_of_window θ' (a := T) (b := T + 244) fun x hx hux => ?_).trans
      (by omega)
    rcases mem_stepProg_supp F hx hux with ⟨p, y, -, q, -, -, e⟩ | ⟨y, -, hxy, -⟩
    · exact absurd e (hu p q)
    · rw [hxy]
      have := gT_lt y.1
      change T ≤ T + gT y.1 ∧ T + gT y.1 ≤ T + 244
      omega
  have hmag : ∀ p, opSpan θ' (stepProg F) (.mag p) ≤ 374 := by
    intro p
    refine (opSpan_le_of_window θ' (a := T - 245) (b := T + 129) fun x hx hux => ?_).trans
      (by omega)
    rcases mem_stepProg_supp F hx hux with ⟨p', y, hy, q, hq, hxy, e⟩ | ⟨y, hy, hxy, hu⟩
    · unfold subQ at e
      split_ifs at e with hqo
      subst hqo
      rw [hxy]
      have := hT y.1
      have := hout y hy hq
      change T - 245 ≤ θ y.1 ∧ θ y.1 ≤ T + 129
      omega
    · rw [hxy]
      have := gT_lt_of_mag_mem hy hu
      change T - 245 ≤ T + gT y.1 ∧ T + gT y.1 ≤ T + 129
      omega
  have henv : ∀ e : Q15 × F.Q, opSpan θ' (stepProg F) (.env e) ≤ opSpan θ F.prog e.2 := by
    rintro ⟨p, q⟩
    have key : ∀ z ∈ stepProg F, DQ.env (p, q) ∈ z.2.supp →
        ∃ w ∈ F.prog, q ∈ w.2.supp ∧ θ' z.1 = θ w.1 := by
      intro z hz hqz
      rcases mem_stepProg_supp F hz hqz with ⟨p', w, hw, q', hq', hzw, e⟩ | ⟨w, hw, -, hu⟩
      · unfold subQ at e
        split_ifs at e
        cases e
        exact ⟨w, hw, hq', by rw [hzw]; rfl⟩
      · obtain ⟨i, hi⟩ := mem_stage_of_mem_prog hw
        exact absurd rfl (supp_ne_env_stage i w hi _ hu (p, q))
    refine opSpan_le_of_sub_le θ' fun x hx y hy hqx hqy => ?_
    obtain ⟨x', hx', hqx', ex⟩ := key x hx hqx
    obtain ⟨y', hy', hqy', ey⟩ := key y hy hqy
    rw [ex, ey]
    exact sub_le_opSpan θ hx' hy' hqx' hqy'
  have hc : Fintype.card Q15 = 15 := by
    rw [← Fintype.card_congr ptE, Fintype.card_fin]
  have hsum : ∀ f : DQ (Q15 × F.Q) → ℕ, ∑ q, f q = (∑ p, f (.code p) + ∑ p, f (.mag p)) +
      (∑ i, f (.info i) + ∑ e, f (.env e)) := fun f => by
    rw [← Fintype.sum_equiv (dqEquiv _).symm _ _ fun _ => rfl, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  calc ∑ q, opSpan θ' (stepProg F) q
      ≤ (∑ _p : Q15, 244 + ∑ _p : Q15, 374) +
          (∑ _i : Fin 5, 244 + ∑ e : Q15 × F.Q, opSpan θ F.prog e.2) := by
        rw [hsum]
        refine add_le_add (add_le_add (Finset.sum_le_sum fun p _ => hg _ fun p' q e => ?_)
          (Finset.sum_le_sum fun p _ => hmag p)) (add_le_add
            (Finset.sum_le_sum fun i _ => hg _ fun p' q e => ?_)
            (Finset.sum_le_sum fun e _ => henv e))
        · unfold subQ at e
          split_ifs at e
        · unfold subQ at e
          split_ifs at e
    _ = 15 * ∑ q, opSpan θ F.prog q + 10490 := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, hc, Fintype.card_fin, smul_eq_mul]
        ring

/-- **The output qubit of the factory of depth `r`** is touched only from the step
`245 (r - 1)` on. -/
theorem le_facTime_add_of_out : ∀ (r : ℕ) {x : (Fac.depth r).L × Op (Fac.depth r).Q},
    x ∈ (Fac.depth r).prog → (Fac.depth r).out ∈ x.2.supp → 245 * r ≤ facTime r x.1 + 245
  | 0, _, hx, _ => absurd hx List.not_mem_nil
  | r + 1, _, hx, hq => by
    have := le_facTime_of_out r hx hq
    omega

/-- **The spans of the factory of depth `r`** sum to at most `750 (15 ^ r - 1)`. -/
theorem sum_opSpan_facTime_le (r : ℕ) :
    ∑ q, opSpan (facTime r) (Fac.depth r).prog q + 750 ≤ 750 * 15 ^ r := by
  induction r with
  | zero =>
    have h : ∀ q, opSpan (facTime 0) (Fac.depth 0).prog q = 0 := fun q =>
      Nat.le_zero.mp (opSpan_le_of_sub_le _ fun x hx => absurd hx List.not_mem_nil)
    simp [h]
  | succ r ih =>
    have h : ∑ q, opSpan (facTime (r + 1)) (Fac.depth (r + 1)).prog q ≤
        15 * ∑ q, opSpan (facTime r) (Fac.depth r).prog q + 10490 :=
      sum_opSpan_step (Fac.depth r) (facTime_lt r) fun y hy hq => le_facTime_add_of_out r hy hq
    rw [pow_succ]
    generalize 15 ^ r = t at ih
    omega

end FProg

end MemTower

end HilbertMB
