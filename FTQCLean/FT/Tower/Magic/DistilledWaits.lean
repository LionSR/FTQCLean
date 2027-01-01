/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistilledNoise
import FTQCLean.FT.Tower.Scheduling.TimedTower

/-!
# Distilled magic states in the Steane tower with all its waits

`FTQCLean.FT.Tower.Magic.DistilledOutput` and `FTQCLean.FT.Tower.Magic.DistilledNoise` describe the
output of the Steane tower over factories of magic states and a consumer. There the waits are not
listed. Here every qubit has a location in every time step from its first to its last location, and
all of them can be faulty.

## Main statements

* `STower.InjCircuit.Layers.timed`: a circuit in layers with its waits and its schedule.
  `tight_timed`: it has no unlisted waits. `lag_timed`: a gate that depends on outcomes acts more
  than four steps after them.
* `DistillTower.Consumer.EndWaits.timed`: the factories and the consumer, with their waits.
* `DistillTower.Consumer.EndWaits.timed_out` (**the output of the tower with distilled magic states
  and with all waits**): the statement of `DistillTower.Consumer.distilled_out` for this tower.
* `DistillTower.Consumer.isNearLS_timed`: its noise.

## Restrictions

* Pauli faults that are fixed before the circuit runs.
* The classical computation has no faults. Its time is not analysed: by
  `STower.TInj.Lag.tower` it has more than `270 ^ k` steps in the tower with `k` levels.
* The locations of the factories and of the consumer act one after another.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4 and 14.7; *Fault-Tolerant Quantum Computation with Constant
Overhead*, `arXiv:1310.2984v3`, Section 5. The sources do not write out this statement.
-/

open Finset Matrix

open scoped ComplexOrder

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags DecodingNoise

namespace InjCircuit.Layers

variable {R I J : Type} {rJ : J → ℕ} {X : InjCircuit R I rJ} (Y : X.Layers)

/-- **A circuit in layers with all its waits, and its schedule.** -/
noncomputable def timed : TInj R I rJ where
  X := Y.fill
  tm := fillT Y.Ls
  tE := 5 * (Y.Ls.length - 1) + 4
  inp i r h := X.wl_ne_last i r (Sum.inl_injective h)

/-- There are no unlisted waits. -/
theorem tight_timed : Y.timed.Tight where
  gaps := gaps_fillP Y.nodup Y.disj
  last i := by
    have h := Y.last i
    change 5 * layerOf Y.Ls (X.regs.last i) + 4 = 5 * (Y.Ls.length - 1) + 4
    omega

/-- **A gate that depends on outcomes acts more than four steps after them.** -/
theorem lag_timed : Y.timed.Lag 4 := by
  have h1 : ∀ s : Y.fill.C.L, ∃ j : ℕ, Y.fillRk s = Y.ρ j ∧ 5 * j ≤ fillT Y.Ls s ∧
      fillT Y.Ls s ≤ 5 * j + 4 ∧ ∀ l, s = Sum.inl l → fillT Y.Ls s = 5 * j + 4 := fun s => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Y.fillC.complete s)
    obtain ⟨j, hy⟩ := mem_fillP.1 hy
    have h2 := fillT_slot Y.nodup hy
    refine ⟨j, Y.fillRk_slot hy, h2.1, by omega, fun l hl => ?_⟩
    rcases mem_fillSlot.1 hy with ⟨x, hx, rfl⟩ | ⟨i, q, e, rfl⟩
    · simp only [fillT, Sum.elim_inl, layerOf_eq Y.nodup hx]
    · cases hl
  rintro (s | s) ⟨κ, κ', hd⟩ t ht
  · obtain ⟨i, h2, -, -, h3⟩ := h1 (Sum.inl s)
    obtain ⟨j, h4, -, h5, -⟩ := h1 t
    have h6 : Y.ρ j < Y.ρ i := h4 ▸ h2 ▸ ht
    have h7 : j < i := by
      by_contra h
      exact absurd h6 (not_lt.2 (Y.mono (not_lt.1 h)))
    have h8 := h3 s rfl
    change fillT Y.Ls t + 4 < fillT Y.Ls (Sum.inl s)
    omega
  · exact absurd ⟨rfl, rfl⟩ hd

/-- **The output of a simulation of a circuit with its waits**, if no added wait fails (as
`Sim.phys_out`). -/
theorem phys_out [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {σ : Matrix (R → F2) (R → F2) ℂ} {Z : InjCircuit R I rJ} (S : Sim Y.fill Z) (hσ : IsDensity σ)
    {Φ : Finset Z.C.L} {F : Z.C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    (hw : ∀ k, Sum.inr k ∉ S.fail Φ) :
    ∃ (G : (J → Bool) → X.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      (∀ κ l, Sum.inl l ∉ S.fail Φ → G κ l = 0) ∧ X.CausalF G ∧
      (∀ κ i, ¬ S.hit i Φ → (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      ∀ a a' : I → Bool, ∑ r, Z.physVal σ F a a' r =
        ∑ κ, F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).outValI (embed X.ι σ) (G κ) (opI X.o a a') s := by
  obtain ⟨G, e, h1, h2, h3, h4⟩ := S.phys_out hσ hF
  exact ⟨fun κ => G κ ∘ Sum.inl, e, fun κ l => h1 κ _, fun κ κ' l => h2 κ κ' (Sum.inl l), h3,
    fun a a' => (h4 a a').trans (sum_congr rfl fun κ _ => congrArg (_ * ·)
      (Y.sum_corrected_fill κ _ (fun k => h1 κ _ (hw k)) _
        fun s => if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0))⟩

end InjCircuit.Layers

end STower

namespace DistillTower

open STower STower.InjCircuit CSSTower MTower MInj DecodingNoise MagicTwirl ATower
  ConstantOverheadTeleport

namespace Consumer

variable {Rm I : Type} [Fintype Rm] [DecidableEq Rm] [Fintype I] [DecidableEq I]
  (D : Consumer Rm I) (F : Fac)

/-- **A consumer that ends with the waits on its outputs.** -/
structure EndWaits where
  /-- The program before the waits. -/
  P : List (D.A.C.L × Op D.A.C.Q)
  prog : P ++ (univ : Finset I).toList.map (fun i => (D.regs.last i, .wait (D.o i))) = D.A.C.prog
  rk_le : ∀ i l, D.A.rk l ≤ D.A.rk (D.regs.last i)

variable {D} (W : D.EndWaits)

/-- A location of the consumer, among those of the factories and the consumer. -/
def liftC (x : D.A.C.L × Op D.A.C.Q) :
    ((Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ D.A.C.L)) × Op (D.A.C.Q ⊕ (Rm × F.Q)) :=
  (Sum.inr (Sum.inr x.1), x.2.map Sum.inl Sum.inl_injective)

/-- The waits on the raw magic states, and the factories. -/
noncomputable def facProg (D : Consumer Rm I) :
    List (((Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ D.A.C.L)) × Op (D.A.C.Q ⊕ (Rm × F.Q))) :=
  (waitPre (leafQ D.A D.M F)).prog.map (fun x => (Sum.inl x.1, x.2)) ++
    ((List.finRange (Fintype.card Rm)).flatMap (facBlk D.A D.M F)).map
      fun x => (Sum.inr x.1, x.2)

omit [Fintype I] [DecidableEq I] in
theorem distilled_prog (D : Consumer Rm I) :
    facProg F D ++ D.A.C.prog.map (liftC F) = (D.distilled F).C.prog := by
  have h : (compC D.A D.M F).prog.map (fun x => ((Sum.inr x.1 :
      (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ D.A.C.L)), x.2)) =
        ((List.finRange (Fintype.card Rm)).flatMap (facBlk D.A D.M F)).map
          (fun x => (Sum.inr x.1, x.2)) ++ D.A.C.prog.map (liftC F) :=
    List.map_append.trans (congrArg _ List.map_map)
  exact (List.append_assoc _ _ _).trans (congrArg (_ ++ ·) h.symm)

/-- The factories and the consumer in layers. -/
noncomputable def EndWaits.layers : (D.distilled F).Layers :=
  .ofWaits (D.distilled F) (facProg F D ++ W.P.map (liftC F))
    ((List.append_assoc _ _ _).trans ((congrArg (facProg F D ++ ·) (((congrArg _
      (List.map_map (g := liftC F)).symm).trans List.map_append.symm).trans
        (congrArg (List.map (liftC F)) W.prog))).trans (distilled_prog F D)))
    (fun i => by
      refine le_antisymm ((D.distilled F).le_top _) (Finset.sup_le ?_)
      rintro (y | ⟨r, l⟩ | l) -
      · exact Nat.zero_le _
      · have h1 := F.rk_lt l
        have h2 := Nat.mul_le_mul_right F.D (eR (Rm := Rm) r).isLt
        rw [Nat.succ_mul] at h2
        refine Nat.add_le_add_right (?_ : (eR (Rm := Rm) r).val * F.D + F.rk l ≤
          Fintype.card Rm * F.D + D.A.rk (D.regs.last i)) 1
        omega
      · exact Nat.add_le_add_right (Nat.add_le_add_left (W.rk_le i l) _) 1)

/-- **The factories and the consumer with all their waits**, and their schedule. -/
noncomputable def EndWaits.timed : TInj (Rm × F.Lv) I (compW D.A D.M F).rk := (W.layers F).timed

/-- **The sets of locations whose failure can spoil the output**: those of `malSet`, and every
single added wait. -/
noncomputable def EndWaits.malSet : Finset (Finset (W.timed F).X.C.L) :=
  (DistillTower.malSet D.A D.M F).image (fun S => S.image Sum.inl) ∪
    univ.image fun k : FillLab (W.layers F).Ls => {Sum.inr k}

/-- **The output state of the tower with distilled magic states and with all its waits.** The
statement is that of `Consumer.distilled_out`, for the tower in which every qubit has a location in
every time step from its first to its last location (`TInj.Tight.tower`). The faults `E` can be at
all of them. If the locations that fail contain no set of `EndWaits.malSet`, then the output,
corrected as the record says, is a mixture of outputs of the consumer on **perfect** magic states,
each with a Pauli error. The error of the output `i` is zero unless there is a fault next to it. -/
theorem EndWaits.timed_out (k : ℕ) {Φ : Finset ((W.timed F).tower k).X.C.L}
    {E : ((W.timed F).tower k).X.C.L → Fault} (hF : ∀ s, s ∉ Φ → E s = 0)
    (hm : ∀ S ∈ W.malSet F, ¬ S ⊆ ((W.timed F).sim k).fail Φ) :
    ∃ (c : (Rm × F.L → Bool) → ℝ)
      (e : (Rm × F.L → Bool) → (D.A.C.L → Bool) → (I → Bool) × (I → Bool)),
      (∀ mf, 0 ≤ c mf) ∧ ∑ mf, c mf = 1 ∧
      (∀ mf s i, ¬ ((W.timed F).sim k).hit i Φ →
        (e mf s).1 i = false ∧ (e mf s).2 i = false) ∧
      ∀ a a' : I → Bool,
        ∑ r, ((W.timed F).tower k).X.physVal sigmaT E a a' r =
          ∑ mf, (c mf : ℂ) * ∑ s, F2.sign ℂ (F2.ofBool (sgnI (e mf s + D.cor s) a a')) * D.ideal a
            a' s := by
  classical
  set S := (W.timed F).sim k
  obtain ⟨G, e, h1, h0, h2, h3⟩ := (W.layers F).phys_out S isDensity_sigmaT hF fun k' h =>
    hm {Sum.inr k'} (mem_union_right _ (mem_image_of_mem _ (mem_univ k')))
      (singleton_subset_iff.2 h)
  obtain ⟨E₀, hconst, hE, hB⟩ := faults_good D.A D.M F
    (Φ := (S.fail Φ).preimage Sum.inl Sum.inl_injective.injOn) (G := G)
    (fun κ l hl => h1 κ _ fun h => hl (mem_preimage.2 h))
    (fun κ κ' y => h0 κ κ' (Sum.inl y) fun i hi => absurd hi (Nat.not_lt_zero _))
    fun S' hS' h => hm _ (mem_union_left _ (mem_image_of_mem _ hS'))
      (image_subset_iff.2 fun l hl => mem_preimage.1 (h hl))
  obtain ⟨c, h4, h5, h6⟩ := comp_out D.A D.M F D.oinj E₀ hE hB
  refine ⟨c, fun mf s => e (recOf D.A D.M F mf s), h4, h5, fun mf s i hi => h2 _ i hi,
    fun a a' => ?_⟩
  refine (h3 a a').trans (Eq.trans (sum_congr rfl fun κ _ => ?_) (h6 (fun κ =>
    F2.sign ℂ (F2.ofBool (sgnI (e κ + D.cor (κ ∘ Sum.inr ∘ Sum.inr)) a a'))) a a'))
  rw [hconst κ]
  refine (congrArg (F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) * ·) (sum_diag κ _ _)).trans ?_
  refine (mul_assoc _ _ _).symm.trans (congrArg (· * _) ?_)
  rw [sgnI_add, bf_add, F2.sign_add]
  rfl

/-! ### The noise -/

/-- **The sets of faults that can spoil the output.** -/
noncomputable def EndWaits.common (k : ℕ) : Finset (Finset ((W.timed F).tower k).X.C.L) :=
  (W.malSet F).biUnion (graft ((W.timed F).sim k).mal)

/-- **The weight of a failure** of the tower with `k` levels, distilled magic states and all waits,
for the rate `p`. The first term is for all locations of the factories and of the consumer, the
second is for the raw magic states. -/
noncomputable def EndWaits.failWeight (k : ℕ) (p : ℝ) : ℝ :=
  Fintype.card (W.timed F).X.C.L * (TInj.waitThreshold * (p / TInj.waitThreshold) ^ 2 ^ k) +
    Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (38916 * p) ^ 2 ^ F.dep)

theorem EndWaits.mass_common_le (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ TInj.waitThreshold / 2) :
    familyWeight (fun _ => p) (W.common F k) ≤ W.failWeight F k p := by
  have hT := TInj.waitThreshold_pos
  obtain ⟨h1, h2⟩ := (W.timed F).mass_mal_le k (p := fun _ => p) (c := p) (ω := p) (fun _ => hp0)
    hp0 hp (fun _ _ => le_rfl) fun _ => le_rfl
  set q : (W.timed F).X.C.L → ℝ := fun l => familyWeight (fun _
      => p) (((W.timed F).sim k).mal l) with hq
  set c := TInj.waitThreshold * (p / TInj.waitThreshold) ^ 2 ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  have h0 : ∀ l, 0 ≤ q l := fun l => familyWeight_nonneg (fun _ => hp0) _
  have h3 : familyWeight (fun _ => p) (W.common F k) ≤ familyWeight q (W.malSet F) :=
    (familyWeight_biUnion_le (fun _ => hp0) _ _).trans
      (sum_le_sum fun M _ => familyWeight_graft_le (fun _ => hp0) _ M)
  refine h3.trans ((sum_union_le_of_nonneg (fun S => prod_nonneg fun l _ => h0 l) _ _).trans ?_)
  have h4 : familyWeight q ((DistillTower.malSet D.A D.M F).image fun S => S.image Sum.inl) =
      familyWeight (q ∘ Sum.inl) (DistillTower.malSet D.A D.M F) :=
          familyWeight_image_comp Sum.inl_injective q _
  have h5 := sum_malSet_le D.A D.M F (q := q ∘ Sum.inl) (c := c) (ω := 38916 * p)
    (fun l => h0 _) hc0 (fun l => h1 _ fun r h => Sum.inr_ne_inl (Sum.inl_injective h))
    (fun y => (h2 y).trans (by linarith)) (by positivity)
  have h6 : ∑ S ∈ univ.image (fun k : FillLab (W.layers F).Ls =>
      ({Sum.inr k} : Finset (W.timed F).X.C.L)), ∏ l ∈ S, q l ≤
        Fintype.card (FillLab (W.layers F).Ls) * c := by
    refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => h0 _).trans ?_
    refine (sum_le_card_nsmul _ _ c fun k' _ => ?_).trans (by rw [card_univ, nsmul_eq_mul])
    refine (prod_singleton _ _).trans_le (h1 _ fun r h => Sum.inr_ne_inl h)
  refine (add_le_add (h4.le.trans h5) h6).trans (le_of_eq ?_)
  have h7 : Fintype.card (W.timed F).X.C.L = Fintype.card (compW D.A D.M F).C.L +
      Fintype.card (FillLab (W.layers F).Ls) := Fintype.card_sum
  rw [EndWaits.failWeight, h7]
  push_cast
  ring

open Classical in
/-- **The noise of factories with distilled magic states and all their waits.** The statement is
that of `isNearLS_distilled`, for `p ≤ waitThreshold / 2`. The places with an error are local
stochastic of rate `(c + 1777164 a) p`, up to the sum of the failure weights. -/
theorem isNearLS_timed {τ X P : Type} {Rm J : τ → Type} [Fintype τ] [DecidableEq τ]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [∀ t, Fintype (Rm t)]
    [∀ t, DecidableEq (Rm t)] [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
    {T : ∀ t, Consumer (Rm t) (J t)} (W : ∀ t, (T t).EndWaits) (F : τ → Fac) (k : ℕ)
    {μ : Finset (X ⊕ Σ t, (((W t).timed (F t)).tower k).X.C.L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ TInj.waitThreshold / 2)
    (d : X → P) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c) {f : (Σ t, J t) → P}
    {a : ℕ} (hf : ∀ r, #{j | f j = r} ≤ a)
    (out : Finset (X ⊕ Σ t, (((W t).timed (F t)).tower k).X.C.L) → Finset P)
    (hout : ∀ Φ, (∀ t, ∀ S ∈ (W t).malSet (F t),
        ¬ S ⊆ (((W t).timed (F t)).sim k).fail (inPart Φ t)) → ∀ r ∈ out Φ,
      (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨
        ∃ j, f j = r ∧ (((W j.1).timed (F j.1)).sim k).hit j.2 (inPart Φ j.1)) :
    IsNearLS (fiberWeight out μ) (fun _ => (c + a * 1777164) * p)
      (∑ t, (W t).failWeight (F t) k p) := by
  refine (isNearLS_parts (fun t => (W t).common (F t) k)
    (fun t j => (((W t).timed (F t)).sim k).wit j)
    (fun t j => (((W t).timed (F t)).tower k).X.regs.reg j)
    (fun t => (((W t).timed (F t)).tower k).X.regs.disjoint)
    (fun t j => (((W t).timed (F t)).sim k).wit_reg j) (ρ := 1777164 * p) hw hp0 (by positivity)
    (fun t => (W t).mass_common_le (F t) k hp0 hp)
    (fun t j => ((W t).timed (F t)).mass_wit_le j k hp0 hp) d hd hf out
    fun Φ hΦ r hr => ?_).mono (fun _ => by rw [add_mul, mul_assoc]) le_rfl
  refine (hout Φ (fun t S hS h => ?_) r hr).imp_right fun ⟨j, hj, h⟩ => ⟨j, hj, ?_⟩
  · obtain ⟨N, hN, h1⟩ := (((W t).timed (F t)).sim k).exists_graft h
    exact hΦ t N (mem_biUnion.2 ⟨S, hS, hN⟩) h1
  · exact (((W j.1).timed (F j.1)).sim k).exists_wit j.2 _ h

open Classical in
/-- **The places that can have an error**, for the faults `Φ`: as `errPlaces`, for the factories
with all their waits. -/
noncomputable def errPlacesW {τ X P : Type} {Rm J : τ → Type} [DecidableEq τ] [DecidableEq X]
    [Fintype P] [∀ t, Fintype (Rm t)] [∀ t, DecidableEq (Rm t)] [∀ t, Fintype (J t)]
    [∀ t, DecidableEq (J t)] {T : ∀ t, Consumer (Rm t) (J t)} (W : ∀ t, (T t).EndWaits)
    (F : τ → Fac) (k : ℕ) (d : X → P) (f : (Σ t, J t) → P)
    (Φ : Finset (X ⊕ Σ t, (((W t).timed (F t)).tower k).X.C.L)) : Finset P :=
  univ.filter fun r => (∃ t, ∃ S ∈ (W t).malSet (F t),
      S ⊆ (((W t).timed (F t)).sim k).fail (inPart Φ t)) ∨
    (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨
      ∃ j, f j = r ∧ (((W j.1).timed (F j.1)).sim k).hit j.2 (inPart Φ j.1)

/-- The noise of `errPlacesW`: see `isNearLS_timed`. -/
theorem isNearLS_errPlacesW {τ X P : Type} {Rm J : τ → Type} [Fintype τ] [DecidableEq τ]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [∀ t, Fintype (Rm t)]
    [∀ t, DecidableEq (Rm t)] [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
    {T : ∀ t, Consumer (Rm t) (J t)} (W : ∀ t, (T t).EndWaits) (F : τ → Fac) (k : ℕ)
    {μ : Finset (X ⊕ Σ t, (((W t).timed (F t)).tower k).X.C.L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ TInj.waitThreshold / 2)
    (d : X → P) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c) {f : (Σ t, J t) → P}
    {a : ℕ} (hf : ∀ r, #{j | f j = r} ≤ a) :
    IsNearLS (fiberWeight (errPlacesW W F k d f) μ) (fun _ => (c + a * 1777164) * p)
      (∑ t, (W t).failWeight (F t) k p) :=
  isNearLS_timed W F k hw hp0 hp d hd hf _ fun _ hΦ _ hr =>
    (by simpa only [errPlacesW, mem_filter, mem_univ, true_and] using hr :
      (∃ t, ∃ S ∈ (W t).malSet (F t), S ⊆ _) ∨ _).resolve_left
        fun ⟨t, S, hS, hs⟩ => hΦ t S hS hs

omit [DecidableEq I] in
/-- **The size of the factories and the consumer with their waits.** -/
theorem EndWaits.card_timed_le : Fintype.card (W.timed F).X.C.L ≤
    21 * Fintype.card (compW D.A D.M F).C.L ^ 2 := by
  have h1 : Fintype.card (W.timed F).X.C.L = Fintype.card (compW D.A D.M F).C.L +
      Fintype.card (FillLab (W.layers F).Ls) := Fintype.card_sum
  have h2 := (W.layers F).card_fillLab_le
  have h3 : (W.layers F).Ls.length ≤ Fintype.card (compW D.A D.M F).C.L + 1 :=
    Layers.length_ofWaits _ _ _ _
  replace h2 : Fintype.card (FillLab (W.layers F).Ls) ≤ (W.layers F).Ls.length * 5 *
    (2 * Fintype.card (compW D.A D.M F).C.L) := h2
  have h4 := Nat.mul_le_mul_right (5 * (2 * Fintype.card (compW D.A D.M F).C.L)) h3
  have h5 : Fintype.card (compW D.A D.M F).C.L ≤ Fintype.card (compW D.A D.M F).C.L ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  rw [h1]
  nlinarith

end Consumer

end DistillTower
