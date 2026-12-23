/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Memory

/-!
# The gates that produce the selector's inputs

Control of the selector by one configuration, commutation of output operators with the last gate on
each wire, and the incidence between selector faults and those gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

/-!
## Absorbing local output operators at the actual last occurrences
-/

section

variable {d' : Hardware G J} {h : J → Bool}

theorem absorb_bank (u : Net G J A B) {L : Pull Q A B} (hl : L ∈ u.full d' h)
    (X Y : B → Mat Q Q) (hx : ∀ b, u.struck h b = false → X b = 1)
    (hy : ∀ b, u.struck h b = false → Y b = 1) :
    L.comp (sandwich (bank X) (bank Y)) ∈ u.full d' h := by
  induction u with
  | gate j g =>
    by_cases hj : h j = true
    · rw [Net.full, ite_eq_left hj]
      exact Submodule.mem_top
    have he := Bool.eq_false_iff.mpr hj
    rw [funext fun i => hx i he, funext fun i => hy i he, bank_one,
      sandwich_one, LinearMap.comp_id]
    exact hl
  | thenDo u v _ hv =>
    have he : (u.thenDo v).full d' h ≤ ((u.thenDo v).full d' h).comap
        (cascade.flip (sandwich (bank X) (bank Y))) := by
      apply paired_le
      intro M hm N hn
      exact Net.full_seq hm (hv hn X Y hx hy)
    exact he hl
  | both u v hu hv =>
    have he : (u.both v).full d' h ≤ ((u.both v).full d' h).comap
        (cascade.flip (sandwich (bank X) (bank Y))) := by
      apply paired_le
      intro M hm N hn
      have hU := hu hm (fun b => X (.inl b)) (fun b => Y (.inl b))
        (fun b => hx (.inl b)) (fun b => hy (.inl b))
      have hV := hv hn (fun b => X (.inr b)) (fun b => Y (.inr b))
        (fun b => hx (.inr b)) (fun b => hy (.inr b))
      have he := Net.full_both hU hV
      rw [pullPair_comp, pullPair_sandwich] at he
      rw [bank_side X, bank_side Y]
      exact he
    exact he hl
  | wires u i o hu =>
    obtain ⟨L, hl, rfl⟩ := hl
    have hU := hu hl (X ∘ o.symm) (Y ∘ o.symm)
      (fun b hb => hx _ (by rw [Net.struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
      (fun b hb => hy _ (by rw [Net.struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
    have he := Net.full_wires i o hU
    rw [realign_comp i o o, realign_sandwich, rename_bank, rename_bank] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    exact he

theorem absorb (u : Net G J A B) {L : Pull Q A B} (hl : L ∈ u.full d' h)
    {s : B → Bool} (hs : ∀ b, u.struck h b = false → s b = false)
    {M N : Act Q B B} (hm : M ∈ onMask s Q) (hn : N ∈ onMask s Q) :
    L.comp (sandwich M N) ∈ u.full d' h := by
  refine sandwich_left N ?_ hm
  rintro _ ⟨X, hx, rfl⟩
  refine sandwich_right (bank X) ?_ hn
  rintro _ ⟨Y, hy, rfl⟩
  exact absorb_bank u hl X Y (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))

end

/-!
## Measuring a single selector while routing coherent candidate registers
-/

def pin (x a : Q) : Q ≃ Q := Equiv.swap x a

theorem pin_select (x a : Q) : pin x a x = a := Equiv.swap_apply_left x a

def decode (x : Q) : (Q × Wire Q Q) ≃ Wire (side one Q) Q where
  toFun p := Sum.elim (fun _ => p.1) (move Q (pin x p.1) p.2)
  invFun v := (v (.inl ()), (move Q (pin x (v (.inl ())))).symm (v ∘ Sum.inr))
  left_inv p := Prod.ext rfl ((move Q (pin x p.1)).symm_apply_apply _)
  right_inv v := by
    funext j
    rcases j with i | i
    · rfl
    exact congrFun ((move Q (pin x (v (.inl ())))).apply_symm_apply (v ∘ Sum.inr)) i

/-- Each Kraus index records just the control. Every coherent
superposition of candidate words is routed without measuring it. -/
def router (x : Q) : Device Q (side one Q) Q where
  Index := Q
  op a := Matrix.of fun y b => if decode x (a, y) = b then 1 else 0

theorem router_tp (x : Q) : (router x).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  change (∑ a : Q, ((router x).op a)ᴴ * (router x).op a) i j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, router, Matrix.of_apply,
    apply_ite (star : ℂ → ℂ), star_one, star_zero]
  let g (z : Wire (side one Q) Q) : ℂ :=
    (if z = i then 1 else 0) * (if z = j then 1 else 0)
  have he := Equiv.sum_comp (decode x) g
  rw [Fintype.sum_prod_type] at he
  refine he.trans ?_
  simp [g, Matrix.one_apply, eq_comm]

def slice (x a : Q) (M : Act Q Q (side one Q)) : Act Q Q Q :=
  Matrix.of fun y v => M y (decode x (a, v))

theorem pure_slice (x a : Q) {M : Act Q Q (side one Q)}
    (hm : M ∈ Submodule.span ℂ (Set.range (router x).op)) :
    ∃ c : ℂ, slice x a M = c • (1 : Act Q Q Q) := by
  refine Submodule.span_induction (p := fun M _ => ∃ c : ℂ, slice x a M = c • 1)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i, rfl⟩
    change Q at i
    refine ⟨if i = a then 1 else 0, ?_⟩
    ext y v
    simp [slice, router, (decode x).injective.eq_iff, Matrix.one_apply, ite_and]
    split_ifs <;> rfl
  · exact ⟨0, by ext; simp [slice]⟩
  · rintro L R _ _ ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, show slice x a L + slice x a R = _ by rw [hc, hd, add_smul]⟩
  rintro c L _ ⟨d, hd⟩
  exact ⟨c * d, show c • slice x a L = _ by rw [hd, mul_smul]⟩

/-!
## A faulty selector may affect all candidate wires in its column
-/

def affected (A : Ports) (p : S → Bool) : grid A S → Bool := fun i => p i.2

def focus (p : S → Bool) (x : Wire (active (affected A p)) Q) :
    Wire (active p) (words A Q) :=
  fun i a => x ⟨(a, i.val), i.property⟩

theorem untouched (p : S → Bool) (x y : Wire (grid A S) Q) :
    (parts p (words A Q) (columns A S Q x)).2 = (parts p (words A Q) (columns A S Q y)).2 ↔
      (parts (affected A p) Q x).2 = (parts (affected A p) Q y).2 := by
  constructor
  · intro h
    funext i
    exact congrFun (congrFun h (⟨i.val.2, i.property⟩ : inactive p)) i.val.1
  intro h
  funext i a
  exact congrFun h (⟨(a, i.val), i.property⟩ : inactive (affected A p))

theorem weave_mask (p : S → Bool) (L : S → Act Q A A)
    (hl : ∀ i, p i = false → ∃ z : ℂ, L i = z • (1 : Act Q A A)) :
    weave L ∈ onMask (affected A p) Q := by
  have hh (i : inactive p) := hl i.val (Bool.eq_false_iff.mpr i.property)
  choose c hc using hh
  let D := bank (Q := words A Q) (X := words A Q) (fun i : active p => L i.val)
  let N := D.submatrix (focus p) (focus p)
  have he : weave L = (∏ i, c i) • liftActive (affected A p) N := by
    ext x y
    change bank (Q := words A Q) (X := words A Q) L (columns A S Q x) (columns A S Q y) = _
    erw [bank_restrict (Q := words A Q) p, funext hc,
      bank_scalar (Q := words A Q), Matrix.smul_apply, Matrix.one_apply,
      if_congr (untouched p x y) rfl rfl, Matrix.smul_apply]
    let a := parts (affected A p) Q x
    let b := parts (affected A p) Q y
    change N a.1 b.1 * ((∏ i, c i) • (if a.2 = b.2 then 1 else 0)) =
      (∏ i, c i) • (N a.1 b.1 * (1 : Act Q (inactive (affected A p)) _) a.2 b.2)
    rw [Matrix.one_apply, mul_smul_comm]
  rw [he]
  exact Submodule.smul_mem _ _ (lift_mem _ _)

/-!
## The effective operator on the candidate wires for one fixed control word
-/

def choice (x : Q) (b : Wire S Q) : grid Q S ≃ grid Q S where
  toFun i := (pin x (b i.2) i.1, i.2)
  invFun i := ((pin x (b i.2)).symm i.1, i.2)
  left_inv _ := Prod.ext (Equiv.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Equiv.apply_symm_apply _ _) rfl

theorem choice_default (x : Q) (b : Wire S Q) (i : S) :
    choice x b (x, i) = (b i, i) := Prod.ext (pin_select _ _) rfl

/-- Input routing into one selector per column. -/
def connect (Q S : Ports) : side S (grid Q S) ≃ grid (side one Q) S where
  toFun := Sum.elim (fun i => (.inl (), i)) (fun v => (.inr v.1, v.2))
  invFun i := Sum.elim (fun _ => .inl i.2) (fun v => .inr (v, i.2)) i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨_ | _, _⟩ <;> rfl

def pickMatrix (M : Act Q (grid Q S) (grid (side one Q) S)) (c : Wire S Q) :
    Act Q (grid Q S) (grid Q S) :=
  Matrix.of fun y v => M y (move Q (connect Q S) (Sum.elim c v))

def isolate (x : Q) (b c : Wire S Q) :
    Act Q (grid Q S) (grid (side one Q) S) →ₗ[ℂ] Act Q (grid Q S) (grid Q S) where
  toFun M := rename (.refl _) (choice x b) (pickMatrix M c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem separated (x : Q) (b c : Wire S Q)
    (L : S → Act Q Q (side one Q)) :
    isolate x b c (weave L) =
      weave (fun i => rename (.refl _) (pin x (b i))
        (Matrix.of fun y w => L i y (Sum.elim (fun _ => c i) w))) := by
  ext y v
  change (∏ i : S, L i (fun j => y (j, i)) (fun j =>
    move Q (connect Q S) (Sum.elim c (move Q (choice x b) v)) (j, i))) = _
  rw [weave_entry]
  apply prod_congr rfl
  intro i _
  refine congrArg (L i (fun j => y (j, i))) ?_
  funext j
  cases j <;> rfl

theorem isolate_mask (x : Q) (b c : Wire S Q) (p : S → Bool)
    (hf : ∀ i, p i = false → c i = b i) (L : S → Act Q Q (side one Q))
    (hl : ∀ i, p i = false → L i ∈ Submodule.span ℂ (Set.range (router x).op)) :
    isolate x b c (weave L) ∈ onMask (affected Q p) Q := by
  rw [separated]
  apply weave_mask
  intro i hi
  rw [hf i hi]
  exact pure_slice x (b i) (hl i hi)

/-!
## Conditioning a joint pullback on a raw word while retaining the whole bank
-/

def atWords (B : Ports) (a b : Wire A Q) : Pull Q B (side A B) where
  toFun M := M.submatrix (Sum.elim a) (Sum.elim b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atWords_beside (a b : Wire A Q) (M : Act Q A A) (N : Act Q B B) :
    atWords B a b (beside M N) = M a b • N := rfl

theorem atWords_pair (x : Wire A Q) (M N : Act Q B A) (L : Pull Q C F) :
    (atWords C x x).comp (pullPair (sandwich M N) L) =
      ∑ b, ∑ c, (star (M b x) * N c x) • L.comp (atWords F b c) := by
  apply pull_ext
  intro V W
  rw [LinearMap.comp_apply, pullPair_apply, atWords_beside]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, LinearMap.sum_apply, Matrix.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, atWords_beside, map_smul, sandwich_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem atWords_router (c d : Wire S Q)
    (M N : Act Q (grid Q S) (grid (side one Q) S)) :
    (atWords (grid Q S) c d).comp (realign (connect Q S) (.refl _) (sandwich M N)) =
      sandwich (pickMatrix M c) (pickMatrix N d) := by
  apply LinearMap.ext
  intro V
  ext i j
  simp only [LinearMap.comp_apply, realign_sandwich, sandwich_apply, atWords,
    Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rfl

theorem through_order (L : Pull Q A B) (e : B ≃ B) (M N : Act Q B B) :
    L.comp (sandwich M N) =
      (realign (.refl _) e L).comp
        (sandwich (rename (.refl _) e M) (rename (.refl _) e N)) := by
  have he := realign_comp (.refl A) e (.refl B) L (sandwich M N)
  rw [realign_sandwich] at he
  exact he

section

variable {u : Net G J C (grid Q S)} {d' : Hardware G J} {h : J → Bool}
    {p : S → Bool} {b : Wire S Q} {y : Wire A Q}
    {U : Space Q S A} {V : Space Q (grid Q S) (grid (side one Q) S)}

/-!
## Localizing a controlled permutation under an arbitrary marked column set
-/

def Agrees (p : S → Bool) (b c : Wire S Q) := ∀ i, p i = false → c i = b i

def Signal (y : Wire A Q) (b : Wire S Q) (p : S → Bool) (U : Space Q S A) :=
  ∀ M ∈ U, ∀ c, M c y ≠ 0 → Agrees p b c

def Acts (x : Q) (b : Wire S Q) (p : S → Bool)
    (V : Space Q (grid Q S) (grid (side one Q) S)) :=
  ∀ c, Agrees p b c → V ≤ (onMask (affected Q p) Q).comap (isolate x b c)

theorem acts_of_bunch {D : S → Space Q Q (side one Q)}
    (hd : ∀ i, p i = false → D i ≤ Submodule.span ℂ (Set.range (router x).op))
    (hv : V ≤ bunch D) : Acts x b p V := by
  intro c hc
  refine hv.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨L, hl, rfl⟩
  exact isolate_mask x b c p hc L (fun i hi => hd i hi (hl i))

def selected (x : Q) (b : Wire S Q) (u : Net G J C (grid Q S)) :=
  u.wires (.refl _) (choice x b)

theorem transfer {L : Pull Q C (grid Q S)} (hl : L ∈ u.full d' h)
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    (hv : Acts x b p V)
    {M N : Act Q (grid Q S) (grid (side one Q) S)} (hm : M ∈ V) (hn : N ∈ V)
    {c d : Wire S Q} (hc : Agrees p b c) (hd : Agrees p b d) :
    (L.comp (atWords (grid Q S) c d)).comp (realign (connect Q S) (.refl _) (sandwich M N)) ∈
      (selected x b u).full d' h := by
  rw [LinearMap.comp_assoc, atWords_router, through_order L (choice x b)]
  exact absorb (selected x b u) (s := affected Q p)
    (Net.full_wires (.refl _) (choice x b) hl) (fun i hi => hp (choice x b i) hi)
    (hv _ hc hm) (hv _ hd hn)

/-!
## Off-diagonal control terms on a common physical fault record
-/

theorem physical_pair (hu : Signal y b p U) (hv : Acts x b p V)
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    {M N : Act Q S A} (hm : M ∈ U) (hn : N ∈ U)
    {L : Pull Q C (grid Q S)} (hl : L ∈ u.full d' h)
    {X Y : Act Q (grid Q S) (grid (side one Q) S)} (hx : X ∈ V) (hy : Y ∈ V) :
    (atWords C y y).comp
      ((pullPair (sandwich M N) L).comp (realign (connect Q S) (.refl _) (sandwich X Y))) ∈
        (selected x b u).full d' h := by
  rw [← LinearMap.comp_assoc, atWords_pair]
  let R := realign (connect Q S) (.refl _) (sandwich X Y)
  change cascade.flip R (∑ c, ∑ d, (star (M c y) * N d y) •
    L.comp (atWords (grid Q S) c d)) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro c _
  rw [map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_smul]
  by_cases hc : M c y = 0
  · simp [hc]
  by_cases hd : N d y = 0
  · simp [hd]
  exact Submodule.smul_mem _ _ (transfer hl hp hv hx hy (hu M hm c hc) (hu N hn d hd))

theorem physical_terms (hu : Signal y b p U) (hv : Acts x b p V)
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    {M : Pull Q A S} (hm : M ∈ LevelReduction.cross U)
    {L : Pull Q C (grid Q S)} (hl : L ∈ u.full d' h)
    {N : Pull Q (grid (side one Q) S) (grid Q S)} (hn : N ∈ LevelReduction.cross V) :
    (atWords C y y).comp ((pullPair M L).comp (realign (connect Q S) (.refl _) N)) ∈
      (selected x b u).full d' h := by
  let f : Pull Q A S →ₗ[ℂ] Pull Q (grid (side one Q) S) (grid Q S) →ₗ[ℂ]
      Pull Q C (grid Q S) :=
    LinearMap.mk₂ ℂ
      (fun X Y => (atWords C y y).comp ((weaving.flip L X).comp
        (realign (connect Q S) (.refl _) Y)))
      (by intros; simp [LinearMap.add_comp, LinearMap.comp_add])
      (by intros; simp [LinearMap.smul_comp, LinearMap.comp_smul])
      (by intros; simp [LinearMap.comp_add])
      (by intros; simp [LinearMap.comp_smul])
  refine paired_of_span (f := f) ?_ hm hn
  rintro _ ⟨_, hm, _, hn, rfl⟩ _ ⟨_, hx, _, hy, rfl⟩
  exact physical_pair hu hv hp hm hn hl hx hy

/-!
## Reducing a physical junction to wiring and marked last gates
-/

def junction (control : Net H I A S) (prep : Net H I C (grid Q S))
    (pick : Net H I (grid (side one Q) S) (grid Q S)) :=
  (control.both prep).thenDo (pick.wires (connect Q S) (.refl _))

theorem junction_full
    {control : Net H I A S} {prep : Net H I C (grid Q S)}
    {pick : Net H I (grid (side one Q) S) (grid Q S)} {mask : I → Bool}
    (hu : Signal y b p (control.path mask)) (hv : Acts x b p (pick.path mask))
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    (hs : prep.full (H.intact _) mask ≤ u.full d' h) :
    (junction control prep pick).full (H.intact _) mask ≤
      ((selected x b u).full d' h).comap (cascade (atWords C y y)) := by
  apply paired_le
  intro L hl R hr
  obtain ⟨N, hn, rfl⟩ := hr
  have he : (control.both prep).full (H.intact _) mask ≤
      (((selected x b u).full d' h).comap (cascade (atWords C y y))).comap
        (cascade.flip (realign (connect Q S) (.refl _) N)) := by
    apply paired_le
    intro M hm K hk
    exact physical_terms hu hv hp (control.full_le _ hm) (hs hk) (pick.full_le _ hn)
  exact he hl

end

/-!
## Each output pin has one final producer, with bounded multiplicity
-/

section

def producer : {A B : Ports} → Net G J A B → B → J
  | _, _, .gate j _, _ => j
  | _, _, .thenDo _ v, i => producer v i
  | _, _, .both u v, i => Sum.elim (producer u) (producer v) i
  | _, _, .wires u _ o, i => producer u (o i)

theorem producer_mem (u : Net G J A B) (i : B) : producer u i ∈ u.events := by
  induction u with
  | gate => exact List.mem_singleton_self _
  | thenDo _ _ _ hv => exact List.mem_append.mpr (Or.inr (hv _))
  | both _ _ hu hv =>
    cases i
    · exact List.mem_append.mpr (Or.inl (hu _))
    exact List.mem_append.mpr (Or.inr (hv _))
  | wires _ _ _ hu => exact hu _

theorem producer_flag (u : Net G J A B) (h : J → Bool) (i : B) :
    u.struck h i = h (producer u i) := by
  induction u with
  | gate => rfl
  | thenDo _ _ _ hv => exact hv _
  | both _ _ hu hv => cases i <;> first | exact hu _ | exact hv _
  | wires _ _ _ hu => exact hu _

variable [DecidableEq J]

theorem unused (u : Net G J A B) {j : J} (hj : j ∉ u.events) :
    (∑ i : B, if producer u i = j then 1 else 0 : ℕ) = 0 := by
  apply sum_eq_zero
  intro i _
  exact ite_eq_right fun (he : producer u i = j) => hj (he ▸ producer_mem u i)

theorem producer_size (hg : G.Bounded w) (u : Net G J A B) (hu : u.events.Nodup)
    (j : J) : (∑ i : B, if producer u i = j then 1 else 0 : ℕ) ≤ w := by
  induction u with
  | gate i g =>
    apply le_trans (b := Fintype.card (G.output g))
    · rw [← card_univ, sum_boole]
      exact card_filter_le _ _
    exact (le_max_right _ _).trans (hg g).2
  | thenDo _ _ _ hv => exact hv (List.nodup_append.mp hu).2.1
  | @both A B C D u v ha hb =>
    obtain ⟨hl, hr, hm⟩ := List.nodup_append.mp hu
    change (∑ i : B ⊕ D, if producer (u.both v) i = j then 1 else 0 : ℕ) ≤ _
    rw [Fintype.sum_sum_type]
    change (∑ i : B, if producer u i = j then 1 else 0 : ℕ) +
      (∑ i : D, if producer v i = j then 1 else 0 : ℕ) ≤ _
    by_cases hj : j ∈ u.events
    · rw [unused v (fun hv => hm _ hj _ hv rfl), add_zero]
      exact ha hl
    rw [unused u hj, zero_add]
    exact hb hr
  | wires u i o hu' =>
    exact (Equiv.sum_comp o (fun j' => if producer u j' = j then 1 else 0)).trans_le
      (hu' hu)

end

/-!
## Incidence between selector alarms and final producers
-/

structure Incidence (I J : Type) (w d : ℕ) where
  reach : I → Finset J
  depend : J → Finset I
  sees : ∀ i j, j ∈ reach i ↔ i ∈ depend j
  copies : ∀ i, (reach i).card ≤ w
  degree : ∀ j, (depend j).card ≤ d

namespace Incidence

variable (f : Incidence I J w d) [DecidableEq I] [DecidableEq J]

def mark (F : Finset I) := F.biUnion f.reach

omit [DecidableEq I] in
theorem output (F : Finset I) : (f.mark F).card ≤ w * F.card := by
  refine card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using sum_le_sum (s := F)
    (f := fun i => (f.reach i).card) (g := fun _ => w) (fun i _ => f.copies i)

omit [DecidableEq J] in
theorem inputs (T : Finset J) : (T.biUnion f.depend).card ≤ d * T.card := by
  refine card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using sum_le_sum (s := T)
    (f := fun i => (f.depend i).card) (g := fun _ => d) (fun i _ => f.degree i)

theorem restrict (T : Finset J) (F : Finset I) :
    T ⊆ f.mark F ↔ T ⊆ f.mark (F ∩ T.biUnion f.depend) := by
  constructor
  · intro h j hj
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp (h hj)
    exact mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hi, mem_biUnion.mpr
      ⟨j, hj, (f.sees _ _).mp he⟩⟩, he⟩
  intro h j hj
  obtain ⟨i, hi, he⟩ := mem_biUnion.mp (h hj)
  exact mem_biUnion.mpr ⟨i, (mem_inter.mp hi).1, he⟩

end Incidence

/-!
## Rescaling a signed estimate through bounded incidence
-/

section

open SignedClock RecordChronology

namespace Incidence

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {W : Finset I → Z}

theorem charge (f : Incidence I J w d) (hw : 0 < w)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (he : δ ≤ ρ ^ w)
    (h : Bounded g W c δ) :
    Bounded g (push f.mark W) c (4 ^ d * ρ) := by
  intro T
  have ha : ∃ n : ℕ, T.card ≤ w * n :=
    ⟨T.card, Nat.le_mul_of_pos_left _ hw⟩
  have hi : δ ≤ 1 := he.trans (pow_le_one₀ hρ hr)
  let t := Nat.find ha
  have ht (F : Finset I) (hf : T ⊆ f.mark F) : t ≤ F.card :=
    Nat.find_min' ha ((card_le_card hf).trans (f.output F))
  have hk : T.card ≤ w * t := Nat.find_spec ha
  rw [push_sum]
  apply (h.restricted hc hδ hi _ t (fun F => T ⊆ f.mark F) (f.restrict T) ht).trans
  apply mul_le_mul_of_nonneg_right _ hc
  rw [mul_pow, ← pow_mul]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (f.inputs T)) ?_
    (by positivity) (by positivity)
  exact (pow_le_pow_left₀ hδ he _).trans (by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ hr hk)

end Incidence

end

/-!
## Every marked selector is paid at its actual candidate producers
-/

section

variable [DecidableEq J] (u : Net G J C (grid Q S))

def reach : J ⊕ S → Finset J
  | .inl j => {j}
  | .inr i => univ.image fun a : Q => producer u (a, i)

def depend (j : J) : Finset (J ⊕ S) :=
  insert (.inl j) ((univ.filter fun i => producer u i = j).image fun i => .inr i.2)

theorem sees (i : J ⊕ S) (j : J) : j ∈ reach u i ↔ i ∈ depend u j := by
  rcases i with i | i
  · simp [reach, depend, eq_comm]
  simp only [reach, depend, mem_image, mem_univ, true_and, mem_insert, Sum.inr_ne_inl,
    false_or, Sum.inr.injEq, mem_filter]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a, i), ha, rfl⟩
  rintro ⟨⟨a, i⟩, ha, rfl⟩
  exact ⟨a, ha⟩

theorem reach_card (i : J ⊕ S) : (reach u i).card ≤ Fintype.card Q + 1 := by
  rcases i with i | i
  · simp [reach]
  refine card_image_le.trans ?_
  rw [card_univ]
  exact Nat.le_succ _

theorem depend_card (hg : G.Bounded w) (hu : u.events.Nodup) (j : J) :
    (depend u j).card ≤ w + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
  have he := producer_size hg u hu j
  rwa [sum_boole] at he

def graph (hg : G.Bounded w) (hu : u.events.Nodup) :
    Incidence (J ⊕ S) J (Fintype.card Q + 1) (w + 1) :=
  ⟨reach u, depend u, sees u, reach_card u, depend_card u hg hu⟩

theorem last_reached (hg : G.Bounded w) (hu : u.events.Nodup)
    (F : Finset (J ⊕ S)) (i : grid Q S) (hi : Sum.inr i.2 ∈ F) :
    producer u i ∈ (graph u hg hu).mark F :=
  mem_biUnion.mpr ⟨.inr i.2, hi, mem_image.mpr ⟨i.1, mem_univ _, rfl⟩⟩

theorem self_reached (hg : G.Bounded w) (hu : u.events.Nodup)
    (F : Finset (J ⊕ S)) (j : J) (hj : Sum.inl j ∈ F) :
    j ∈ (graph u hg hu).mark F :=
  mem_biUnion.mpr ⟨.inl j, hj, mem_singleton_self _⟩

end

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
