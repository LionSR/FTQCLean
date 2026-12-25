/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Causal
import FTQCLean.FT.Tower.BaconShor5Compile

/-!
# Every Clifford + `T` circuit on the `[[25, 1, 5]]` tower with injected magic states

`FTQCLean.FT.Tower.BaconShor5InjectTower` proves the threshold theorem for the universal tower
with magic states injected at every level, for a universal circuit whose magic register first
waits at minimal rank (`BS5Inj.MagicU`). `BS5Compile.bornLaw_ucirc` compiles every word of
`H`, `S`, `T`, `CNOT` into the universal class, its magic states and register being inputs. This
file connects the two: an input wait is put on every qubit, which does not change the ideal law,
and every qubit is injected.

## Main statements

* `waitC`, `kprod_waitProg`, `qrec_waitProg`, `recDistI_waitC`: a circuit with an input wait on
  every qubit; its branches are those of the circuit with the waits on the outcome `0`.
* `BS5Tower.UCirc.withWaits`, `bornLaw_withWaits` (**input waits do not change the ideal law**),
  `MagicU.waits` (every qubit is a register qubit, its first location its input wait, of
  rank `0`).
* `winj_statDist_le`, `cwinj_statDist_le` (**every universal circuit with its input injected**,
  physical and causal forms): within `(|L| + |Q|) p_th (p / p_th) ^ (3 ^ n) + 100 |Q| p` of the
  ideal adaptive Born law, for `p ≤ p_th / 2`.
* `word_inj_statDist_le` (**every Clifford + `T` circuit with injected magic states**): a word
  of `k` gates on `ι` applied to `ψ`: within
  `(9 k + 2 |ι|) p_th (p / p_th) ^ (3 ^ n) + 100 (3 k + |ι|) p` of `|(g_k ⋯ g_1 ψ)(y)|²`.

## Restrictions

* Every input qubit carries an injection error `O(p)`, not suppressed with the level (no
  distillation), so the accuracy is limited to `O((k + |ι|) p)`; compare the noiseless-magic
  statement `BS5Compile.word_line_toleratesRate`, which reaches every accuracy.
* Not on a line (the encoder `CNOT`s are not routed).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2, 13.4, 14.4, 14.7, 15.2.2.
-/

open Finset Matrix

open scoped ComplexOrder

set_option synthInstance.maxSize 1024

namespace BS5Inj

open CSSTower BS5Tower CSSInput

/-! ### Input waits on every qubit -/

section Waits

variable {Out : Type} (C : Circuit Out)

/-- The input waits, one per qubit. -/
noncomputable def waitList : List ((C.L ⊕ C.Q) × Op C.Q) :=
  (Finset.univ : Finset C.Q).toList.map fun q => (Sum.inr q, Op.wait q)

/-- **The program with input waits**: a wait on every qubit, then the program of `C`. -/
noncomputable def waitProg : List ((C.L ⊕ C.Q) × Op C.Q) :=
  waitList C ++ C.prog.map fun x => (Sum.inl x.1, x.2)

theorem nodup_waitProg : ((waitProg C).map Prod.fst).Nodup := by
  rw [waitProg, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [waitList, List.map_map]
    exact (Finset.nodup_toList _).map fun a b h => Sum.inr_injective h
  · rw [List.map_map, show (Prod.fst ∘ fun x : C.L × Op C.Q => ((Sum.inl x.1 : C.L ⊕ C.Q), x.2)) =
      Sum.inl ∘ Prod.fst from rfl, ← List.map_map]
    exact C.nodup.map Sum.inl_injective
  · intro a ha b hb
    simp only [waitList, List.map_map, List.mem_map, Function.comp_apply] at ha hb
    obtain ⟨q, -, rfl⟩ := ha
    obtain ⟨x, -, rfl⟩ := hb
    exact Sum.inr_ne_inl

theorem complete_waitProg (l : C.L ⊕ C.Q) : l ∈ (waitProg C).map Prod.fst := by
  rw [waitProg, List.map_append, List.mem_append]
  rcases l with l | q
  · right
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
    exact List.mem_map.mpr ⟨(Sum.inl x.1, x.2), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
  · left
    exact List.mem_map.mpr ⟨(Sum.inr q, Op.wait q), List.mem_map.mpr
      ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩, rfl⟩

/-- **`C` with an input wait on every qubit.** -/
noncomputable abbrev waitC : Circuit Out where
  Q := C.Q
  L := C.L ⊕ C.Q
  prog := waitProg C
  nodup := nodup_waitProg C
  complete := complete_waitProg C
  basis := Sum.elim C.basis fun _ => false
  readout r := C.readout fun l => r (.inl l)

theorem foldl_mul_right {α M : Type} [Monoid M] (K : α → M) :
    ∀ (xs : List α) (M0 : M),
      xs.foldl (fun M x => K x * M) M0 = xs.foldl (fun M x => K x * M) 1 * M0
  | [], M0 => by simp
  | x :: xs, M0 => by
    simp only [List.foldl_cons, mul_one]
    rw [foldl_mul_right K xs (K x * M0), foldl_mul_right K xs (K x), mul_assoc]

/-- **The Kraus operator of a branch with input waits**: the waits are the identity on the
outcome `0` and vanish otherwise. -/
theorem kprod_waitProg (β' : C.L ⊕ C.Q → Bool) (m' : C.L ⊕ C.Q → Bool) :
    kprod β' 0 (waitProg C) m' = if ∀ q, m' (.inr q) = false then
      kprod (fun l => β' (.inl l)) 0 C.prog (fun l => m' (.inl l)) else 0 := by
  have hw : ∀ (xs : List C.Q) (M0 : Matrix (C.Q → F2) (C.Q → F2) ℂ),
      (xs.map fun q => ((Sum.inr q : C.L ⊕ C.Q), Op.wait q)).foldl
        (fun M x => kraus (β' x.1) x.2 ((0 : C.L ⊕ C.Q → Fault) x.1) (m' x.1) * M) M0 =
        if ∀ q ∈ xs, m' (.inr q) = false then M0 else 0 := by
    intro xs
    induction xs with
    | nil => intro M0; simp
    | cons q xs ih =>
      intro M0
      have h0 : toF (Pi.single q false : C.Q → Bool) = 0 := by
        funext a
        by_cases h : a = q
        · subst h; simp [toF]
        · simp [toF, h]
      have hk : kraus (β' (Sum.inr q)) (Op.wait q) ((0 : C.L ⊕ C.Q → Fault) (Sum.inr q))
          (m' (Sum.inr q)) = if m' (Sum.inr q) then 0 else 1 := by
        simp only [kraus, baseKraus, faultX, faultZ]
        rw [show ((0 : C.L ⊕ C.Q → Fault) (Sum.inr q)).1.1.1 = false from rfl,
          show ((0 : C.L ⊕ C.Q → Fault) (Sum.inr q)).2.1.1 = false from rfl, h0,
          show pmat (0 : C.Q → F2) 0 = 1 from map_one _, Matrix.one_mul]
      simp only [List.map_cons, List.foldl_cons, hk]
      by_cases hq : m' (Sum.inr q) = true
      · simp only [hq, ↓reduceIte, Matrix.zero_mul]
        rw [ih]
        simp [hq]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, List.mem_cons,
          forall_eq_or_imp]
        simp only [Bool.not_eq_true] at hq
        rw [ih]
        simp
  unfold kprod
  rw [waitProg, List.foldl_append, foldl_mul_right, waitList, hw, List.foldl_map]
  simp only [Finset.mem_toList, Finset.mem_univ, true_imp_iff]
  split_ifs
  · rw [mul_one]
    rfl
  · rw [mul_zero]

theorem upd_inl {α β γ : Type} [DecidableEq α] [DecidableEq β] (r0 : α ⊕ β → γ) (l : α)
    (c : γ) : (fun x => Function.update r0 (Sum.inl l) c (Sum.inl x)) =
      Function.update (fun x => r0 (Sum.inl x)) l c := by
  funext x
  by_cases h : x = l
  · subst h; simp
  · simp [h]

theorem upd_inr {α β γ : Type} [DecidableEq α] [DecidableEq β] (r0 : α ⊕ β → γ) (l : α)
    (c : γ) : (fun x => Function.update r0 (Sum.inl l) c (Sum.inr x)) =
      fun x => r0 (Sum.inr x) := by
  funext x
  simp

/-- **The record of a branch with input waits**: the waits record nothing. -/
theorem qrec_waitProg (β' : C.L ⊕ C.Q → Bool) (m' : C.L ⊕ C.Q → Bool) :
    qrec β' 0 (waitProg C) m' =
      Sum.elim (qrec (fun l => β' (.inl l)) 0 C.prog (fun l => m' (.inl l))) 0 := by
  have hw : ∀ (xs : List C.Q) (r0 : C.L ⊕ C.Q → Bool),
      (xs.map fun q => ((Sum.inr q : C.L ⊕ C.Q), Op.wait q)).foldl
        (fun r x => qupd x.1 x.2 (m' x.1 + flipOf (β' x.1) ((0 : C.L ⊕ C.Q → Fault) x.1)) r)
          r0 = r0 := by
    intro xs
    induction xs with
    | nil => intro r0; rfl
    | cons q xs ih => intro r0; exact ih r0
  have hm : ∀ (P : List (C.L × Op C.Q)) (r0 : C.L ⊕ C.Q → Bool),
      (P.map fun x => ((Sum.inl x.1 : C.L ⊕ C.Q), x.2)).foldl
        (fun r x => qupd x.1 x.2 (m' x.1 + flipOf (β' x.1) ((0 : C.L ⊕ C.Q → Fault) x.1)) r) r0 =
        Sum.elim (P.foldl (fun r x => qupd x.1 x.2 (m' (.inl x.1) +
          flipOf (β' (.inl x.1)) ((0 : C.L → Fault) x.1)) r) fun l => r0 (.inl l))
          fun q => r0 (.inr q) := by
    intro P
    induction P with
    | nil => intro r0; funext l; rcases l with l | q <;> rfl
    | cons x P ih =>
      intro r0
      simp only [List.map_cons, List.foldl_cons]
      rw [ih]
      obtain ⟨l, op⟩ := x
      cases op with
      | meas q =>
        simp only [qupd, upd_inl, upd_inr]
        rfl
      | _ => rfl
  unfold qrec
  rw [waitProg, List.foldl_append, waitList, hw, hm]
  rfl

/-- **The Born probability of a record with input waits**: zero unless the waits record nothing,
and then that of the record of `C`. -/
theorem recDistI_waitC (b : C.L → Bool) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (r' : C.L ⊕ C.Q → Bool) :
    recDistI (rebase (waitC C) (Sum.elim b fun _ => false)) ρ 0 r' =
      if ∀ q, r' (.inr q) = false then recDistI (rebase C b) ρ 0 (fun l => r' (.inl l))
      else 0 := by
  unfold recDistI
  have hq : ∀ m', (rebase (waitC C) (Sum.elim b fun _ => false)).qrecord 0 m' =
      Sum.elim ((rebase C b).qrecord 0 fun l => m' (.inl l)) 0 := fun m' =>
    qrec_waitProg C _ m'
  have hk : ∀ m', (rebase (waitC C) (Sum.elim b fun _ => false)).krausOf 0 m' =
      if ∀ q, m' (.inr q) = false then (rebase C b).krausOf 0 (fun l => m' (.inl l)) else 0 :=
    fun m' => kprod_waitProg C _ m'
  simp only [hq, hk]
  split_ifs with hr
  · congr 2
    refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow C.L C.Q Bool) _
      (fun p => if Sum.elim ((rebase C b).qrecord 0 p.1) 0 = r' then
        (if ∀ q, p.2 q = false then (rebase C b).krausOf 0 p.1 else 0) * ρ *
          (if ∀ q, p.2 q = false then (rebase C b).krausOf 0 p.1 else 0)ᴴ else 0)
      fun m' => rfl).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single (0 : C.Q → Bool)]
    · have hiff : Sum.elim ((rebase C b).qrecord 0 m) 0 = r' ↔
          (rebase C b).qrecord 0 m = fun l => r' (.inl l) := by
        constructor
        · intro h
          funext l
          exact congrFun h (.inl l)
        · intro h
          funext l'
          rcases l' with l | q
          · exact congrFun h l
          · exact (hr q).symm
      have h0 : ∀ q : C.Q, (0 : C.Q → Bool) q = false := fun _ => rfl
      rw [ite_eq_left h0]
      exact if_congr hiff rfl rfl
    · intro w _ hw
      have : ¬ ∀ q, w q = false := fun h => hw (funext fun q => h q)
      simp [this]
    · simp
  · push Not at hr
    obtain ⟨q, hq⟩ := hr
    rw [Finset.sum_eq_zero fun m' _ => ite_eq_right_iff.mpr fun h => ?_]
    · simp
    · exfalso
      have := congrFun h (.inr q)
      simp only [Sum.elim_inr, Pi.zero_apply] at this
      exact hq this.symm

end Waits

/-! ### Every universal circuit with input waits, and its magic register -/

section Univ

variable {Out : Type}

/-- **A universal circuit with an input wait on every qubit**, of rank `0` and basis `false`; the
other bases and ranks are those of `A`. -/
noncomputable def _root_.BS5Tower.UCirc.withWaits (A : UCirc Out) : UCirc Out where
  C := waitC A.C
  bas κ := Sum.elim (A.bas fun l => κ (.inl l)) fun _ => false
  rk := Sum.elim A.rk fun _ => 0
  causal :=
    { sorted := by
        change (waitProg A.C).Pairwise _
        rw [waitProg]
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
          simp only [waitList, List.mem_map] at ha hb
          obtain ⟨q, -, rfl⟩ := ha
          obtain ⟨q', -, rfl⟩ := hb
          exact le_rfl
        · exact List.pairwise_map.mpr A.causal.sorted
        · intro a ha b _
          simp only [waitList, List.mem_map] at ha
          obtain ⟨q, -, rfl⟩ := ha
          exact Nat.zero_le _
      bas := fun κ κ' s h => by
        rcases s with l | q
        · exact A.causal.bas _ _ l fun j hj => h (.inl j) hj
        · rfl }
  ρ := A.ρ
  hρ := A.hρ

/-- **The input waits do not change the ideal law.** -/
theorem bornLaw_withWaits [DecidableEq Out] (A : UCirc Out) :
    A.withWaits.bornLaw = A.bornLaw := by
  funext x
  unfold UCirc.bornLaw
  have e : ∀ r' : A.C.L ⊕ A.C.Q → Bool,
      (if A.withWaits.C.readout r' = x then
        recDistI (rebase A.withWaits.C (A.withWaits.bas r')) A.withWaits.ρ 0 r' else 0) =
      if ∀ q, r' (.inr q) = false then
        (if A.C.readout (fun l => r' (.inl l)) = x then
          recDistI (rebase A.C (A.bas fun l => r' (.inl l))) A.ρ 0 (fun l => r' (.inl l))
          else 0) else 0 := by
    intro r'
    have := recDistI_waitC A.C (A.bas fun l => r' (.inl l)) A.ρ r'
    change (if A.C.readout (fun l => r' (.inl l)) = x then
      recDistI (rebase (waitC A.C) (Sum.elim (A.bas fun l => r' (.inl l)) fun _ => false))
        A.ρ 0 r' else 0) = _
    rw [this]
    split_ifs <;> rfl
  refine (Finset.sum_congr rfl fun r' _ => e r').trans ?_
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A.C.L A.C.Q Bool) _
    (fun p => if ∀ q, p.2 q = false then (if A.C.readout p.1 = x then
      recDistI (rebase A.C (A.bas p.1)) A.ρ 0 p.1 else 0) else 0) fun r' => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (0 : A.C.Q → Bool)]
  · simp
  · intro w _ hw
    have : ¬ ∀ q, w q = false := fun h => hw (funext fun q => h q)
    simp [this]
  · simp

/-- **The magic register of a circuit with input waits**: every qubit, first waiting at its
input wait (rank `0`). -/
noncomputable def MagicU.waits (A : UCirc Out) : MagicU A.withWaits where
  R := Finset.univ
  wl q := .inr q
  ok :=
    { wait := fun r _ => by
        obtain ⟨L1, L2, hL⟩ := List.append_of_mem
          (Finset.mem_toList.mpr (Finset.mem_univ (α := A.C.Q) r))
        refine ⟨L1.map fun q => ((Sum.inr q : A.C.L ⊕ A.C.Q), Op.wait q),
          L2.map (fun q => ((Sum.inr q : A.C.L ⊕ A.C.Q), Op.wait q)) ++
            A.C.prog.map fun x => (Sum.inl x.1, x.2), ?_, ?_⟩
        · change waitProg A.C = _
          rw [waitProg, waitList, hL]
          simp only [List.map_append, List.append_assoc]
          rfl
        · intro x hx hm
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          have hqr : q = r := (List.mem_singleton.mp hm).symm
          have hnd : (L1 ++ (show A.C.Q from r) :: L2).Nodup := hL ▸ Finset.nodup_toList _
          exact (List.nodup_append.mp hnd).2.2 q hq r List.mem_cons_self hqr
      fresh := fun q hq => absurd (Finset.mem_univ q) hq }
  minr _ _ _ := Nat.zero_le _

end Univ

/-! ### Every universal circuit and every Clifford + `T` circuit, with injected magic states -/

section Main

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Every universal circuit with its input injected inside the `[[25, 1, 5]]` tower** (physical
form): every qubit gets an input wait and is injected by a noisy encoder at every level (its raw
state at the top level). For local stochastic Pauli noise of rate `p ≤ p_th / 2` on all the
locations of the level `n`, the physical outcome distribution is within
`(|L| + |Q|) p_th (p / p_th) ^ (3 ^ n) + 100 |Q| p` of the ideal adaptive Born law of `A`. -/
theorem winj_statDist_le (A : UCirc Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise (pnoisy (jlevel (MagicU.waits A) n).lv (jgood_level (MagicU.waits A) n).ug) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (jlevel (MagicU.waits A) n).lv.physLaw (ν.real
        i).val x)
        A.bornLaw ≤
      (Fintype.card A.C.L + Fintype.card A.C.Q) *
          (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        Fintype.card A.C.Q * (100 * p) := by
  have h := jinj_statDist_le (MagicU.waits A) hp0 hp n ν hν
  rw [bornLaw_withWaits] at h
  have hL : Fintype.card A.withWaits.C.L = Fintype.card A.C.L + Fintype.card A.C.Q :=
    Fintype.card_sum
  have hR : #(MagicU.waits A).R = Fintype.card A.C.Q := Finset.card_univ
  rw [hL, hR] at h
  exact_mod_cast h

/-- **Every universal circuit with injected input, causal form**: the bound of
`winj_statDist_le` for adversarial noise whose faults are causal in the logical record, through
causal realizations at every level (`BS5Causal.cjReduction`). -/
theorem cwinj_statDist_le (A : UCirc Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise (BS5Causal.jcn (MagicU.waits A) n) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤
      (Fintype.card A.C.L + Fintype.card A.C.Q) *
          (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        Fintype.card A.C.Q * (100 * p) := by
  have h := BS5Causal.cinj_statDist_le (MagicU.waits A) hp0 hp n ν hν
  rw [bornLaw_withWaits] at h
  have hL : Fintype.card A.withWaits.C.L = Fintype.card A.C.L + Fintype.card A.C.Q :=
    Fintype.card_sum
  have hR : #(MagicU.waits A).R = Fintype.card A.C.Q := Finset.card_univ
  rw [hL, hR] at h
  exact_mod_cast h

end Main

section Word

open BS5Compile

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {I : Type} [Fintype I]

/-- **Every Clifford + `T` circuit with its magic states injected inside the `[[25, 1, 5]]`
tower** (no noiseless encoded magic state): a word `g` of `k` gates `H`, `S`, `T`, `CNOT` on `ι`,
applied to `ψ` and measured, compiled into the universal class (`BS5Compile.ucirc`); the register
`ψ`, the magic states `|A⟩`, `|Y⟩` and the `|0⟩` ancillas enter as raw physical states at the top
level and are injected by noisy encoders at every level. For local stochastic Pauli noise of
rate `p ≤ p_th / 2` on all the locations of the level `n`, the physical outcome distribution is
within `(9 k + 2 |ι|) p_th (p / p_th) ^ (3 ^ n) + 100 (3 k + |ι|) p` of
`y ↦ |(g_k ⋯ g_1 ψ)(y)|²`. -/
theorem word_inj_statDist_le (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ BS5Tower.towerThreshold / 2)
    (n : ℕ) (ν : AdvNoise (pnoisy (jlevel (MagicU.waits (ucirc g ψ hψ)) n).lv
      (jgood_level (MagicU.waits (ucirc g ψ hψ)) n).ug) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i *
        (jlevel (MagicU.waits (ucirc g ψ hψ)) n).lv.physLaw (ν.real i).val x)
        (fun y => ‖word g ψ y‖ ^ 2) ≤
      (9 * k + 2 * Fintype.card ι) *
          (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        (3 * k + Fintype.card ι) * (100 * p) := by
  rw [← bornLaw_ucirc g ψ hψ]
  have h := winj_statDist_le (ucirc g ψ hψ) hp0 hp n ν hν
  have hL : Fintype.card (ucirc g ψ hψ).C.L = 6 * k + Fintype.card ι := by
    change Fintype.card (Fin k × Fin 6 ⊕ ι) = _
    simp [Fintype.card_sum, Fintype.card_prod, mul_comm]
  have hQ : Fintype.card (ucirc g ψ hψ).C.Q = 3 * k + Fintype.card ι := by
    change Fintype.card (ι ⊕ Fin k × Fin 3) = _
    simp [Fintype.card_sum, Fintype.card_prod, mul_comm, add_comm]
  rw [hL, hQ] at h
  refine h.trans_eq ?_
  push_cast
  ring

end Word

end BS5Inj
