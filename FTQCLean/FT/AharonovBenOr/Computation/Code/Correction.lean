/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.FaultSpan
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Correction, readout and reset under physical faults

Clean correction determines the logical readout and a decoder; noisy readout, copying and reset on
inputs that are correctable, with input errors and faults charged to one budget.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

section

variable {c : Code Q S} {u : Script G S S}

/-!
## A reset from an arbitrary block under physical faults

There are r + 1 passes and at most r faulty occurrences in total.
A clean pass determines a single logical input factor on the whole
physical space. The trailing faults only affect the output sector.
-/

section

def Reads (c : Code Q S) (k : ℕ) (L : Act Q one S) :=
  ∀ T ∈ sector c k, ∃ z : ℂ, L * T = z • (1 : Act Q one one)

theorem reads_of_embed {L : Act Q one S}
    (h : ∀ T ∈ sector c k, ∃ z : ℂ, c.embed * L * T = z • c.embed) : Reads c k L := by
  intro T ht
  obtain ⟨z, hz⟩ := h T ht
  have he := congrArg (fun M => c.embedᴴ * M) hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c.gram, Matrix.one_mul,
    Matrix.mul_smul, c.gram] at he
  exact ⟨z, he⟩

theorem clean_reset [Nonempty Q] (hc : Corrects c q u) (hr : RecoveryRange c u)
    (hk : k ≤ q) {M : Act Q S S} (hm : Branch u 0 M) :
    ∃ L : Act Q one S, Reads c k L ∧ M = c.embed * L := by
  obtain ⟨L, rfl⟩ := hr.branch hm
  exact ⟨L, reads_of_embed (fun _ ht => hc.restored hk hm ht), rfl⟩

variable {W : Target.SetUp Q}

theorem Definition20.noisy_reset [Nonempty Q] (h : Definition20 G W S q 1)
    (hn : n ≤ r) (hk : k + n ≤ q)
    {M : Act Q S S} (hm : Branch (passes h.recovery r) n M) :
    ∃ (L : Act Q one S) (T : Act Q S one),
      Reads h.code k L ∧ T ∈ sector h.code n ∧ M = T * L := by
  induction r generalizing n M with
  | zero =>
    have he : n = 0 := by omega
    subst n
    obtain ⟨L, hl, rfl⟩ := clean_reset h.corrects h.range (k := k) (by omega) hm
    exact ⟨L, h.code.embed, hl, sector_own _ _, rfl⟩
  | succ r ih =>
    obtain ⟨a, b, Y, Z, rfl, hy, hz, rfl⟩ := hm
    by_cases hb : b = 0
    · subst b
      obtain ⟨L, hl, rfl⟩ := clean_reset h.corrects h.range (k := a) (by omega) hz
      refine ⟨L * Y, h.code.embed, ?_, sector_own _ _, (Matrix.mul_assoc _ _ _)⟩
      intro T ht
      rw [Matrix.mul_assoc]
      exact hl _ (h.contained r (by omega) hy ht)
    obtain ⟨L, T, hl, ht, rfl⟩ := ih (by omega) (by omega) hy
    exact ⟨L, Z * T, hl, sector_mono _ (Nat.le_add_left _ _)
      (h.unit_spread (by omega) hz ht), (Matrix.mul_assoc _ _ _).symm⟩

end

/-!
## Physical reset on a single occurrence ledger

The two inclusions for the clocked path handle arbitrary joint Kraus
operators, even when a faulty row touches several locations.
-/

section

def bridge (c : Code Q S) (k n : ℕ) : Space Q S S :=
  Submodule.span ℂ {M | ∃ (L : Act Q one S) (T : Act Q S one),
    Reads c k L ∧ T ∈ sector c n ∧ M = T * L}

theorem bridge_apply {M : Act Q S S} (hm : M ∈ bridge c k n)
    {T : Act Q S one} (ht : T ∈ sector c k) : M * T ∈ sector c n := by
  refine Submodule.span_induction (p := fun R _ => R * T ∈ sector c n) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, U, hl, hu, rfl⟩
    obtain ⟨a, ha⟩ := hl T ht
    rw [Matrix.mul_assoc, ha, Matrix.mul_smul, Matrix.mul_one]
    exact (sector c n).smul_mem _ hu
  · simp
  · intro v w _ _ hv hw
    rw [Matrix.add_mul]
    exact (sector c n).add_mem hv hw
  intro a v _ hv
  rw [Matrix.smul_mul]
  exact (sector c n).smul_mem a hv

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

def recoveryRows (r : ℕ) := schedule (passes h.recovery r) (passes_timed h.repairTime r)

theorem physical_reset (r : ℕ) :
    let z := h.recoveryRows r
    ∀ (F : Finset z.net.Live), F.card ≤ r → k + F.card ≤ q →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      (z.operate (z.flags F) d).op i ∈ bridge h.code k F.card := by
  let _ : Nonempty Q := ⟨W.blank⟩
  intro z F hn hk d i
  have hh : histories (passes h.recovery r) F.card ≤ bridge h.code k F.card :=
    Submodule.span_le.mpr (fun _ hm => Submodule.subset_span (h.noisy_reset hn hk hm))
  exact hh (operated_branch _ (passes_timed h.repairTime r) F d i)

end Definition20

end

/-!
## A comparison decoder built from clean recovery

The comparison channel need not be performed in hardware. Its read
operators come from factoring the actual clean recovery on all inputs.
-/

section

theorem ideal_branch (v : Script G A B) (i : v.ideal.Index) :
    Branch v 0 (v.ideal.op i) := by
  have hv : v.forget = v := by
    clear i
    induction v <;> simp_all only [Net.forget, Net.index]
  have h := v.run_branch (fun _ => false) (G.intact Unit) i
  rw [hv, Net.fired_false] at h
  exact h

def logical (c : Code Q S) (u : Script G S S) : Device Q S one where
  Index := u.ideal.Index
  op i := c.embedᴴ * u.ideal.op i

variable [Nonempty Q]

theorem RecoveryRange.logical_eq (hr : RecoveryRange c u) (i : u.ideal.Index) :
    u.ideal.op i = c.embed * (logical c u).op i := by
  obtain ⟨L, hl⟩ := hr.branch (ideal_branch u i)
  change _ = c.embed * (c.embedᴴ * u.ideal.op i)
  rw [hl, ← Matrix.mul_assoc c.embedᴴ, c.gram, Matrix.one_mul]

theorem RecoveryRange.logical_tp (hr : RecoveryRange c u) : (logical c u).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ← KrausFamily.isTP_iff_effect_eq_one.mp u.ideal_tp]
  refine sum_congr rfl (fun i _ => ?_)
  rw [hr.logical_eq i, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc c.embedᴴ, c.gram, Matrix.one_mul]

omit [Nonempty Q] in
theorem Corrects.logical_reads (hc : Corrects c q u) (hk : k ≤ q)
    (i : (logical c u).Index) : Reads c k ((logical c u).op i) := by
  intro T ht
  obtain ⟨a, ha⟩ := hc.restored hk (ideal_branch u i) ht
  change ∃ z : ℂ, c.embedᴴ * u.ideal.op i * T = _
  rw [Matrix.mul_assoc, ha, Matrix.mul_smul, c.gram]
  exact ⟨a, rfl⟩

end

end

/-!
## Exact reference-preserving channel on correctable input sectors
-/

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem recovery_channel (r : ℕ) {D : Device Q one S} (hd : D.IsTP)
    (hs : ∀ i, D.op i ∈ sector h.code k) :
    let z := h.recoveryRows r
    ∀ (F : Finset z.net.Live), F.card ≤ r → k + F.card ≤ q →
    ∀ d : z.Fault F, let K := z.operate (z.flags F) d
    ((logical h.code h.recovery).comp (K.comp D)).map =
      (KrausFamily.single (1 : Act Q one one)).map := by
  let _ : Nonempty Q := ⟨W.blank⟩
  intro z F hn hk d K
  refine line_agreement (fun _ => W.blank)
    (h.range.logical_tp.comp ((z.operate_tp _ d).comp hd)) (Coding.identity_tp _ _) 1
    (fun i => ?_) (fun _ => ⟨1, (one_smul _ _).symm⟩)
  exact h.corrects.logical_reads (show F.card ≤ q by omega) i.1 _
    (bridge_apply (h.physical_reset r F hn hk d i.2.1) (hs i.2.2))

theorem recovery_reference (r : ℕ) {D : Device Q one S} (hd : D.IsTP)
    (hs : ∀ i, D.op i ∈ sector h.code k) :
    let z := h.recoveryRows r
    ∀ (F : Finset z.net.Live), F.card ≤ r → k + F.card ≤ q →
    ∀ (d : z.Fault F) (ρ : Act Q (side one R) (side one R)),
    let K := z.operate (z.flags F) d
    withReference ((logical h.code h.recovery).comp (K.comp D)) ρ = ρ := by
  intro z F hn hk d ρ K
  rw [withReference, ← forward_product, h.recovery_channel r hd hs F hn hk d]
  have he : pullPair (KrausFamily.single (1 : Act Q one one)).map
      (KrausFamily.single (1 : Act Q R R)).map = LinearMap.id := by
    apply pull_ext
    intro M N
    simp only [pullPair_apply, KrausFamily.map_single, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, LinearMap.id_apply]
  rw [he, LinearMap.id_apply]

end Definition20

end

/-!
## Local matrix-unit factors of an overwrite
-/

def factors (s : Finset A) (d b : BadPart Q s) (i : A) : Mat Q Q :=
  if h : i ∈ s then Matrix.single (d ⟨i, h⟩) (b ⟨i, h⟩) 1 else 1

theorem factors_off (s : Finset A) (d b : BadPart Q s) (i : A) (hi : i ∉ s) :
    factors s d b i = 1 := dite_eq_right hi

theorem partition_product (p : A → Prop)
    [u : Fintype {i : A // p i}] [v : Fintype {i : A // ¬p i}] (f : A → ℂ) :
    ∏ i, f i = (∏ i : {i : A // p i}, f i.val) * ∏ i : {i : A // ¬p i}, f i.val := by
  classical
  let aux (q : A → Prop) [DecidablePred q] : Fintype {i : A // q i} := inferInstance
  rw [Subsingleton.elim u (aux p), Subsingleton.elim v (aux (fun i => ¬ p i))]
  exact (Fintype.prod_subtype_mul_prod_subtype p f).symm

theorem overwrite_bank (s : Finset A) (d b : BadPart Q s) :
    bank (factors s d b) = (overwrite s d).op (b, ()) := by
  let U := Ports.of s
  let V := Ports.of {i : A // i ∉ s}
  let e := siteSplit Q s
  have hu : (fun i : U => factors s d b i.val) =
      fun i : U => Matrix.single (d i) (b i) (1 : ℂ) :=
    funext fun i => dite_eq_left i.property
  have hv : (fun i : V => factors s d b i.val) = fun _ => 1 :=
    funext fun i => factors_off s d b i.val i.property
  ext x y
  have h : bank (factors s d b) x y =
      bank (fun i : U => factors s d b i.val) (e x).1 (e y).1 *
      bank (fun i : V => factors s d b i.val) (e x).2 (e y).2 :=
    partition_product (u := U.finite) (v := V.finite) (fun i => i ∈ s)
      (fun i => factors s d b i (x i) (y i))
  rw [h, hu, hv]
  have hi := bank_single (Q := Q) (X := Q) (A := U) d b
  rw [hi, bank_one]
  rfl

theorem patch_factor (s : Finset A) (d b : BadPart Q s) (E : Act Q A X) :
    patch (siteSplit Q s) d b E = bank (factors s d b) * E := by
  rw [overwrite_bank, overwrite_action]

def expense (s : Finset A) (i : A) := if i ∈ s then 1 else (0 : ℕ)

theorem expense_sum (s : Finset A) : ∑ i, expense s i = s.card := by
  simp [expense]

theorem expense_zero {s : Finset A} {i : A} (hi : expense s i = 0) : i ∉ s := by
  simpa [expense] using hi

section

variable {c : Code Q S} {u : Script G S S}

/-!
## Orthogonality of different logical letters after correctable errors
-/

theorem Corrects.cross (hc : Corrects c q u)
    {X Y : Act Q S one} (hx : X ∈ sector c q) (hy : Y ∈ sector c q)
    {i j : Wire one Q} (hij : i ≠ j) : (Xᴴ * Y) i j = 0 := by
  have he : Xᴴ * Y = ∑ a, (u.ideal.op a * X)ᴴ * (u.ideal.op a * Y) := by
    simp only [Matrix.conjTranspose_mul]
    rw [show Xᴴ * Y = Xᴴ * u.ideal.effect * Y by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp u.ideal_tp, Matrix.mul_one]]
    rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  obtain ⟨x, ha⟩ := hc.restored le_rfl (ideal_branch u a) hx
  obtain ⟨y, hb⟩ := hc.restored le_rfl (ideal_branch u a) hy
  rw [ha, hb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, c.gram]
  simp [hij]

def portion (s : Finset S) (x y : Wire S Q) :=
  factors s (fun i => x i.val) (fun i => y i.val)

theorem split_single (s : Finset S) (x y : Wire S Q) :
    (bank (portion s y x))ᴴ * bank (portion sᶜ x y) = Matrix.single x y 1 := by
  rw [← bank_single]
  unfold bank
  rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [portion, factors, hi]

theorem portion_mem (c : Code Q S) {s : Finset S} (hs : s.card ≤ q) (x y : Wire S Q) :
    bank (portion s x y) * c.embed ∈ sector c q := by
  unfold portion
  rw [← patch_factor]
  exact patch_mem c hs _ _

/-!
## Strict readout margin follows from quantum correction

If two correctable sets partitioned the block, every physical matrix
unit would have zero matrix element between different encoded letters.
-/

section

theorem Corrects.split_off (hc : Corrects c q u) {s : Finset S}
    (hs : s.card ≤ q) (ht : sᶜ.card ≤ q) {i j : Wire one Q} (hij : i ≠ j)
    (M : Act Q S S) : (c.embedᴴ * M * c.embed) i j = 0 := by
  rw [Matrix.matrix_eq_sum_single M, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun y _ => ?_
  have he := hc.cross (portion_mem c hs y x) (portion_mem c ht x y) hij
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc c.embedᴴ,
    split_single] at he
  have hx : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, he, smul_zero]

theorem Corrects.strict_margin [Nontrivial Q] (hc : Corrects c q u) :
    2 * q < Fintype.card S := by
  by_contra! he
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset S))
    (n := min q (Fintype.card S)) (by rw [card_univ]; omega)
  have ht : sᶜ.card ≤ q := by rw [card_compl]; omega
  obtain ⟨x, y, h⟩ := exists_pair_ne Q
  let i := (oneBasis Q).symm x
  let j := (oneBasis Q).symm y
  have hij : i ≠ j := (oneBasis Q).symm.injective.ne h
  have hz := hc.split_off (by omega : s.card ≤ q) ht hij
    (c.embed * Matrix.single i j (1 : ℂ) * c.embedᴴ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c.gram, Matrix.one_mul,
    Matrix.mul_assoc, c.gram, Matrix.mul_one] at hz
  simp at hz

variable {W : Target.SetUp Q}

theorem Definition20.margin (h : Definition20 G W S q ℓ) : 2 * q < Fintype.card S := by
  let _ := h.universal.alphabet_size
  exact h.corrects.strict_margin

end

end

/-!
## Physical majority with further corruption of measured symbols
-/

def copiesSpace (Q S : Ports) (n : ℕ) :=
  neighborhood (oneBlock S) n (KrausFamily.single (Code.repeat Q S))

theorem outside_symbol (s : Finset S) (b : BadPart Q s) (x : Wire S Q)
    (i : S) (hi : i ∉ s) : (siteSplit Q s).symm (b, (siteSplit Q s x).2) i = x i :=
  congrArg (fun v : BadPart Q s × GoodPart Q s => v.2 ⟨i, hi⟩)
    ((siteSplit Q s).apply_symm_apply (b, (siteSplit Q s x).2))

theorem copy_vote (q₀ : Q) {M : Act Q S one} (hm : M ∈ copiesSpace Q S n)
    (x : Wire S Q) (a : Wire one Q) (hx : M x a ≠ 0) (y : Wire S Q)
    (t : Finset S) (hy : ∀ i ∉ t, x i = y i)
    (ht : 2 * (n + t.card) < Fintype.card S) :
    Reader.voteRow S q₀ y = oneBasis Q a := by
  by_contra h
  apply hx
  refine Submodule.span_induction (p := fun N _ => N x a = 0) ?_ rfl ?_ ?_ hm
  · rintro _ ⟨s, hs, d, b, _, rfl⟩
    have he : (siteSplit Q s).symm (b, (siteSplit Q s x).2) ≠ fun _ => oneBasis Q a := by
      intro e
      apply h
      refine Reader.voted_row _ _ _ (s ∪ t) ?_ ?_
      · have h₁ := Limited.card hs
        have h₂ := card_union_le s t
        omega
      intro i hi
      have hh := not_or.mp (mt mem_union.mpr hi)
      rw [← hy i hh.2, ← outside_symbol s b x i hh.1, e]
    rw [KrausFamily.single_op]
    simp only [patch, Code.repeat, Matrix.of_apply, ite_eq_right he, ite_self]
  · intro A B _ _ ha hb
    rw [Matrix.add_apply, ha, hb, zero_add]
  intro c A _ ha
  rw [Matrix.smul_apply, ha, smul_zero]

/-!
## Absorbing preexisting local operators at the first layer

A bank of site errors can be charged to the first gate touching each
site. A charge hitting an already faulty gate may be redundant.
-/

theorem first_layer {u : Script G A B} {M : Act Q B A} (hm : Branch u n M)
    (L : A → Mat Q Q) (w : A → ℕ) (hl : ∀ i, w i = 0 → L i = 1) :
    ∃ b ≤ n + ∑ i, w i, Branch u b (M * bank L) := by
  induction u generalizing n with
  | gate j g =>
    by_cases e : ∀ i, L i = 1
    · rw [funext e, bank_one, Matrix.mul_one]
      exact ⟨n, Nat.le_add_right _ _, hm⟩
    obtain ⟨i, hi⟩ := not_forall.mp e
    have hw := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hp : w i ≠ 0 := fun he => hi (hl i he)
    exact ⟨1, by omega, Or.inr rfl⟩
  | thenDo u v hu _ =>
    obtain ⟨a, b, X, Y, rfl, hx, hy, rfl⟩ := hm
    obtain ⟨c, hc, ht⟩ := hu hx L w hl
    exact ⟨c + b, by omega, c, b, _, _, rfl, ht, hy, Matrix.mul_assoc _ _ _⟩
  | both u v hu hv =>
    obtain ⟨a, b, X, Y, rfl, hx, hy, rfl⟩ := hm
    obtain ⟨c, hc, ht⟩ := hu hx (fun i => L (.inl i)) (fun i => w (.inl i))
      (fun i => hl (.inl i))
    obtain ⟨d, hd, hs⟩ := hv hy (fun i => L (.inr i)) (fun i => w (.inr i))
      (fun i => hl (.inr i))
    refine ⟨c + d, ?_, c, d, _, _, rfl, ht, hs, ?_⟩
    · have he : (∑ i, w i) = (∑ i, w (.inl i)) + ∑ j, w (.inr j) :=
        Fintype.sum_sum_type w
      omega
    rw [bank_side, beside_mul]
  | wires u i o hu =>
    obtain ⟨P, hp, rfl⟩ := hm
    obtain ⟨b, hb, ht⟩ := hu hp (L ∘ i.symm) (w ∘ i.symm) (fun x => hl _)
    refine ⟨b, ?_, _, ht, ?_⟩
    · rwa [← Equiv.sum_comp i.symm w]
    rw [← rename_mul o i i, rename_bank]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-!
## Charging input errors and faults to the same spread budget
-/

section

theorem neighborhood_mono (a : B → O) (K : Device Q X B) (he : k ≤ n) :
    neighborhood a k K ≤ neighborhood a n K := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, hs, h⟩
  exact ⟨s, fun i => (hs i).trans he, h⟩

variable [Nonempty Q] {u : Script G A B} {p : A → J} {a : B → O}
    {E : Act Q A X} {K : Device Q X B} {M : Act Q B A}

theorem Spread.banked (h : Spread q ℓ p a E u) (hg : Eᴴ * E = 1)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hm : Branch u n M) (L : A → Mat Q Q) (w : A → ℕ)
    (hl : ∀ i, w i = 0 → L i = 1) (hw : n + ∑ i, w i ≤ b) (hb : b * ℓ ≤ q) :
    M * (bank L * E) ∈ neighborhood a (b * ℓ) K := by
  obtain ⟨c, hc, hy⟩ := first_layer hm L w hl
  rw [← Matrix.mul_assoc]
  have hle := Nat.mul_le_mul_right ℓ (hc.trans hw)
  exact neighborhood_mono a K hle (h.encoded hg hK (hle.trans hb) hy)

theorem Spread.input (h : Spread q ℓ p a E u) (hg : Eᴴ * E = 1)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hm : Branch u n M) (hk : n + k ≤ b) (hb : b * ℓ ≤ q)
    {T : Act Q A X} (ht : T ∈ neighborhood (oneBlock A) k (KrausFamily.single E)) :
    M * T ∈ neighborhood a (b * ℓ) K := by
  let U := neighborhood a (b * ℓ) K
  refine Submodule.span_induction (p := fun R _ => M * R ∈ U) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨s, hs, d, e, _, rfl⟩
    rw [KrausFamily.single_op, patch_factor]
    exact h.banked hg hK hm _ (expense s)
      (fun i hi => factors_off _ _ _ i (expense_zero hi))
      (by rw [expense_sum]; exact (Nat.add_le_add_left (Limited.card hs) n).trans hk) hb
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact U.add_mem hx hy
  intro c x _ hx
  rw [Matrix.mul_smul]
  exact U.smul_mem _ hx

end

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

/-!
## Readout from a correctable incoming block with a noisy leading recovery
-/

def finish : Script G.clocked S S := h.recovery.thenDo h.decode

theorem finish_timed : h.finish.Timed := ⟨h.repairTime, h.readSpread.choose⟩

theorem finish_branch (hk : k + n ≤ q) {M : Act Q S S} (hm : Branch h.finish n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ copiesSpace Q S n := by
  let _ := h.universal.alphabet_size
  obtain ⟨a, b, L, R, rfl, hl, hr, rfl⟩ := hm
  have hy := h.readSpread.input h.code.gram h.copies.channel hr
    (show b + a ≤ a + b by omega) (by simpa using (show a + b ≤ q by omega))
    (h.unit_spread (by omega) hl ht)
  rw [Matrix.mul_assoc]
  rwa [mul_one] at hy

theorem finish_operator (hk : k + n ≤ q) {M : Act Q S S} (hm : M ∈ histories h.finish n)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ copiesSpace Q S n := by
  let V := copiesSpace Q S n
  refine Submodule.span_induction (p := fun P _ => P * T ∈ V)
    (fun _ hp => h.finish_branch hk hp ht) ?_ ?_ ?_ hm
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro c x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem c hx

def finishRows := schedule h.finish h.finish_timed

theorem finish_vote (k : ℕ) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (j : (z.operate (z.flags F) d).Index)
      (T : Act Q S one), T ∈ sector h.code k →
    ∀ (x : Wire S Q) (a : Wire one Q), ((z.operate (z.flags F) d).op j * T) x a ≠ 0 →
    ∀ (t : Finset S), F.card + t.card ≤ q →
    ∀ (y : Wire S Q), (∀ i ∉ t, x i = y i) → Reader.voteRow S W.blank y = oneBasis Q a := by
  intro z F hk d j T ht x a hx t hb y hy
  exact copy_vote W.blank
    (h.finish_operator hk (operated_branch h.finish h.finish_timed F d j) ht)
    x a hx y t hy (by have := h.margin; omega)

/-!
## An exact measured instrument, including erroneous classical reports

The reported string can depend on every measured symbol. The bound
on corrupted positions holds separately for every raw word.
-/

section

open SupportedChannel

theorem physical_readout {D : Device Q one S} (hd : D.IsTP)
    (hs : ∀ i, D.op i ∈ sector h.code k) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (report : Wire S Q → Wire S Q),
    (∀ x, ∃ t : Finset S, F.card + t.card ≤ q ∧ ∀ i ∉ t, x i = report x i) →
    let K := (z.operate (z.flags F) d).comp D
    let read := Reader.voteRow S W.blank ∘ report
    (∀ ρ, born read (K.map ρ) = born (oneBasis Q) ρ) ∧
    ∀ (R : Ports) ρ, cq read ((K.tensorRight R.Carrier).map ρ) = cq (oneBasis Q) ρ := by
  intro z F hk d report hr K read
  have hp : ∀ i a x, K.op i x a ≠ 0 → read x = oneBasis Q a := by
    intro i a x hx
    obtain ⟨t, ht, he⟩ := hr x
    exact h.finish_vote k F hk d i.1 (D.op i.2) (hs i.2) x a hx t ht (report x) he
  let L : SupportedChannel (fun a x => read x = oneBasis Q a) :=
    ⟨K, (z.operate_tp _ _).comp hd, hp⟩
  exact ⟨L.born_map _ _ (fun _ _ hy => hy), fun _ => L.cq_map _ _ (fun _ _ hy => hy)⟩

end

end Definition20

end

/-!
## The occurrence count of a parallel procedure is the sum over its blocks
-/

section

structure ParallelRuns (u : Script G S S) (v : Script G (grid A S) (grid A S)) :
    Prop where
  size : v.events.length = Fintype.card A * u.events.length
  split : ∀ {n} {M}, Branch v n M →
    ∃ (w : A → ℕ) (H : A → Act Q S S), (∑ i, w i) = n ∧
      (∀ i, Branch u (w i) (H i)) ∧ blocks M = bank H

variable {u : Net G (Fin m) S S}

theorem single_runs (u : Net G (Fin m) S S) :
    ParallelRuns u.forget (Panel.single u (fun _ _ => ())).net := by
  constructor
  · change (u.index (fun _ => ())).events.length = _
    rw [Net.events_index, List.length_map, Net.forget, Net.events_index, List.length_map,
      show Fintype.card one = 1 from Fintype.card_unit, one_mul]
  rintro n _ ⟨M, hm, rfl⟩
  refine ⟨fun _ => n, fun _ => M, ?_, fun _ => hm, ?_⟩
  · change (∑ _ : Unit, n) = n
    rw [Fintype.sum_unique]
  exact (one_bank (Q := words S Q) (X := words S Q) M).symm

theorem ParallelRuns.pair
    {v : Panel u (B := A) (J := Unit) (fun _ _ => ())}
    {z : Panel u (B := B) (J := Unit) (fun _ _ => ())}
    (hv : ParallelRuns u.forget v.net) (hz : ParallelRuns u.forget z.net) :
    ParallelRuns u.forget
      (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net := by
  constructor
  · change (v.net.events ++ z.net.events).length = Fintype.card (A ⊕ B) * _
    rw [List.length_append, hv.size, hz.size, Fintype.card_sum, add_mul]
  rintro _ _ ⟨_, ⟨a, b, X, Y, rfl, hx, hy, rfl⟩, rfl⟩
  obtain ⟨w, L, rfl, hl, e⟩ := hv.split hx
  obtain ⟨t, R, rfl, hr, f⟩ := hz.split hy
  refine ⟨Sum.elim w t, Sum.elim L R, ?_, ?_, ?_⟩
  · exact Fintype.sum_sum_type (Sum.elim w t)
  · rintro (i | j)
    · exact hl i
    exact hr j
  change beside (blocks X) (blocks Y) = _
  rw [e, f]
  exact beside_bank (Q := words S Q) (X := words S Q) L R

end

/-!
## Charging every occurrence of every recovery pass
-/

theorem stripe_runs (u : Net G (Fin m) S S) (n : ℕ) :
    ParallelRuns u.forget (Panel.stripes u n (fun _ _ => ())).net := by
  induction n with
  | zero => exact single_runs u
  | succ n ih => exact ih.pair (single_runs u)

theorem assemble_runs (u : Net G (Fin m) S S) (A : Ports) [Nonempty A] :
    ParallelRuns u.forget (Panel.assemble u (B := A) (fun _ _ => ())).net := by
  let e := stripeOrder A
  have hs := stripe_runs u (Fintype.card A - 1)
  constructor
  · rw [Fintype.card_congr e]
    exact hs.size
  rintro n _ ⟨M, hm, rfl⟩
  obtain ⟨w, H, hw, hh, he⟩ := hs.split hm
  refine ⟨w ∘ e, H ∘ e, (Equiv.sum_comp e w).trans hw, fun i => hh (e i), ?_⟩
  change rename e e (blocks M) = _
  rw [he]
  exact rename_bank (Q := words S Q) (X := words S Q) e H

theorem parallel_runs (u : Script G S S) (A : Ports) [Nonempty A] :
    ParallelRuns u (parallelRecovery u A) := by
  have h := assemble_runs (Script.place u le_rfl) A
  rw [Script.place_forget] at h
  exact h

theorem parallel_timed {u : Script G S S} (hu : u.Timed) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).Timed :=
  (Panel.assemble (Script.place u le_rfl) (B := A) (fun _ _ => ())).timed
    ((Script.place_timed _ _).mpr hu)

theorem parallel_time (u : Script G S S) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).ticks = u.ticks :=
  (Panel.assemble (Script.place u le_rfl) (B := A) (fun _ _ => ())).time.trans
    (Script.place_ticks _ _)

theorem parallel_space (u : Script G S S) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).space = Fintype.card A * u.space := by
  rw [parallelRecovery, Panel.space, Script.place_space]

/-!
## Expanding the tensor of subspaces with different error sets per block
-/

theorem matrix_terms {D : Set (Mat X Y)} {M : Mat X Y}
    (hm : M ∈ Submodule.span ℂ D) :
    ∃ (s : Finset D) (f : D → ℂ), M = ∑ j : s, f j.val • j.val.val := by
  classical
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_iff_linearCombination ℂ D M).mp hm
  refine ⟨l.support, l, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact (sum_attach l.support (fun j => l j • j.val)).symm

theorem bank_span {D : A → Set (Mat X Y)} {L : A → Mat X Y}
    (hl : ∀ i, L i ∈ Submodule.span ℂ (D i)) :
    bank L ∈ Submodule.span ℂ {M | ∃ T : A → Mat X Y, (∀ i, T i ∈ D i) ∧ M = bank T} := by
  classical
  choose s f hf using fun i => matrix_terms (hl i)
  let a := fun (t : ∀ i, s i) => ∏ i, f i (t i).val
  let R := fun (t : ∀ i, s i) i => (t i).val.val
  have he : bank L = ∑ t : ∀ i, s i, a t • bank (R t) := by
    ext x y
    rw [bank, Matrix.piKronecker_apply, Matrix.sum_apply]
    simp only [hf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun t _ => prod_mul_distrib
  rw [he]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨R t, fun i => (t i).val.property, rfl⟩

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
