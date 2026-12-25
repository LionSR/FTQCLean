/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateNoise
import FTQCLean.FT.AharonovBenOr.Computation.Direct.UnitSpread

/-!
# The two spread conditions differ

Definition 17 of Aharonov and Ben-Or adds one fault at a time (`StepwiseSpread`). The condition
which the threshold theorems use counts all faults at once (`Spread`), and
`StepwiseSpread.spread` derives it from the printed one. The converse is false:
`spread_not_stepwise` gives a circuit with spread one for two errors in the counted sense but not in
the printed sense.

The circuit prepares two bits `00` from nothing, in two time steps. In the first step two gates
prepare the pairs `a₁a₂ = 00` and `c₁c₂ = 00`. In the second step two gates compute the output bits
`a₁ ∧ c₁` and `a₂ ∧ c₂`. A fault at one of the pairs is harmless, since the other pair is zero, and
a fault at an output gate damages one bit. Two faults damage at most the two bits there are. So the
counted condition holds. But faults at both pairs can change the output to `11`: the noise at the
first pair alone damages no bit, and one more fault damages two.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D : Ports} {G : Alphabet Q} {J K O : Type}

open scoped ComplexOrder

/-!
## Channels which take values
-/

/-- The channel which measures all wires, applies the function `f` and prepares the result. -/
def valueMap (f : Wire A Q → Wire B Q) : Device Q A B :=
  ⟨Wire A Q, fun x => Matrix.single (f x) x 1⟩

theorem valueMap_tp (f : Wire A Q → Wire B Q) : (valueMap f).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change (∑ x : Wire A Q, (Matrix.single (f x) x (1 : ℂ))ᴴ * Matrix.single (f x) x 1 :
    Act Q A A) = 1
  simp_rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, star_one, mul_one]
  exact Matrix.sum_single_one

/-- Every operator of a channel only relates basis states which satisfy `r`. -/
def Obeys (r : Wire A Q → Wire B Q → Prop) : Space Q B A where
  carrier := {M | ∀ y x, M y x ≠ 0 → r x y}
  zero_mem' _ _ h := (h rfl).elim
  add_mem' {M N} hm hn y x h := by
    by_contra hr
    refine h ?_
    rw [Matrix.add_apply, not_not.mp fun h' => hr (hm y x h'), not_not.mp fun h' => hr (hn y x h'),
      add_zero]
  smul_mem' c M hm y x h := hm y x fun h' => h (by rw [Matrix.smul_apply, h', smul_zero])

theorem valueMap_obeys (f : Wire A Q → Wire B Q) (i : Wire A Q) :
    (valueMap f).op i ∈ Obeys fun x y => y = f x := by
  intro y x h
  change Matrix.single (f i) i (1 : ℂ) y x ≠ 0 at h
  rw [Matrix.single_apply] at h
  obtain ⟨rfl, rfl⟩ := of_not_not fun hn => h (ite_eq_right hn)
  rfl

theorem Obeys.mul {r : Wire B Q → Wire C Q → Prop} {s : Wire A Q → Wire B Q → Prop}
    {M : Act Q C B} {N : Act Q B A} (hm : M ∈ Obeys r) (hn : N ∈ Obeys s) :
    M * N ∈ Obeys fun x z => ∃ y, s x y ∧ r y z := by
  intro z x h
  rw [Matrix.mul_apply] at h
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, hn y x (right_ne_zero_of_mul hy), hm z y (left_ne_zero_of_mul hy)⟩

/-- The relation between the basis states of input and output which the relations `r` of the gates
allow. -/
def Net.Follows (r : J → ∀ g, Wire (G.input g) Q → Wire (G.output g) Q → Prop) :
    {A B : Ports} → Net G J A B → Wire A Q → Wire B Q → Prop
  | _, _, .gate j g, x, y => r j g x y
  | _, _, .thenDo u v, x, z => ∃ y, Follows r u x y ∧ Follows r v y z
  | _, _, .both u v, x, y => Follows r u (split _ _ Q x).1 (split _ _ Q y).1 ∧
      Follows r v (split _ _ Q x).2 (split _ _ Q y).2
  | _, _, .wires u i o, x, y => Follows r u (move Q i x) (move Q o y)

theorem Net.run_follows {r : J → ∀ g, Wire (G.input g) Q → Wire (G.output g) Q → Prop}
    {h : J → Bool} {d : Hardware G J}
    (hf : ∀ j g, h j = true → ∀ i, (d.replace j g).op i ∈ Obeys (r j g))
    (hc : ∀ j g, h j = false → ∀ i, (G.gate g).op i ∈ Obeys (r j g))
    (u : Net G J A B) (i) : (u.run h d).op i ∈ Obeys (u.Follows r) := by
  induction u with
  | gate j g =>
    revert i
    cases hj : h j
    · rw [show (Net.gate j g).run h d = G.gate g by rw [Net.run, hj, ite_eq_right Bool.noConfusion]]
      exact hc j g hj
    rw [show (Net.gate j g).run h d = d.replace j g by rw [Net.run, ite_eq_left hj]]
    exact hf j g hj
  | thenDo u v hu hv => exact Obeys.mul (hv i.1) (hu i.2)
  | both u v hu hv =>
    intro y x hn
    exact ⟨hu i.1 _ _ (left_ne_zero_of_mul hn), hv i.2 _ _ (right_ne_zero_of_mul hn)⟩
  | wires u e o hu => exact fun y x hn => hu i _ _ hn

namespace ComputationCode

/-- If all output states of a channel agree with `z` outside `t`, an observable outside `t` has the
value it has on `z`. -/
theorem pull_fixed {N : Device Q A B} (hn : N.IsTP) {t : Finset B} {z : Wire B Q}
    (h : ∀ i, N.op i ∈ Obeys fun _ y => ∀ b ∉ t, y b = z b) {M : Act Q B B}
    (hm : M ∈ seenBy Q fun b : B => b ∉ t) : N.adjoint.map M = M z z • 1 := by
  have hs (y y' : Wire B Q) (hy : ∀ b ∉ t, y b = z b) (hy' : ∀ b ∉ t, y' b = z b) :
      M y y' = M z z * (1 : Act Q B B) y y' := by
    refine Submodule.span_induction (p := fun M _ => M y y' = M z z * (1 : Act Q B B) y y')
      ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨X, hx, rfl⟩
      rw [← bank_one]
      simp only [bank, Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases hb : b ∈ t
      · rw [hx b (not_not.mpr hb), Matrix.one_apply_eq, one_mul]
      rw [hy b hb, hy' b hb, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.zero_apply, Matrix.zero_apply, zero_mul]
    · intro K L _ _ hk hl
      rw [Matrix.add_apply, Matrix.add_apply, hk, hl, add_mul]
    intro c K _ hk
    rw [Matrix.smul_apply, Matrix.smul_apply, hk, smul_mul_assoc]
  have hi (i) : (N.op i)ᴴ * M * N.op i = M z z • ((N.op i)ᴴ * N.op i) := by
    ext x x'
    rw [Matrix.smul_apply, ← Matrix.mul_one (N.op i)ᴴ, Matrix.mul_apply, Matrix.mul_apply,
      smul_eq_mul, mul_sum]
    refine sum_congr rfl fun y' _ => ?_
    rw [← mul_assoc, Matrix.mul_apply, Matrix.mul_apply, sum_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases h₁ : N.op i y x = 0
    · simp [Matrix.conjTranspose_apply, h₁]
    by_cases h₂ : N.op i y' x' = 0
    · simp [h₂]
    rw [Matrix.mul_one, hs y y' (h i y x h₁) (h i y' x' h₂)]
    ring
  rw [pull_sum, LinearMap.sum_apply]
  simp only [sandwich_apply, hi]
  rw [← smul_sum]
  exact congrArg _ (KrausFamily.isTP_iff_effect_eq_one.mp hn)

/-- Channels whose output states agree with `z` outside `t` give the same state outside `t`. -/
theorem outside_fixed {N L : Device Q A B} (hn : N.IsTP) (hl : L.IsTP) {t : Finset B}
    {z : Wire B Q} (h : ∀ i, N.op i ∈ Obeys fun _ y => ∀ b ∉ t, y b = z b)
    (k : ∀ i, L.op i ∈ Obeys fun _ y => ∀ b ∉ t, y b = z b) {R : Ports}
    (σ : Act Q (side A R) (side A R)) :
    outside t (withReference N σ) = outside t (withReference L σ) :=
  outside_agree (fun _ hm => (pull_fixed hn h hm).trans (pull_fixed hl k hm).symm) σ

/-!
## Two bits prepared by four gates
-/

namespace TwoBits

local instance noStartSites : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

/-- Bits. -/
abbrev bit : Ports := .of Bool

/-- Two wires. -/
abbrev two : Ports := side one one

/-- `true` prepares two zeros, `false` computes the conjunction of two bits. -/
abbrev inputs : Bool → Ports
  | true => start
  | false => two

/-- The output wires of the two gates. -/
abbrev outputs : Bool → Ports
  | true => two
  | false => one

/-- The value of the output of a gate. -/
def value : ∀ g, Wire (inputs g) bit → Wire (outputs g) bit
  | true => fun _ _ => false
  | false => fun x _ => x (.inl ()) && x (.inr ())

/-- The two gates. -/
abbrev gates : Alphabet bit :=
  ⟨Bool, inputs, outputs, fun g => valueMap (value g), fun g => valueMap_tp (value g)⟩

/-- Two pairs of zeros, and the conjunctions of their first bits and of their second bits. -/
def circuit {J : Type} (i j k l : J) : Net gates J start two :=
  ((Net.gate (G := gates) i true).both (Net.gate (G := gates) j true)).wires
      (Equiv.equivOfIsEmpty Empty (Empty ⊕ Empty))
      (Equiv.sumSumSumComm Unit Unit Unit Unit) |>.thenDo
    ((Net.gate (G := gates) k false).both (Net.gate (G := gates) l false))

/-- The circuit as a procedure. -/
def procedure : Script gates start two := circuit () () () ()

theorem procedure_timed : procedure.Timed := ⟨⟨trivial, trivial, rfl⟩, trivial, trivial, rfl⟩

/-- The gates of the procedure, numbered by its own locations. -/
theorem exists_place : ∃ i j k l, [i, j, k, l].Nodup ∧
    Script.place procedure le_rfl = circuit i j k l := by
  let e := Script.slot procedure le_rfl
  let s : List ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) :=
    [.inl (.inl ()), .inl (.inr ()), .inr (.inl ()), .inr (.inr ())]
  have hs : s.Nodup := by decide
  exact ⟨e (.inl (.inl ())), e (.inl (.inr ())), e (.inr (.inl ())), e (.inr (.inr ())),
    hs.map e.injective, rfl⟩

/-- What a gate can do: a gate without a fault gives its value, and a faulty one satisfies `P`. -/
def allowed {J : Type} (h : J → Bool) (P : ∀ B : Ports, Wire B bit → Prop) (j : J)
    (g : gates.Symbol) (x : Wire (gates.input g) bit) (y : Wire (gates.output g) bit) : Prop :=
  (h j = false → y = value g x) ∧ (h j = true → P _ y)

theorem follows {J : Type} {h : J → Bool} {P : ∀ B : Ports, Wire B bit → Prop}
    {i j k l : J} {x : Wire start bit} {y : Wire two bit}
    (hf : (circuit i j k l).Follows (allowed h P) x y) :
    ∃ p q : Wire two bit, (h i = false → p = fun _ => false) ∧ (h i = true → P two p) ∧
      (h j = false → q = fun _ => false) ∧ (h j = true → P two q) ∧
      (h k = false → y (.inl ()) = (p (.inl ()) && q (.inl ()))) ∧
      (h l = false → y (.inr ()) = (p (.inr ()) && q (.inr ()))) := by
  obtain ⟨w, ⟨hi, hj⟩, hk, hl⟩ := hf
  exact ⟨_, _, hi.1, hi.2, hj.1, hj.2, fun h' => congrFun (hk.1 h') (),
    fun h' => congrFun (hl.1 h') ()⟩

/-- The operators of a noisy run, from the faulty gates. -/
theorem path_follows {J : Type} (h : J → Bool) (u : Net gates J A B) (hu : u.events.Nodup) :
    u.path h ≤ Obeys (u.Follows (allowed h fun _ _ => True)) := by
  classical
  rw [Net.path_eq_span_histories _ _ hu]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨N, a, rfl⟩
  exact Net.run_follows
    (fun j g hj i y x _ => ⟨fun h' => absurd (hj.symm.trans h') Bool.noConfusion, fun _ => trivial⟩)
    (fun j g hj i y x hn =>
      ⟨fun _ => valueMap_obeys _ _ _ _ hn, fun h' => absurd (hj.symm.trans h') Bool.noConfusion⟩)
    u a

/-- The output bits which faults at the given gates can damage. -/
def damaged (i j k l : Bool) : Finset two :=
  if i && j then univ else (if k then {.inl ()} else ∅) ∪ if l then {.inr ()} else ∅

theorem damaged_card : ∀ i j k l : Bool,
    (damaged i j k l).card ≤ i.toNat + j.toNat + k.toNat + l.toNat := by
  decide

theorem undamaged_left : ∀ i j k l : Bool, (.inl () : two) ∉ damaged i j k l →
    k = false ∧ (i = false ∨ j = false) := by
  intro i j k l h
  cases i <;> cases j <;> cases k <;>
    first
    | exact ⟨rfl, .inl rfl⟩
    | exact ⟨rfl, .inr rfl⟩
    | exact (h (mem_univ _)).elim
    | exact (h (mem_union_left _ (mem_singleton_self _))).elim

theorem undamaged_right : ∀ i j k l : Bool, (.inr () : two) ∉ damaged i j k l →
    l = false ∧ (i = false ∨ j = false) := by
  intro i j k l h
  cases i <;> cases j <;> cases l <;>
    first
    | exact ⟨rfl, .inl rfl⟩
    | exact ⟨rfl, .inr rfl⟩
    | exact (h (mem_univ _)).elim
    | exact (h (mem_union_right _ (mem_singleton_self _))).elim

theorem damaged_spec {J : Type} {h : J → Bool} {i j k l : J} {x : Wire start bit}
    {y : Wire two bit}
    (hf : (circuit i j k l).Follows (allowed h fun _ _ => True) x y) (b : two)
    (hb : b ∉ damaged (h i) (h j) (h k) (h l)) : y b = false := by
  obtain ⟨p, q, hi, -, hj, -, hk, hl⟩ := follows hf
  rcases b with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · obtain ⟨h₁, h₂ | h₂⟩ := undamaged_left _ _ _ _ hb
    · exact (hk h₁).trans (by rw [hi h₂]; rfl)
    exact (hk h₁).trans (by rw [hj h₂]; exact Bool.and_false _)
  obtain ⟨h₁, h₂ | h₂⟩ := undamaged_right _ _ _ _ hb
  · exact (hl h₁).trans (by rw [hi h₂]; rfl)
  exact (hl h₁).trans (by rw [hj h₂]; exact Bool.and_false _)

/-- With two errors in the counted sense, the procedure has spread one. -/
theorem spread (p : start → K) :
    Spread 2 1 p (oneBlock two) (1 : Act bit start start) procedure := by
  refine ⟨procedure_timed, ?_⟩
  intro z R ρ _ _ σ _ _ base f hdev F hb bounds _ d
  have hσ : σ = base := by
    obtain ⟨t, -, ht⟩ := hdev
    rw [show t = ∅ from eq_empty_of_forall_notMem fun a => a.elim] at ht
    exact eq_of_outside ht
  obtain ⟨i, j, k, l, hn, he⟩ := exists_place
  let h := z.flags F
  have hcard : (damaged (h i) (h j) (h k) (h l)).card ≤ F.card := by
    refine (damaged_card _ _ _ _).trans_eq ?_
    have e : Reorders (Script.place procedure le_rfl) z.net := Net.timeline_spec _ _
    rw [← ledger_count z (schedule_once _ procedure_timed) F, Net.fired,
      ← (e.events.filter h).length_eq, he]
    change _ = ([i, j, k, l].filter h).length
    simp only [List.filter]
    cases h i <;> cases h j <;> cases h k <;> cases h l <;> rfl
  refine ⟨damaged (h i) (h j) (h k) (h l), fun o => ?_, ?_⟩
  · refine (@card_filter_le _ _ _ (_)).trans (hcard.trans ?_)
    exact (mul_one F.card).ge.trans (Nat.le_add_left _ _)
  rw [hσ]
  refine outside_fixed (z.operate_tp h d) procedure.ideal_tp (z := fun _ => false) ?_ ?_ _
  · intro a y x hx b hb
    have hm := schedule_path procedure procedure_timed h (operated_path _ h d a)
    rw [he] at hm
    exact damaged_spec (path_follows h (circuit i j k l) hn hm y x hx) b hb
  intro a y x hx b _
  have hm := path_follows (fun _ => false) (circuit 0 1 2 3 : Net gates (Fin 4) _ _) (by decide)
    (Net.ideal_mem _ a) y x hx
  exact damaged_spec hm b (by simp [damaged])

/-- The noise which sets all output bits of the faulty gates to one. -/
def ones (J : Type) : PostGate gates J :=
  ⟨fun _ _ => valueMap fun _ _ => true, fun _ _ => valueMap_tp _⟩

/-- Faults at both pairs can set both output bits to one. -/
theorem run_ones {J : Type} {h : J → Bool} {i j k l : J} (hi : h i = true) (hj : h j = true)
    (hk : h k = false) (hl : h l = false) (a) :
    ((circuit i j k l).run h (ones J).after).op a ∈ Obeys fun _ y => y = fun _ => true := by
  intro y x hx
  have hf := Net.run_follows (r := allowed h fun _ y => y = fun _ => true)
    (fun j g hj i y x hx => ⟨fun h' => absurd (hj.symm.trans h') Bool.noConfusion, fun _ => by
      obtain ⟨w, -, hw⟩ := Obeys.mul (valueMap_obeys _ _) (valueMap_obeys _ _) y x hx
      exact hw⟩)
    (fun j g hj i y x hn =>
      ⟨fun _ => valueMap_obeys _ _ _ _ hn, fun h' => absurd (hj.symm.trans h') Bool.noConfusion⟩)
    (circuit i j k l) a y x hx
  obtain ⟨p, q, -, hp, -, hq, h₁, h₂⟩ := follows hf
  funext b
  rcases b with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · rw [hp hi, hq hj] at h₁
    exact h₁ hk
  rw [hp hi, hq hj] at h₂
  exact h₂ hl

/-- The state after the preparation of a basis state. -/
theorem prepared {N : Device bit start two} (hn : N.IsTP) {z : Wire two bit}
    (h : ∀ i, N.op i ∈ Obeys fun _ y => y = z) :
    withReference N (1 : Act bit (side start start) (side start start)) = BasisCase.state z := by
  have he : withReference N (1 : Act bit (side start start) (side start start)) =
      withReference (KrausFamily.single (loadWord z)) 1 := by
    refine eq_of_outside (outside_fixed hn (loadWord_tp z) (z := z)
      (fun i y x hx b _ => congrFun (h i y x hx) b) (fun i y x hx b _ => ?_) _)
    refine congrFun (of_not_not fun hn => hx ?_) b
    exact ite_eq_right hn
  let _ : Unique (Wire (side start start) bit) :=
    ⟨⟨fun a => a.elim Empty.elim Empty.elim⟩, fun _ => funext fun a => a.elim nofun nofun⟩
  have hb : beside (loadWord z) (1 : Act bit start start) =
      Matrix.of fun a _ => if a = (split two start bit).symm (z, default) then 1 else 0 := by
    ext a x
    change (if (split two start bit a).1 = z then (1 : ℂ) else 0) *
      (1 : Act bit start start) _ _ = _
    rw [Subsingleton.elim (split two start bit a).2 (split start start bit x).2,
      Matrix.one_apply_eq, mul_one]
    refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) (fun _ => rfl)
    · exact (Equiv.eq_symm_apply _).mpr (Prod.ext h (Subsingleton.elim _ _))
    exact congrArg Prod.fst ((Equiv.eq_symm_apply _).mp h)
  rw [he, BasisCase.state, Entrance.density_formula]
  change ∑ _ : Unit × Unit, beside (loadWord z) (1 : Act bit start start) * 1 *
    (beside (loadWord z) (1 : Act bit start start))ᴴ = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, hb, Matrix.mul_one]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique, Fintype.sum_unique]
  rfl

/-- The state of no wires. -/
abbrev empty : Act bit (side start start) (side start start) := 1

theorem empty_kept :
    withReference (KrausFamily.single (1 : Act bit start start)) empty = empty := by
  have h : beside (1 : Act bit start start) (1 : Act bit start start) = 1 :=
    (congrArg (Matrix.submatrix · _ _) Matrix.one_kronecker_one).trans
      (Matrix.submatrix_one_equiv _)
  change ∑ _ : Unit × Unit, beside (1 : Act bit start start) (1 : Act bit start start) * 1 *
    (beside (1 : Act bit start start) (1 : Act bit start start))ᴴ = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, h, Matrix.mul_one,
    Matrix.conjTranspose_one, Matrix.mul_one]

theorem empty_trace : empty.trace = 1 := by
  let _ : Unique (Wire (side start start) bit) :=
    ⟨⟨fun a => a.elim Empty.elim Empty.elim⟩, fun _ => funext fun a => a.elim nofun nofun⟩
  rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]

theorem ideal_state : withReference procedure.ideal empty = BasisCase.state fun _ => false := by
  refine prepared procedure.ideal_tp fun a y x hx => funext fun b => ?_
  have hm := path_follows (fun _ => false) (circuit 0 1 2 3 : Net gates (Fin 4) _ _) (by decide)
    (Net.ideal_mem _ a) y x hx
  exact damaged_spec hm b (by simp [damaged])

/-- The noise at one pair leaves the output unchanged. -/
theorem first_state {i j k l : Fin procedure.events.length} (hn : [i, j, k, l].Nodup)
    (he : Script.place procedure le_rfl = circuit i j k l)
    {h : Fin procedure.events.length → Bool} (hj : h j = false) (hk : h k = false)
    (hl : h l = false) (d : (schedule procedure procedure_timed).Noise h) :
    withReference ((schedule procedure procedure_timed).operate h d) empty =
      BasisCase.state fun _ => false := by
  refine prepared (Rows.operate_tp h _ d) fun a y x hx => funext fun b => ?_
  have hm := schedule_path procedure procedure_timed h (operated_path _ h d a)
  rw [he] at hm
  refine damaged_spec (path_follows h (circuit i j k l) hn hm y x hx) b ?_
  rw [hj, hk, hl]
  simp [damaged]

/-- Some noise at both pairs changes both output bits. -/
theorem second_state {i j k l : Fin procedure.events.length}
    (he : Script.place procedure le_rfl = circuit i j k l)
    {h : Fin procedure.events.length → Bool} (hi : h i = true) (hj : h j = true)
    (hk : h k = false) (hl : h l = false) :
    ∃ d : (schedule procedure procedure_timed).Noise h,
      withReference ((schedule procedure procedure_timed).operate h d) empty =
        BasisCase.state fun _ => true := by
  obtain ⟨d, hd⟩ := Rows.exists_noise h (ones _) (schedule procedure procedure_timed)
  have e : Reorders (Script.place procedure le_rfl) (schedule procedure procedure_timed).net :=
    Net.timeline_spec _ _
  have hr := e.run (switch h (ones _).after)
  rw [switch_run, switch_run, he] at hr
  refine ⟨d, (ref_congr (hd.trans hr) _).trans ?_⟩
  exact prepared (Net.run_tp _ _ _) (run_ones hi hj hk hl)

/-- With two errors in the sense of Definition 17, the procedure does not have spread one. -/
theorem not_stepwise (p : start → K) :
    ¬StepwiseSpread 2 1 p (oneBlock two) (1 : Act bit start start) procedure := by
  classical
  rintro ⟨ht, hc⟩
  obtain ⟨i, j, k, l, hn, he⟩ := exists_place
  have e : Reorders (Script.place procedure le_rfl) (schedule procedure ht).net :=
    Net.timeline_spec _ _
  have hm (a) (ha : a ∈ [i, j, k, l]) : a ∈ (schedule procedure ht).net.events.toFinset := by
    rw [List.mem_toFinset, ← e.events.mem_iff, he]
    exact ha
  have hflag (F : Finset (schedule procedure ht).net.Live) (a) (ha : a ∈ [i, j, k, l]) :
      (schedule procedure ht).flags F a = decide (⟨a, hm a ha⟩ ∈ F) := by
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => mem_map.mpr ⟨_, h, rfl⟩⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    exact hx
  let I : (schedule procedure ht).net.Live := ⟨i, hm i (by simp)⟩
  let J : (schedule procedure ht).net.Live := ⟨j, hm j (by simp)⟩
  have hd := hn
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false] at hd
  obtain ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, -⟩ := hd
  have hJ : J ∉ ({I} : Finset _) := fun h =>
    hij (congrArg Subtype.val (mem_singleton.mp h)).symm
  have hgrow := hc start empty Matrix.PosSemidef.one empty_trace empty Matrix.PosSemidef.one
    empty_trace 0 (by rw [empty_kept]; exact .refl _ _ _) {I} J hJ (by simp) (fun _ => 0)
  rw [empty_kept, ideal_state] at hgrow
  have hfirst := hgrow fun d => by
    beta_reduce
    rw [first_state hn he (h := (schedule procedure ht).flags {I}) ?_ ?_ ?_ d]
    · exact .refl _ _ _
    · rw [hflag _ j (by simp)]
      exact decide_eq_false hJ
    · rw [hflag _ k (by simp)]
      exact decide_eq_false fun h => hik (congrArg Subtype.val (mem_singleton.mp h)).symm
    rw [hflag _ l (by simp)]
    exact decide_eq_false fun h => hil (congrArg Subtype.val (mem_singleton.mp h)).symm
  obtain ⟨d, hd⟩ := second_state he (h := (schedule procedure ht).flags (insert J {I}))
    (by
      rw [hflag _ i (by simp)]
      exact decide_eq_true (mem_insert_of_mem (mem_singleton_self I)))
    (by
      rw [hflag _ j (by simp)]
      exact decide_eq_true (mem_insert_self J _))
    (by
      rw [hflag _ k (by simp)]
      refine decide_eq_false fun h => ?_
      rcases mem_insert.mp h with h | h
      · exact hjk (congrArg Subtype.val h).symm
      exact hik (congrArg Subtype.val (mem_singleton.mp h)).symm)
    (by
      rw [hflag _ l (by simp)]
      refine decide_eq_false fun h => ?_
      rcases mem_insert.mp h with h | h
      · exact hjl (congrArg Subtype.val h).symm
      exact hil (congrArg Subtype.val (mem_singleton.mp h)).symm)
  have hsecond := hfirst d
  beta_reduce at hsecond
  rw [hd] at hsecond
  obtain ⟨t, ht, hb⟩ := (BasisCase.deviates_iff _ _ _).mp hsecond
  have hu : t = univ := eq_univ_of_forall fun b => by
    by_contra hn
    exact Bool.noConfusion (hb b hn)
  rw [hu] at ht
  exact absurd ht (by decide)

end TwoBits

/-- The condition of Definition 17, with one more fault at a time, is strictly stronger than the
condition which counts all faults at once: the converse of `StepwiseSpread.spread` is false. -/
theorem spread_not_stepwise : ∃ (Q B : Ports) (G : Alphabet Q) (u : Script G start B),
    Spread 2 1 (oneBlock start) (oneBlock B) (1 : Act Q start start) u ∧
      ¬StepwiseSpread 2 1 (oneBlock start) (oneBlock B) (1 : Act Q start start) u :=
  ⟨_, _, _, TwoBits.procedure, TwoBits.spread _, TwoBits.not_stepwise _⟩

end ComputationCode

end

end FTQCLean.AharonovBenOr.Network
