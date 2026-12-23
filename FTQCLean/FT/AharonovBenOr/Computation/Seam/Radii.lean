/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Signal
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Threshold

/-!
# Radius maps on the wires of a circuit

Different damage radii on the wires of one cut, their serial and parallel composition, and the local
decisions of a synchronized circuit at spread two.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

section

variable {W : Target.SetUp Q} {c : Code Q S}

open Target

/-!
## Timed replacements at the two-spread bound
-/

section

variable (h : Definition20 (alphabet W) W S q ℓ)

theorem admission (hq : 2 * ℓ ≤ q) (hc : n = 0 ∨ k = 1) :
    n = 0 ∨ (k + 1) * ℓ ≤ q := hc.imp_right (fun e => by rw [e]; exact hq)

local instance oneRow : Nonempty one.Carrier := ⟨()⟩

def waiting (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) :
    Station (alphabet W).clocked h.code ℓ
      (Submodule.span ℂ (Set.range (Alphabet.idle Q).op)) := by
  let _ := h.sites
  refine Station.lastTick (station h hl hq h.hold_timed ?_)
  intro n k hn hk hc M hm
  exact h.hold_step_at hl (by omega) hk (admission hq hc)
    (single_op_mem (1 : Act Q one one)) hn hm

def stations (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (g : (alphabet W).clocked.Symbol) :
    Station (alphabet W).clocked h.code ℓ (alphabetSpace (alphabet W).clocked g) := by
  let _ := h.sites
  let _ := h.universal.fan_in
  have hk : ℓ ≤ q := by omega
  rcases g with _ | (u | _ | _ | _)
  · exact waiting h hl hq
  · change Station _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single u.val.val).op))
    refine station (B := W.arity) (A := W.arity) h hl hq (h.armed_timed u) ?_
    intro n k hn hr hc M hm
    exact h.armed_step_at u hl hk hr (admission hq hc) (single_op_mem u.val.val) hn hm
  · exact waiting h hl hq
  · let x := loadWord (A := one) (Q := Q) (fun _ => W.blank)
    change Station _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single x).op))
    refine station (B := one) (A := start) h hl hq h.startWide_timed ?_
    intro n k hn hr _ M hm
    exact limit_read hr (h.startWide_step hn hk (single_op_mem x) hm)
  exact disposal h hk

theorem station_tail (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (t : ℕ) :
    WaitTail ((stations h hl hq none).make t) := by
  let _ := h.sites
  exact tail_parallel (tail_delay (alphabet W) S t) one

def prepared (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) :
    Prepared W h.code 0 ℓ :=
  let _ := clockedFinite hf
  Recipes.prepare (W := W) (fun g => (stations h hl hq g).toTile) (station_tail h hl hq)

end

/-!
## Signals for the synchronized book including physically released wires
-/

section

def Holds (P : Book G S m) (c : Code Q S) (ℓ : ℕ) :=
  ∀ g a, ∃ s, Legal c ℓ (alphabetSpace G g) (P.recipe g) a s

variable (h : Definition20 (alphabet W) W S q ℓ)

variable (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

theorem release {P : Book (alphabet W).clocked S m} (d : Released (P.recipe none))
    (hk : ℓ ≤ q) (hp : Holds P h.code ℓ) : Holds d.book h.code ℓ := by
  intro g a
  rcases g with _ | (x | _ | _ | _)
  · obtain ⟨s, hs, he⟩ := hp none a
    refine ⟨s, hs, fun h₂ => ?_⟩
    rintro _ ⟨M, hm, rfl⟩
    change M ∈ ((P.recipe none).wires (Equiv.refl _) (Equiv.refl _)).path a at hm
    rw [Net.path] at hm
    obtain ⟨N, hn, rfl⟩ := hm
    exact he h₂ (blocks_mem hn)
  · exact hp (some (Instruction.apply x)) a
  · exact hp (some Instruction.wait) a
  · exact hp (some Instruction.fresh) a
  let _ := h.universal.alphabet_size
  exact ⟨.quiet, Nat.zero_le _, fun _ _ _ => dispose h hk _⟩

theorem prepared_holds (hf : W.letters.Finite) (hm : (prepared h hf hl hq).count ≤ m) :
    Holds ((prepared h hf hl hq).matched hm) h.code ℓ := by
  refine release h ((prepared h hf hl hq).released hm) (by omega) ?_
  intro g a
  let L := prepared h hf hl hq
  have he : State h.code ℓ (L.script g) (alphabetSpace (alphabet W).clocked g) :=
    (stations h hl hq g).valid (L.time - (stations h hl hq g).duration)
  exact State.place he ((L.size g).trans hm) a

end

end

section

variable {c : Code Q S} {a : A → ℕ} {b : B → ℕ} {d : C → ℕ} {f : F → ℕ}

/-!
## Different radii at different wires of a single cut
-/

def Input (c : Code Q S) (a : A → ℕ) (α : A → Bool) (L : A → Mat Q (words S Q)) :=
  ∀ i, α i = false → (cut c (a i)).read (L i)

def Output (c : Code Q S) (b : B → ℕ) (β : B → Bool) (R : B → Mat (words S Q) Q) :=
  ∀ i, β i = false → (cut c (b i)).write (R i)

def across (c : Code Q S) (a : A → ℕ) (b : B → ℕ) (α : A → Bool) (β : B → Bool)
    (U : Space Q B A) : Space (words S Q) B A :=
  Submodule.span ℂ {T | ∃ (L : A → Mat Q (words S Q)) (R : B → Mat (words S Q) Q)
    (G : Act Q B A), Input c a α L ∧ Output c b β R ∧ G ∈ U ∧ T = bank R * G * bank L}

theorem factor {α : A → Bool} {β : B → Bool}
    {U : Space Q B A} {L : A → Mat Q (words S Q)} {R : B → Mat (words S Q) Q}
    {G : Act Q B A} (hl : Input c a α L) (hr : Output c b β R) (hg : G ∈ U) :
    bank R * G * bank L ∈ across c a b α β U :=
  Submodule.subset_span ⟨_, _, _, hl, hr, hg, rfl⟩

theorem splice {L : A → Mat Q (words S Q)} {T : A → Mat (words S Q) Q}
    {α β : A → Bool} (hl : Input c a α L) (ht : Output c a β T) :
    ∃ M N : A → Mat Q Q, Allows Scalar α M ∧ Allows Scalar β N ∧
      bank L * bank T = bank M * bank N := by
  choose M N hm hn he using fun i => (cut c (a i)).split_wire (hl i) (ht i)
  refine ⟨M, N, hm, hn, ?_⟩
  rw [bank_mul, bank_mul, funext he]

structure Fit (c : Code Q S) (a : A → ℕ) (b : B → ℕ)
    (U : Space Q B A) (V : Space (words S Q) B A) where
  input : A → Bool
  output : B → Bool
  before : RightClosed U input
  after : LeftClosed U output
  inside : V ≤ across c a b input output U

def Fit.restrict {U : Space Q B A} {V W : Space (words S Q) B A}
    (h : Fit c a b U V) (hw : W ≤ V) : Fit c a b U W :=
  ⟨_, _, h.before, h.after, hw.trans h.inside⟩

def Fit.bad (c : Code Q S) (a : A → ℕ) (b : B → ℕ)
    (x : Q) (V : Space (words S Q) B A) : Fit c a b ⊤ V where
  input := Broken A
  output := Broken B
  before := by intro _ _ _ _; exact Submodule.mem_top
  after := by intro _ _ _ _; exact Submodule.mem_top
  inside := by
    refine le_trans ((cut c 0).broken x V) (Submodule.span_mono ?_)
    rintro _ ⟨L, T, F, _, _, hF, rfl⟩
    exact ⟨L, T, F, (fun _ e => by cases e), (fun _ e => by cases e), hF, rfl⟩

def Fit.good {U : Space Q B A} {V : Space (words S Q) B A} (ha : ∀ i, a i ≤ k)
    (h : V ≤ lanes c k b U) : Fit c a b U V where
  input := Clean A
  output := Clean B
  before := right_clean U
  after := left_clean U
  inside := by
    refine h.trans (Submodule.span_mono ?_)
    rintro _ ⟨L, T, F, hl, ht, hf, rfl⟩
    exact ⟨_, _, _, fun i _ => ⟨L i, fun R hr => hl i R (sector_mono c (ha i) hr), rfl⟩,
      fun i _ => ⟨T i, ht i, rfl⟩, hf, rfl⟩

/-!
## Serial composition at the exact intermediate radii
-/

section

variable {U : Space Q B A} {V : Space Q C B}
    {P : Space (words S Q) B A} {T : Space (words S Q) C B}

theorem Fit.join (v : Fit c b d V T) (u : Fit c a b U P)
    {M : Act (words S Q) C B} {N : Act (words S Q) B A} (hm : M ∈ T) (hn : N ∈ P) :
    M * N ∈ across c a d u.input v.output (serial V U) := by
  let W := across c a d u.input v.output (serial V U)
  refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (v.inside hm) (u.inside hn)
  · rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
    obtain ⟨m, n, hm', hn', hw⟩ := splice hd hr
    have hc := factor hl he (serial_mem (v.before hg hm') (u.after hh hn'))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (bank D) (bank R), hw]
    simpa only [Matrix.mul_assoc] using hc
  · simp
  · simp
  · intro a d e _ _ _ ha hd
    rw [Matrix.add_mul]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [Matrix.mul_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [Matrix.smul_mul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [Matrix.mul_smul]
    exact W.smul_mem c h

def Fit.compose (v : Fit c b d V T) (u : Fit c a b U P) :
    Fit c a d (serial V U) (serial T P) where
  input := u.input
  output := v.output
  before := right_serial u.before
  after := left_serial v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact v.join u hm hn

end

/-!
## Disjoint unions of live radius maps
-/

section

theorem Input.side {α : A → Bool} {γ : C → Bool}
    {L : A → Mat Q (words S Q)} {T : C → Mat Q (words S Q)}
    (h : Input c a α L) (g : Input c d γ T) :
    Input (A := side A C) c (Sum.elim a d) (Sum.elim α γ) (Sum.elim L T) := by
  rintro (i | j)
  · exact h i
  exact g j

theorem Output.side {β : B → Bool} {δ : F → Bool}
    {L : B → Mat (words S Q) Q} {T : F → Mat (words S Q) Q}
    (h : Output c b β L) (g : Output c f δ T) :
    Output (B := side B F) c (Sum.elim b f) (Sum.elim β δ) (Sum.elim L T) := by
  rintro (i | j)
  · exact h i
  exact g j

variable {U : Space Q B A} {V : Space Q F C}
    {P : Space (words S Q) B A} {T : Space (words S Q) F C}

theorem Fit.tensor_mem (u : Fit c a b U P) (v : Fit c d f V T)
    {M : Act (words S Q) B A} {N : Act (words S Q) F C} (hm : M ∈ P) (hn : N ∈ T) :
    beside M N ∈ across c (Sum.elim a d) (Sum.elim b f)
      (Sum.elim u.input v.input) (Sum.elim u.output v.output)
      (parallel U V) := by
  let W := across c (Sum.elim a d) (Sum.elim b f)
      (Sum.elim u.input v.input) (Sum.elim u.output v.output) (parallel U V)
  refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (u.inside hm) (v.inside hn)
  · rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
    rw [← beside_mul, ← beside_mul, beside_bank, beside_bank]
    exact factor (hd.side hl) (he.side hr) (parallel_mem hg hh)
  · intro x _
    simp [beside]
  · intro x _
    simp [beside]
  · intro a d e _ _ _ ha hd
    rw [beside, Matrix.add_kronecker, Matrix.submatrix_add]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [beside, Matrix.kronecker_add, Matrix.submatrix_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [beside, Matrix.kronecker_smul, Matrix.submatrix_smul]
    exact W.smul_mem c h

def Fit.tensor (u : Fit c a b U P) (v : Fit c d f V T) :
    Fit c (Sum.elim a d) (Sum.elim b f) (parallel U V) (parallel P T) where
  input := Sum.elim u.input v.input
  output := Sum.elim u.output v.output
  before := right_parallel u.before v.before
  after := left_parallel u.after v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact u.tensor_mem v hm hn

end

/-!
## Transporting radius maps along wire equivalences
-/

section

variable {U : Space Q B A} {P : Space (words S Q) B A}

theorem Fit.route_mem (u : Fit c a b U P) (e : F ≃ B) (d : C ≃ A)
    {M : Act (words S Q) B A} (hm : M ∈ P) :
    rename e d M ∈ across c (a ∘ d) (b ∘ e) (u.input ∘ d) (u.output ∘ e) (route e d U) := by
  let W := across c (a ∘ d) (b ∘ e) (u.input ∘ d) (u.output ∘ e) (route e d U)
  refine Submodule.span_induction (p := fun T _ => rename e d T ∈ W) ?_ ?_ ?_ ?_ (u.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    rw [← rename_mul e d d, ← rename_mul e e d, rename_bank, rename_bank]
    exact factor (a := a ∘ d) (b := b ∘ e)
      (fun i => hl (d i)) (fun j => hr (e j)) (LevelReduction.route_mem e d hg)
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro c M _ hm
    exact W.smul_mem c hm

def Fit.reroute (u : Fit c a b U P) (e : F ≃ B) (d : C ≃ A) :
    Fit c (a ∘ d) (b ∘ e) (route e d U) (route e d P) where
  input := u.input ∘ d
  output := u.output ∘ e
  before := right_route e d u.before
  after := left_route e d u.after
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    exact u.route_mem e d hm

end

end

section

variable {W : Target.SetUp Q} {c : Code Q S}

/-!
## A local decision reads finitely many child rows
-/

abbrev Record (J : Type) (m : ℕ) := J × Fin m → Bool

def slot (a : Record J m) (j : J) : Fin m → Bool := a ∘ Prod.mk j

structure Rule (J : Type) (m w : ℕ) where
  run : Record J m → Bool
  rows : Finset J
  bound : rows.card ≤ w
  localizes : ∀ a b, (∀ j ∈ rows, slot a j = slot b j) → run a = run b

def Rule.zero : Rule J m w := ⟨fun _ => false, ∅, by simp, fun _ _ _ => rfl⟩

def Rule.fromSlot (j : J) (p : (Fin m → Bool) → Bool) : Rule J m 1 :=
  ⟨fun a => p (slot a j), {j}, by simp, fun _ _ h => congrArg p (h j (by simp))⟩

def flags (f : J → Rule I m w) (a : Record I m) (j : J) := (f j).run a

def heat (f : A → Rule J m 1) (a : Record J m) := ∑ i, ((f i).run a).toNat

def level (ℓ : ℕ) (f : A → Rule J m 1) (a : Record J m) :=
  fun i => if (f i).run a then ℓ else 1

def paid (z : J → Bool) (s : Finset J) := ∑ j ∈ s, (z j).toNat

def strikes (a : Record J m) (s : Finset J) := ∑ j ∈ s, tally (slot a j)

theorem heat_side (f : A → Rule J m 1) (g : B → Rule J m 1) (a : Record J m) :
    heat (A := side A B) (Sum.elim f g) a = heat f a + heat g a :=
  Fintype.sum_sum_type (fun i : A ⊕ B => ((Sum.elim f g i).run a).toNat)

theorem level_side (f : A → Rule J m 1) (g : B → Rule J m 1) (a : Record J m) :
    level (A := side A B) ℓ (Sum.elim f g) a = Sum.elim (level ℓ f a) (level ℓ g a) := by
  funext i
  cases i <;> rfl

theorem heat_comp (f : A → Rule J m 1) (e : B ≃ A) (a : Record J m) :
    heat (f ∘ e) a = heat f a := e.sum_comp (fun i => ((f i).run a).toNat)

theorem heat_zero (a : Record J m) :
    heat (fun _ : A => Rule.zero) a = 0 := by simp [heat, Rule.zero]

/-!
## The gate spends two faults on a mark or passes one fault along a single wire
-/

def Signal.mark (s : Signal B) (n : ℕ) : Bool :=
  match s with
  | .failed => true
  | .early => decide (0 < n)
  | _ => false

theorem Signal.charge (s : Signal B) (n : ℕ) :
    2 * (s.mark n).toNat + (∑ i, (s.sends i).toNat) ≤ s.cost + n := by
  cases s with
  | early =>
    by_cases hn : 0 < n
    · simp [mark, sends, cost, hn]
      omega
    simp [mark, sends, cost, hn]
  | late i => simp [mark, sends, cost, Bool.toNat, Finset.sum_ite_eq]
  | _ => simp [mark, sends, cost]

theorem Signal.accept {f : A → Rule J m 1} {a : Record J m}
    (hl : 1 < ℓ) {s : Signal B} (h : s.mark (heat f a) = false) :
    s.cost < 2 ∧ ∀ i, level ℓ f a i ≤ s.demand ℓ := by
  have h₀ : ∀ i, ((f i).run a).toNat ≤ heat f a :=
    fun i => single_le_sum (f := fun t => ((f t).run a).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  cases s with
  | failed => cases h
  | early =>
    simp [mark] at h
    refine ⟨by change 1 < 2; decide, fun i => ?_⟩
    have := h₀ i
    cases he : (f i).run a <;> simp [he, level, demand] at *
    omega
  | _ =>
    refine ⟨by simp [cost], fun i => ?_⟩
    simp [level, demand]
    split <;> omega

def decision [DecidableEq J] (j : J) (p : (Fin m → Bool) → Signal B) (f : A → Rule J m 1)
    (hw : Fintype.card A + 1 ≤ w) : Rule J m w where
  run a := (p (slot a j)).mark (heat f a)
  rows := insert j (univ.biUnion fun i => (f i).rows)
  bound := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1 |>.trans hw)
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) (f := fun i => (f i).rows.card) (g := fun _ => 1)
      (fun i _ => (f i).bound)
  localizes a b h := by
    have hf : heat f a = heat f b := by
      refine sum_congr rfl fun i _ => congrArg Bool.toNat ((f i).localizes a b ?_)
      exact fun t ht => h t (mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, ht⟩))
    rw [hf, h j (mem_insert_self _ _)]

/-!
## A cost inequality on all paths with simultaneous operator certificates
-/

section

variable [DecidableEq J]

structure Trace (P : Book G S m) (c : Code Q S) (ℓ w : ℕ) (u : Net G J A B)
    (f : A → Rule J m 1) where
  out : B → Rule J m 1
  marks : J → Rule J m w
  charge : ∀ a,
    2 * paid (flags marks a) u.events.toFinset + heat out a ≤ strikes a u.events.toFinset + heat f a
  fits : ∀ (a : Record J m) (z : J → Bool), (∀ j ∈ u.events, z j = (marks j).run a) →
    {e : Fit c (level ℓ f a) (level ℓ out a) (u.path z) (grouping ((P.grow u).path a)) //
      (∀ j, z j = false) → ∀ i, e.output i = false}

def Bounded (G : Alphabet Q) (w : ℕ) := ∀ g, Fintype.card (G.input g) + 1 ≤ w

theorem finite_width [Finite G.Symbol] : ∃ w, Bounded G w := by
  let _ := Fintype.ofFinite G.Symbol
  let p := fun g => Fintype.card (G.input g) + 1
  exact ⟨univ.sup p, fun g => le_sup (f := p) (mem_univ g)⟩

variable {P : Book G S m}

def atom (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (j : J) (g : G.Symbol) (f : G.input g → Rule J m 1) :
    Trace P c ℓ w (.gate j g) f := by
  let p := fun a => (hp g a).choose
  have he (a) : Legal c ℓ (alphabetSpace G g) (P.recipe g) a (p a) := (hp g a).choose_spec
  let out := fun i => Rule.fromSlot j (fun a => (p a).sends i)
  let d := decision j p f (hw g)
  refine ⟨out, fun _ => d, ?_, ?_⟩
  · intro a
    simp only [Net.events, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, paid,
      strikes, sum_singleton]
    exact ((p (slot a j)).charge (heat f a)).trans
      (Nat.add_le_add_right (he (slot a j)).1 _)
  intro a z hz
  rw [Book.grow, Net.path_index, Net.path, hz j (List.mem_singleton_self _)]
  by_cases h : d.run a = true
  · rw [ite_eq_left h]
    refine ⟨Fit.bad c _ _ x _, fun hc _ => ?_⟩
    have he := (hz j (List.mem_singleton_self j)).trans h
    exact False.elim (Bool.false_ne_true ((hc j).symm.trans he))
  rw [ite_eq_right h]
  obtain ⟨hn, ht⟩ := Signal.accept (s := p (slot a j)) (a := a) (f := f) hl
    (Bool.eq_false_iff.mpr h)
  exact ⟨Fit.good ht ((he _).2 hn), fun _ _ => rfl⟩

end

/-!
## Joining disjoint sets of actual occurrences
-/

section

variable [DecidableEq J] {L M : List J} {p q : J → Rule J m w}

def stitch (L : List J) (p q : J → Rule J m w) (j : J) :=
  if j ∈ L then p j else q j

theorem stitch_left {a : Record J m} {z : J → Bool}
    (h : ∀ j ∈ L ++ M, z j = (stitch L p q j).run a) :
    ∀ j ∈ L, z j = (p j).run a := by
  intro j hj
  simpa only [stitch, ite_eq_left hj] using h j (List.mem_append_left _ hj)

theorem stitch_right {a : Record J m} {z : J → Bool} (hd : (L ++ M).Nodup)
    (h : ∀ j ∈ L ++ M, z j = (stitch L p q j).run a) :
    ∀ j ∈ M, z j = (q j).run a := by
  intro j hj
  have hn : j ∉ L := fun e => (List.nodup_append.mp hd).2.2 _ e _ hj rfl
  simpa only [stitch, ite_eq_right hn] using h j (List.mem_append_right _ hj)

theorem apart_list (hd : (L ++ M).Nodup) : Disjoint L.toFinset M.toFinset := by
  refine disjoint_left.mpr fun j hj hj' => ?_
  exact (List.nodup_append.mp hd).2.2 _ (List.mem_toFinset.mp hj) _
    (List.mem_toFinset.mp hj') rfl

theorem paid_stitch (hd : (L ++ M).Nodup) (a : Record J m) :
    paid (flags (stitch L p q) a) (L ++ M).toFinset =
      paid (flags p a) L.toFinset + paid (flags q a) M.toFinset := by
  have hh (j) (_ : j ∈ L ++ M) : flags (stitch L p q) a j = (stitch L p q j).run a := rfl
  rw [paid, List.toFinset_append, sum_union (apart_list hd)]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ hj => congrArg Bool.toNat (stitch_left hh _ (List.mem_toFinset.mp hj)))
    (sum_congr rfl fun _ hj => congrArg Bool.toNat (stitch_right hd hh _ (List.mem_toFinset.mp hj)))

theorem strikes_append (hd : (L ++ M).Nodup) (a : Record J m) :
    strikes a (L ++ M).toFinset = strikes a L.toFinset + strikes a M.toFinset := by
  rw [strikes, List.toFinset_append, sum_union (apart_list hd)]
  rfl

end

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
