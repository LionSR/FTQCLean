/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Vote

/-!
# Noisy loading and readout on one circuit

Splicing the loader of the repeated inputs to the circuit and its reader, and the comparison with
the logical circuit under local replacements and joint faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## Decoding from a cooled block and one joint terminal fault
-/

section

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

theorem cool_reader {R : Reader (alphabet W).clocked S m} (hq : 2 * ℓ ≤ q)
    (hf : R.body.forget = h.decode) (hv : R.vote = Reader.voteRow S W.blank) :
    Consistent R h.code 1 := by
  let _ := h.universal.alphabet_size
  rintro a ha M hm _ ⟨T, ht, rfl⟩ x i hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at hm
  change (M * T) x ((oneBasis Q).symm i) ≠ 0 at hx
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun N => (N * T) x ((oneBasis Q).symm i)
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, j, rfl⟩, hj⟩ := contributing hm f hx
  have hn := scaled_cost h.positive ((R.shared a).trans ha)
  have hc : (R.body.fired a + 1) * ℓ + (R.damaged a).card ≤ q := by
    rw [Nat.add_mul, one_mul]
    omega
  have hb := R.body.run_branch a d j
  rw [hf] at hb
  have hp := h.readSpread.input h.code.gram h.copies.channel hb
    (le_refl (R.body.fired a + 1)) (by omega) ht
  have he := copy_vote W.blank hp x ((oneBasis Q).symm i) hj y (R.damaged a)
    (fun s hs => hy s (by simpa [Reader.damaged] using hs)) (by have := h.margin; omega)
  rw [hv, he, Equiv.apply_symm_apply]

theorem cool_install (m : ℕ) (hq : 2 * ℓ ≤ q) :
    Consistent (Reader.install h.decode m h.readSpread.choose W.blank) h.code 1 := by
  apply h.cool_reader hq _ rfl
  change ((Script.place h.decode _).index (Reader.bodySlot h.decode m)).forget = _
  rw [Net.forget_index, Script.place_forget]

end Definition20

end

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

/-!
## Separate a damaged input symbol from an internal loader fault
-/

section

open Entrance

variable {L : Reader G S m}

def Careful (L : Reader G S m) (c : Code Q S) :=
  ∀ a, L.body.fired a = 0 → tally a ≤ 1 → ∀ T ∈ L.body.path a,
    ∀ (x : Wire S Q) (b : Q), Off (a ∘ L.last) x (fun _ => b) →
      T * loadWord x ∈ blanks c b 1

open Target

theorem careful_install (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) [Nonempty S] (m : ℕ)
    (hq : 1 ≤ q) (hd : D.Acts h.code W.blank) :
    Careful (Reader.install (h.loader D) m (h.loader_time D) W.blank) h.code := by
  let L := Reader.install (h.loader D) m (h.loader_time D) W.blank
  have he : L.body.forget = h.loader D := by
    change ((Script.place (h.loader D) _).index (Reader.bodySlot (h.loader D) m)).forget = _
    rw [Net.forget_index, Script.place_forget]
  intro a ha hb T ht x b hx
  rw [Net.path_eq_span_histories _ _ L.once] at ht
  let V := blanks h.code b 1
  refine Submodule.span_induction (p := fun M _ => M * loadWord x ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, i, rfl⟩
    have hn := (L.shared a).trans hb
    have ht := L.body.run_branch a d i
    rw [he] at ht
    change L.body.fired a = 0 at ha
    refine h.loader_mixed D hd hq (s := L.damaged a) ?_ ht ?_
    · rw [ha, zero_mul, add_zero]
      omega
    intro j hj
    exact hx j (by simpa [Reader.damaged] using hj)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact V.add_mem hm hn
  · intro z M _ hm
    rw [Matrix.smul_mul]
    exact V.smul_mem z hm

end

/-!
## Counting exposed input sites at the paid boundary
-/

section

variable {L : Reader G S m} {e : A ↪ J}

def source (L : Reader G S m) (j : J) (hw : 1 ≤ w) : Rule J m w where
  run a := decide (0 < L.body.fired (slot a j) ∨ 1 < tally (slot a j))
  rows := {j}
  bound := by simpa using hw
  localizes a b h := by rw [h j (by simp)]

theorem source_allowance (L : Reader G S m) (j : J) (hw : 1 ≤ w) (a : Record J m) :
    2 * ((source L j hw).run a).toNat + (L.damaged (slot a j)).card ≤
      2 * tally (slot a j) := by
  have := L.shared (slot a j)
  by_cases hn : 0 < L.body.fired (slot a j) ∨ 1 < tally (slot a j)
  · simp only [source, decide_eq_true hn, Bool.toNat_true]
    omega
  simp only [source, decide_eq_false hn, Bool.toNat_false]
  omega

variable [DecidableEq J] {p : J → Bool} {u : Net G J A B}

def frontRules (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (L : Reader G S m) (e : A ↪ J) (hw : 1 ≤ w) :=
  cover e (u.events.filter p).toFinset t.marks (fun i => source L (e i) hw)

theorem Careful.fit (hc : Careful L c) (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (hw : 1 ≤ w) (ha : ∀ i, p (e i)) (a : Record J m) :
    SourceFit L c 1 e (retain (child p) a) (flags (frontRules t L e hw) a ∘ e) := by
  intro i hi
  simp only [Function.comp_apply, flags, frontRules, cover_at, source,
    decide_eq_false_iff_not, not_or, not_lt] at hi
  rw [retain_on (ha i)]
  exact hc _ (Nat.eq_zero_of_le_zero hi.1) hi.2

theorem front_gain [Fintype J] (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (L : Reader G S m) (hw : 1 ≤ w) (he : ∀ i, e i ∉ u.events.filter p) :
    Gain (frontRules t L e hw) (gates e) (gates (L.below e)) := by
  refine gain_cover (f := fun _ => Rule.zero) (to_fresh he) ?_ ?_
  · intro a
    rw [heat_zero, add_zero]
    exact (Nat.le_add_right _ _).trans ((t.charge a).trans_eq (by rw [heat_zero, add_zero]))
  intro i a
  exact (source_allowance L (e i) hw a).trans (Nat.le_add_left _ _)

end

section

open Entrance

/-!
## Reducing a physical loader together with the following circuit
-/

section

variable [DecidableEq J] {p : J → Bool} {L : Reader G S m} {e : A ↪ J} {x : Wire A Q}
    {u : Net G J A B}

def sourceFit (c : Code Q S) (x : Wire A Q) (β : A → Bool) :
    Fit c (fun _ => 1) (fun _ => 1) (basis x β) (accepted c 1 x β) where
  input := Clean start
  output := β
  before := right_clean _
  after := basis_left _ _
  inside := le_rfl

theorem Watch.loaded [Nonempty Q] [Nonempty A] (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (hc : Corrects c q v) (hl : 1 ≤ ℓ) (hk : ℓ ≤ q) (hL : Careful L c)
    (hw : 1 ≤ w) (ha : ∀ i, p (e i)) (he : ∀ i, e i ∉ u.events.filter p)
    (a : Record J m) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path (retain (child p) a))
      (basis (duplicate x) (a ∘ L.below e)))
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M ∈
      serial (u.path (retain p (flags (frontRules t L e hw) a)))
        (basis x (flags (frontRules t L e hw) a ∘ e)) := by
  let z := flags (frontRules t L e hw) a
  have hz : ∀ j ∈ u.events.filter p, z j = (t.marks j).run a := by
    intro j hj
    unfold z
    rw [flags, frontRules, cover_on (to_fresh he) (List.mem_toFinset.mpr hj)]
  have hr : retain (child p) a ∘ L.below e = a ∘ L.below e := by
    funext i
    exact congrFun (retain_on (ha i.1) a) (L.last i.2)
  rw [← hr] at hm
  let f := (t.fits a z hz).val.compose (sourceFit c x (z ∘ e))
  rw [compare_bundle]
  exact f.remove (fun j => hc.use_reads ((upper hl _ _ _).trans hk) (i j))
    (fun _ => code_writes _ _) (source_step (hL.fit t hw ha a) u hm)

end

/-!
## The reserved input symbols remain physical and separate at every level
-/

section

variable {p : J → Bool} {e : A ↪ J} {u : Net G J A B}

structure Present (u : Net G J A B) (e : A ↪ J) (p : J → Bool) : Prop where
  active : ∀ i, p (e i)
  once : (u.events.filter p).Nodup
  fresh : ∀ i, e i ∉ u.events.filter p

theorem Present.next [Nonempty A] (h : Present u e p) (L : Reader G S m)
    (hs : P.Schedule d b) : Present (step P L e u) (L.below e) (child p) := by
  refine ⟨fun i => h.active i.1, ?_, ?_⟩
  · rw [step, Net.events, List.filter_append, List.nodup_append]
    refine ⟨(L.panel_once _).filter _, grow_active hs _ h.once, ?_⟩
    intro x hx y hy he
    obtain ⟨i, j, _, rfl⟩ := (L.panel _).loc _ (List.mem_filter.mp hx).1
    exact h.fresh i (parent_active P _ _ (he.symm ▸ hy))
  intro i hi
  rw [step, Net.events, List.filter_append, List.mem_append] at hi
  rcases hi with h₁ | h₂
  · exact L.panel_fresh _ i (List.mem_filter.mp h₁).1
  exact h.fresh i.1 (parent_active P _ _ h₂)

theorem retain_basis (h : Present u e p) (z : J → Bool) :
    retain p z ∘ e = z ∘ e := by
  funext i
  simp [retain, h.active]

theorem scope_step [Nonempty A] (L : Reader G S m) (P : Book G S m)
    (hu : ∀ i ∈ u.events, p i) (he : ∀ i, p (e i)) :
    ∀ j ∈ (step P L e u).events, child p j := by
  intro j hj
  rw [step, Net.events, List.mem_append] at hj
  rcases hj with hh | hh
  · obtain ⟨i, t, _, rfl⟩ := (L.panel _).loc _ hh
    exact he i
  exact hu _ (P.parent_mem u j hh)

end

/-!
## Every depth for repeated inputs including faults on the loading controls
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] {L : Reader G S m}

def Loaded (c : Code Q S) (v : Script H S S) (P : Book G S m) (L : Reader G S m)
    (u : Net G J A B) (e : A ↪ J) (p : J → Bool) (t : Chain m w r (gates e)) :=
  ∀ F, ∀ (x : Wire A Q), ∀ M ∈ (Entrance.compile P L r e u).path
    (retain (scope m r p) (flatten m r (marks F))),
    ∀ i, (repeatedRead c v r B).op i * M * loadWord (repetition S r x) ∈
      serial (u.path (retain p (bits (t.project F))))
        (basis x (retain p (bits (t.project F)) ∘ e))

theorem input_recursion [Nonempty Q] (hc : Corrects c q v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hd : Careful L c)
    (hw : Bounded G w) (h₁ : 1 ≤ w) (hs : P.Schedule d b)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) {p : J → Bool} (hu : Present u e p) :
    ∃ t : Chain m w r (gates e), Loaded c v P L u e p t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F x M hm i
    rw [leaf_flags]
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * loadWord x ∈ _
    rw [Matrix.one_mul]
    exact serial_mem hm (own _ _)
  | succ r ih =>
    let t := watch (Classical.arbitrary Q) hl hp hw u p hu.once (fun _ => Rule.zero)
    obtain ⟨s, hh⟩ := ih (step P L e u) (L.below e) (hu.next L hs)
    refine ⟨join (front_gain t L h₁ hu.fresh) s, ?_⟩
    intro F x M hm i
    rw [join_flags, retain_basis hu]
    have hi := hh (pull (SignedClock.regroup J m r) F) (duplicate x)
    rw [regroup_marks, retain_basis (hu.next L hs)] at hi
    have hu := t.loaded hc hl.le hk hd h₁ hu.active hu.fresh _ (x := x)
      (hi M hm i.2) i.1
    exact column_assoc ((compareBlocks c v B).op i.1) ((repeatedRead c v r (grid B S)).op i.2)
      M (loadWord (repetition S r (duplicate x))) hu

end

end

/-!
## Assigning all ideal attachments one unused root address
-/

section

variable {D : Companion G} {p : J → Bool}

theorem simple_rename (u : Net G J A B) (h : u.Simple) (f : J → I) : (u.index f).Simple := by
  induction u with
  | gate => exact h
  | thenDo _ _ hu hv | both _ _ hu hv => exact ⟨hu h.1, hv h.2⟩
  | wires _ _ _ hu => exact hu h

theorem auxiliary (u : Net G J A B) {j : J} (hj : p j = false) :
    ((u.index (fun _ => j)).events.filter p) = [] := by
  simp [Net.events_index, hj]

theorem hide_spares {u : Net G J A B} {y : Net G J C F} {i : A → C} {o : B → F}
    (h : Shadow D i o u y) (hy : y.Simple) (j : J) (hj : p j = false) :
    ∃ z, Shadow D i o u z ∧ z.Simple ∧ z.events.filter p = u.events.filter p := by
  induction h with
  | same a => exact ⟨a, Shadow.same a, hy, rfl⟩
  | sink t ht => exact ⟨_, Shadow.sink t ht, hy, rfl⟩
  | thenDo _ _ hu hv =>
    obtain ⟨a, ha, sa, ea⟩ := hu hy.1
    obtain ⟨b, hb, sb, eb⟩ := hv hy.2
    exact ⟨_, ha.thenDo hb, ⟨sa, sb⟩, by
      rw [Net.events, Net.events, List.filter_append, List.filter_append, ea, eb]⟩
  | both _ _ hu hv =>
    obtain ⟨a, ha, sa, ea⟩ := hu hy.1
    obtain ⟨b, hb, sb, eb⟩ := hv hy.2
    exact ⟨_, ha.both hb, ⟨sa, sb⟩, by
      rw [Net.events, Net.events, List.filter_append, List.filter_append, ea, eb]⟩
  | attach _ b hu =>
    obtain ⟨a, ha, sa, ea⟩ := hu hy.1
    refine ⟨_, ha.attach (b.index (fun _ => j)), ⟨sa, simple_rename _ hy.2 _⟩, ?_⟩
    rw [Net.events, List.filter_append, ea, auxiliary b hj, List.append_nil]
  | wires _ a b l n x y hu =>
    obtain ⟨_, h, hs, he⟩ := hu hy
    exact ⟨_, h.wires a b l n x y, hs, he⟩
  | reroute _ a b x y hu =>
    obtain ⟨_, h, hs, he⟩ := hu hy
    exact ⟨_, h.reroute a b x y, hs, he⟩

end

section

open Entrance

/-!
## The restriction to physical labels leaves both hardware models unchanged
-/

section

variable [Nonempty S] [Nonempty A] {u : Net G J A B} {e : A ↪ J} {p : J → Bool}

theorem paid_scope (P : Book G S m) (L : Reader G S m)
    (hu : ∀ i ∈ u.events, p i) (he : ∀ i, p (e i)) (r : ℕ) :
    ∀ j ∈ (Entrance.compile P L r e u).events, scope m r p j := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih =>
    exact ih (e := L.below e) (scope_step L P hu he) (fun i => he i.1)

def Admitted (u : Net G J A B) (a : J → Bool) (K : Device Q A B) :=
  K.adjoint.map ∈ u.response a ∨ ∃ d : Hardware G J, K = u.run a d

omit [Nonempty S] [Nonempty A] in
theorem Admitted.restrict {a : J → Bool} {K : Device Q A B}
    (h : Admitted u a K) (hp : ∀ i ∈ u.events, p i) :
    Admitted u (retain p a) K := by
  have he : ∀ j ∈ u.events, retain p a (id j) = a j := by
    intro j hj
    simp [retain, hp j hj]
  have hi : u.index id = u := by
    clear h hp he K
    induction u <;> simp_all only [Net.index, id_eq]
  rcases h with h | ⟨d, rfl⟩
  · have hh := u.response_index id _ a he
    rw [hi] at hh
    exact .inl (hh.symm ▸ h)
  have hh := u.run_index id _ a d he
  rw [hi] at hh
  exact .inr ⟨d, hh.symm⟩

omit [Nonempty S] [Nonempty A] in
theorem full_restrict (b : Net G J A B) {p : J → Bool}
    (hp : ∀ i ∈ b.events, p i) (f : J → Bool) :
    b.full (G.intact _) (retain p f) = b.full (G.intact _) f := by
  have h := b.full_index id (retain p f) f
    (fun j hj => by simp [retain, hp j hj])
  have hi : b.index id = b := by
    clear h hp
    induction b <;> simp_all only [Net.index, id_eq]
  rwa [hi] at h

omit [Nonempty S] [Nonempty A] in
/-- Every admitted channel lies in the full space of marked replacements. -/
theorem Admitted.full {a : J → Bool} {K : Device Q A B} (h : Admitted u a K) :
    K.adjoint.map ∈ u.full (G.intact _) a := by
  rcases h with h | ⟨d, rfl⟩
  · refine (?_ : u.response a ≤ u.full (G.intact _) a) h
    clear h K
    induction u with
    | gate j g =>
      rw [Net.response, Net.full]
      split
      · exact le_top
      exact le_rfl
    | thenDo u v hu hv => exact paired_le fun _ hl _ hr => Net.full_seq (hu hl) (hv hr)
    | both u v hu hv => exact paired_le fun _ hl _ hr => Net.full_both (hu hl) (hv hr)
    | wires u i o hu => exact Submodule.map_mono hu
  induction u with
  | gate j g =>
    rw [Net.run, Net.full]
    split
    · exact Submodule.mem_top
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : ((v.run a d).comp (u.run a d)).adjoint.map =
        (u.run a d).adjoint.map.comp (v.run a d).adjoint.map := LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ Net.full_seq hu hv
  | both u v hu hv =>
    rw [Net.run, ← pullPair_pull]
    exact Net.full_both hu hv
  | wires u i o hu =>
    rw [Net.run, ← realign_pull]
    exact Net.full_wires i o hu

omit [Nonempty S] [Nonempty A] in
theorem Admitted.extend {a : J → Bool} {K : Device Q A B}
    {D : Companion G} {y : Net G J A C} {o : B → C}
    (h : Admitted u a K) (hs : Shadow D id o u y) :
    ∃ N ∈ Network.cross (y.path a), ∀ M, N (expose o M) = K.adjoint.map M := by
  rcases h with h | ⟨d, rfl⟩
  · obtain ⟨N, hn, he⟩ := hs.response _ h
    exact ⟨N, y.response_le _ hn, fun M => (he M).trans (expose_id _)⟩
  have hm := hs.extension.run a d
  exact ⟨_, cross_pull (y.run a d) (y.run_mem a d), fun M => (hm M).trans (expose_id _)⟩

end

/-!
## Projecting a clean retained circuit to the selected logical input
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {L : Reader G S m} {p : J → Bool} {e : A ↪ J} {y : Net G J A C}
    {t : Chain m w r (gates e)} {F : Finset (J × Address m r)}

theorem Loaded.thin (h : Loaded c v P L y e p t) (hy : y.Simple) (hF : t.project F = ∅)
    {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ Network.cross ((Entrance.compile P L r e y).path
      (retain (scope m r p) (flatten m r (marks F))))) (x : Wire A Q) :
    ∃ z : ℂ, (prepare (repetition S r x)).adjoint.map.comp
      (N.comp (repeatedRead c v r C).adjoint.map) =
        z • (y.ideal.comp (prepare x)).adjoint.map := by
  refine cross_pure _ (y.ideal_tp.comp (prepare_tp _)) (Classical.arbitrary Q) ?_
    (source_thin y hy x) (cross_enclose _ _ ?_ hn)
  · intro i
    exact serial_mem (y.ideal_mem i.1) (own x _)
  intro M hm i _
  have hh := h F x M hm i
  have he : retain p (bits (t.project F)) = fun _ => false := by
    funext j
    simp [retain, hF, bits]
  rw [he] at hh
  exact hh

end

/-!
## A single comparison for both local replacements and joint fault records
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {L : Reader G S m} {p : J → Bool} {e : A ↪ J} {y : Net G J A C} {o : B → C}
    {t : Chain m w r (gates e)} {u : Net G J A B} {D : Companion G}

def Compares (c : Code Q S) (v : Script H S S) (P : Book G S m) (L : Reader G S m)
    (u : Net G J A B) (e : A ↪ J) (t : Chain m w r (gates e)) :=
  ∀ F, t.project F = ∅ →
    ∀ K : Device Q (region S r A) (region S r B), K.IsTP →
      Admitted (Entrance.compile P L r e u) (flatten m r (marks F)) K →
        ∀ (x : Wire A Q) (M : Act Q B B), (prepare (repetition S r x)).adjoint.map
          (K.adjoint.map ((repeatedRead c v r B).adjoint.map M)) =
          (prepare x).adjoint.map (u.ideal.adjoint.map M)

theorem Loaded.compare (h : Loaded c v P L y e p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow D id o u y) (ha : P.Aligned D)
    (hu : ∀ i ∈ u.events, p i) (he : ∀ i, p (e i)) :
    Compares c v P L u e t := by
  intro F hF K ht hk x M
  obtain ⟨N, hn, hh⟩ := (hk.restrict (paid_scope P L hu he r)).extend
    (compile_shadow hs ha e L r)
  obtain ⟨z, hz⟩ := h.thin hy hF hn x
  ext i j
  rw [Point.prepared, Point.prepared]
  exact hr.normalize_shadow hs hh x (by rw [pull_one _ ht, Matrix.one_apply_eq]) hz M

omit [Nonempty Q] in
theorem Compares.born [DecidableEq O] (h : Compares c v P L u e t)
    {F : Finset (J × Address m r)} (hF : t.project F = ∅)
    {K : Device Q (region S r A) (region S r B)} (ht : K.IsTP)
    (hk : Admitted (Entrance.compile P L r e u) (flatten m r (marks F)) K)
    (x : Wire A Q) (f : Wire B Q → O) :
    SupportedChannel.born f ((repeatedRead c v r B).map
      (K.map (density (repetition S r x)))) = expected u x f := by
  rw [expected, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp,
    ← KrausFamily.map_comp]
  funext z
  rw [SupportedChannel.born, SupportedChannel.born, trace_dual, trace_dual, pull_comp,
    pull_comp, pull_comp, h F hF K ht hk x]

end

/-!
## Hiding the spare circuit while retaining the actual discard addresses
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    {L : Reader G S m} {e : A ↪ J} {o : B ↪ J} {u : Net G J A B} {D : Companion G}

def Retains (c : Code Q S) (v : Script H S S) (P : Book G S m) (L : Reader G S m)
    (u : Net G J A B) (e : A ↪ J) (t : Chain m w r (gates e)) :=
  ∃ (D : Companion G) (C : Ports) (o : B → C) (y : Net G J A C) (p : J → Bool),
    P.Aligned D ∧ y.Simple ∧ Shadow D id o u y ∧
    (∀ i ∈ u.events, p i) ∧ (∀ i, p (e i)) ∧ Loaded c v P L y e p t

omit [Nonempty B] in
theorem Retains.compares {t : Chain m w r (gates e)}
    (h : Retains c v P L u e t) (hr : RecoveryRange c v) :
    Compares c v P L u e t := by
  obtain ⟨_, _, _, _, _, ha, hy, hx, hu, he, h⟩ := h
  exact h.compare hr hy hx ha hu he

theorem retention_recursion (hc : Corrects c q v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hd : Careful L c)
    (hw : Bounded G w) (h₁ : 1 ≤ w) (hs : P.Schedule d b) (ha : P.Aligned D)
    (r : ℕ) (hu : Completed D u) (hn : Paid e (Terminal.root G o) u) :
    ∃ t : Chain m w r (gates e), Retains c v P L u e t := by
  let i := Classical.arbitrary B
  let p := fun j => decide (j ≠ o i)
  have he (a) : p (e a) := decide_eq_true (show e a ≠ o i from hn.sep a i)
  have hc' (j) (hj : j ∈ u.events) : p j := by
    change decide (j ≠ o i) = true
    refine decide_eq_true (fun hj' => ?_)
    exact hn.right.fresh i (hj' ▸ hj)
  obtain ⟨C, f, y, hy, hx⟩ := hu
  obtain ⟨z, hz, hz', hm⟩ := hide_spares hx hy (o i) (by simp [p] : p (o i) = false)
  rw [List.filter_eq_self.mpr hc'] at hm
  have hh : Present z e p := ⟨he, by rw [hm]; exact hn.right.once, fun a => by
    rw [hm]
    exact hn.fresh a⟩
  obtain ⟨t, ht⟩ := input_recursion hc hl hk hp hd hw h₁ hs r z e hh
  exact ⟨t, D, C, f, z, p, ha, hz', hz, hc', he, ht⟩

end

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    {L : Reader G S m} {e : A ↪ J} {o : B ↪ J} {u : Net G J A B}
    {t : Chain m w r (gates e)} {s : Chain m w r (gates o)}
    {F : Finset (J × Address m r)}

variable [Finite O] [DecidableEq O]

/-!
## The observed distribution with real source and readout faults
-/

omit [Nonempty A] [Finite O] in
theorem Observed.report (h : Observed c v P R u (Terminal.root G o) s)
    (hs : s.project F = ∅) (f : Wire B Q → O) :
    Observes ((Terminal.root G o).compile P R r) (P.compile r u)
      (flatten m r (marks F))
      (fun z => (repeatedRead c v r B).adjoint.map (Matrix.fiberProj f z))
      (f ∘ R.ballot r B) := by
  apply h
  exact initial_test u o f fun j => by simp [bits, hs]

theorem joint_exact (h : Compares c v P L u e t)
    (g : Observed c v P R u (Terminal.root G o) s)
    (ht : t.project F = ∅) (hs : s.project F = ∅)
    (x : Wire A Q) (f : Wire B Q → O) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := Entrance.compile P L r e u
    ∀ (hn : (T.finish b).Timed) (d : (T.timeline b hn).Adversary a),
      born (f ∘ R.ballot r B) (d.channel.map (density (repetition S r x))) = expected u x f := by
  intro a T b hn d
  obtain ⟨K, hK, hK', hm⟩ := T.factor b hn a d
  have hv := g.report hs f
  have hb := compile_prefixed P L r e u a
  rw [expected, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  have hp := cut_value hm fun _ hl _ hr h₁ => hv.before_loader hr h₁ hb (b.response_le _ hl) z
  rw [born, born, trace_dual, trace_dual, pull_comp, pull_comp, hp,
    h F ht K hK (.inl hK') x]

/-!
## An ideal comparison measurement between the actual and logical results
-/

theorem local_read (g : Observed c v P R u (Terminal.root G o) s)
    (hs : s.project F = ∅) (L : Reader G S m) (e : A ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) (d : Hardware G (sites m r J)) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := Entrance.compile P L r e u
    born (f ∘ R.ballot r B) (((T.finish b).run a d).map
      (density (repetition S r x))) =
      born f ((repeatedRead c v r B).map
        ((b.run a d).map (density (repetition S r x)))) := by
  intro a T b
  have hh := (g.report hs f).prior (compile_prefixed P L r e u a) d
  rw [density, ← KrausFamily.map_comp, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  rw [born, born, trace_dual, trace_dual, pull_comp, pull_comp, pull_comp, hh z]

omit [Nonempty B] [Finite O] in
theorem local_compare (h : Compares c v P L u e t)
    (ht : t.project F = ∅) (x : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (sites m r J)) :
    let a := flatten m r (marks F)
    let b := Entrance.compile P L r e u
    born f ((repeatedRead c v r B).map
      ((b.run a d).map (density (repetition S r x)))) = expected u x f := by
  intro a b
  exact h.born ht (b.run_tp a d) (.inr ⟨d, rfl⟩) x f

end

end

/-!
## Installing the charged book and both noisy panels on one physical clock
-/

section

open Target

theorem Careful.widen {L : Reader G S m} (h : Careful L c)
    (i : Fin m ↪ Fin n) : Careful (L.widen i) c := by
  intro a ha hb
  have he : L.body.fired (a ∘ i) = 0 := by
    change (L.body.index i).fired a = 0 at ha
    rw [Net.fired, Net.events_index, List.filter_map, List.length_map] at ha
    exact ha
  rw [Reader.widen, Net.path_index]
  exact h _ he ((tally_index i a).trans hb)

structure Valid (Y : InputCompiler W S 1) (h : Definition20 (alphabet W) W S q ℓ)
    (w : ℕ) : Prop where
  bound : Bounded (alphabet W).clocked w
  large : 2 ≤ w
  gates : Holds Y.book h.code ℓ
  input : Careful Y.loader h.code
  output : Consistent Y.reader h.code 1
  align : Y.book.Aligned (counterpart W)

variable (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

def library : InputCompiler W S 1 := by
  let _ := h.sites
  let L := prepared h hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨⟨m, L.time, L.width, L.matched hm, Reader.install h.decode b h.readSpread.choose W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩,
    (Reader.install (h.loader D) L.count (h.loader_time D) W.blank).widen (widen hb)⟩

theorem library_valid (hd : D.Acts h.code W.blank) :
    ∃ w, Valid (library h D hf hl hq) h w := by
  let _ := h.sites
  let _ := Target.finite_symbol hf
  let L := prepared h hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  exact ⟨max w 2, fun g => (hw g).trans (le_max_left _ _), le_max_right _ _,
    prepared_holds h hl hq hf hm, (careful_install h D L.count (by omega) hd).widen (widen hb),
    h.cool_install b hq, L.aligned hm⟩

end

/-!
## Both projections are fixed before the input, noise, and observed function
-/

section

open Target Entrance

variable {h : Definition20 (alphabet W) W S q ℓ} {Y : InputCompiler W S 1}
    [Fintype J] [DecidableEq J] [Nonempty A] [Nonempty B] [Nonempty S]

theorem Valid.retained (hv : Valid Y h w) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (u : Net (alphabet W).clocked J A B) (hn : u.Numbered) (ht : u.Timed) (r : ℕ) :
    ∃ (t : Chain Y.slots w r (Seam.gates (initial J A B)))
      (s : Chain Y.slots w r (Seam.gates (final J A B))),
      Retains h.code h.recovery Y.book Y.loader (front u) (initial J A B) t ∧
      Observed h.code h.recovery Y.book Y.reader (front u)
        (Terminal.root _ (final J A B)) s := by
  let _ := h.universal.alphabet_size
  have hp := Entrance.paid u hn.once ht
  obtain ⟨t, ht⟩ := retention_recursion h.corrects hl (by omega)
    hv.gates hv.input hv.bound (by have := hv.large; omega) Y.schedule hv.align
    r (source_completed _) hp
  obtain ⟨s, hs⟩ := read_recursion h.corrects h.range hl (by omega)
    hv.gates hv.output hv.bound hv.large Y.schedule r hp.right
  exact ⟨t, s, ht, hs⟩

theorem Valid.pair (hv : Valid Y h w) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (u : Net (alphabet W).clocked J A B) (hn : u.Numbered) (ht : u.Timed) (r : ℕ) :
    ∃ (t : Chain Y.slots w r (Seam.gates (initial J A B)))
      (s : Chain Y.slots w r (Seam.gates (final J A B))),
      Compares h.code h.recovery Y.book Y.loader (front u) (initial J A B) t ∧
      Observed h.code h.recovery Y.book Y.reader (front u)
        (Terminal.root _ (final J A B)) s := by
  let _ := h.universal.alphabet_size
  obtain ⟨t, s, h₁, h₂⟩ := hv.retained hl hq u hn ht r
  exact ⟨t, s, h₁.compares h.range, h₂⟩

end

end Seam

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
