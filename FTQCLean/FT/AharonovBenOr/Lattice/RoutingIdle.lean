/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Layout.Sites
import FTQCLean.FT.AharonovBenOr.Lattice.RoutingSeat

/-!
# Idle wires, junk and circuits

Idle wires can be regrouped, renamed and seated in a larger register, and junk is forgotten. A
fault on an idle wire is absorbed by a circuit that uses this wire, because every wire of a
circuit enters a gate, and a struck gate may do anything to its wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S U V X Y Z : Ports} {G : Alphabet Q}

namespace Behaviour

/-! ## Idle wires -/

section

theorem scalar_one : Scalar (1 : Mat Q Q) := ⟨1, (one_smul _ _).symm⟩

theorem idle_mem {k : ℕ} (T : Finset A) {N : A → Mat Q Q} (ht : T.card ≤ k)
    (hn : ∀ a ∉ T, Scalar (N a)) : bank N ∈ (idle Q A).space k :=
  Submodule.subset_span ⟨T, N, ht, hn, rfl⟩

theorem one_mem_idle (k : ℕ) : (1 : Act Q A A) ∈ (idle Q A).space k := by
  rw [← bank_one]
  exact idle_mem ∅ (Nat.zero_le _) fun _ _ => scalar_one

theorem idle_zero {M : Act Q A A} (hm : M ∈ (idle Q A).space 0) : ∃ c : ℂ, M = c • 1 := by
  refine Submodule.mem_span_singleton.mp (Submodule.span_le.mpr ?_ hm) |>.imp fun s h => h.symm
  rintro _ ⟨T, N, ht, hn, rfl⟩
  obtain ⟨c, hc⟩ := scalar_bank (L := N) fun a _ => hn a (by
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp ht)]
    exact Finset.notMem_empty a)
  rw [hc]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem idle_top {k : ℕ} (h : Fintype.card A ≤ k) : (idle Q A).space k = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← hurt_top (Q := Q) (δ := fun _ : A => true) fun _ => rfl]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨N, _, rfl⟩
  exact idle_mem univ h fun a ha => (ha (mem_univ a)).elim

theorem beside_one : beside (1 : Act Q A A) (1 : Act Q B B) = 1 := by
  rw [beside, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem rename_one (i : C ≃ A) : rename i i (1 : Act Q A A) = 1 :=
  Matrix.submatrix_one_equiv _

theorem pullPair_id : pullPair (LinearMap.id : Pull Q A A) (LinearMap.id : Pull Q B B) =
    LinearMap.id :=
  pull_ext fun M N => by rw [pullPair_apply]; rfl

theorem idle_par : (idle Q A).par (idle Q B) ≤ idle Q (side A B) := by
  refine ⟨fun k => par_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine beside_spans ?_ hl hn
    rintro _ ⟨T, N, ht, hn, rfl⟩ _ ⟨T', N', ht', hn', rfl⟩
    rw [beside_bank]
    refine idle_mem (A := side A B) (T.disjSum T')
      ((Finset.card_disjSum _ _).trans_le ((Nat.add_le_add ht ht').trans hk)) ?_
    rintro (a | b) h
    · exact hn a fun ha => h (Finset.inl_mem_disjSum.mpr ha)
    exact hn' b fun hb => h (Finset.inr_mem_disjSum.mpr hb)
  rintro _ ⟨_, _, rfl, rfl, rfl⟩
  exact pullPair_id

theorem par_idle : idle Q (side A B) ≤ (idle Q A).par (idle Q B) := by
  refine ⟨fun k => Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨T, N, ht, hn, rfl⟩
    rw [bank_side]
    let T' : Finset (A ⊕ B) := T
    refine par_mem (a := T'.toLeft.card) (b := T'.toRight.card)
      ((Finset.card_toLeft_add_card_toRight (u := T')).trans_le ht)
      (idle_mem T'.toLeft le_rfl fun a ha => hn (.inl a) fun h => ha ?_)
      (idle_mem T'.toRight le_rfl fun b hb => hn (.inr b) fun h => hb ?_)
    · exact Finset.mem_toLeft.mpr h
    exact Finset.mem_toRight.mpr h
  rintro _ rfl
  exact ⟨_, _, rfl, rfl, pullPair_id.symm⟩

theorem idle_seq : (idle Q A).seq (idle Q A) ≤ idle Q A := by
  refine ⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine mul_spans ?_ hn hl
    rintro _ ⟨T, N, ht, hn, rfl⟩ _ ⟨T', N', ht', hn', rfl⟩
    rw [bank_mul]
    refine idle_mem (T ∪ T') ((Finset.card_union_le _ _).trans (by omega)) fun a ha => ?_
    obtain ⟨c, hc⟩ := hn a fun h => ha (Finset.mem_union_left _ h)
    obtain ⟨d, hd⟩ := hn' a fun h => ha (Finset.mem_union_right _ h)
    exact ⟨c * d, by rw [hc, hd, Matrix.smul_mul, Matrix.one_mul, smul_smul]⟩
  rintro _ ⟨_, _, rfl, rfl, rfl⟩
  rfl

theorem idle_wires (i : C ≃ A) : (idle Q A).wires i i ≤ idle Q C := by
  refine ⟨fun k => (Submodule.map_span_le _ _ _).mpr ?_, ?_⟩
  · rintro _ ⟨T, N, ht, hn, rfl⟩
    change rename i i (bank N) ∈ _
    rw [rename_bank]
    refine idle_mem (T.map i.symm.toEmbedding) ((Finset.card_map _).trans_le ht) fun c hc =>
      hn _ fun h => hc (Finset.mem_map.mpr ⟨_, h, i.symm_apply_apply c⟩)
  rintro _ ⟨_, rfl, rfl⟩
  exact LinearMap.ext fun M => move_back i M

theorem wires_idle (i : C ≃ A) : idle Q C ≤ (idle Q A).wires i i := by
  refine ⟨fun k => Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨T, N, ht, hn, rfl⟩
    rw [reverse_bank i N]
    refine route_mem i i (idle_mem (T.map i.toEmbedding) ((Finset.card_map _).trans_le ht)
      fun a ha => hn _ fun h => ha (Finset.mem_map.mpr ⟨_, h, i.apply_symm_apply a⟩))
  rintro _ rfl
  exact ⟨_, rfl, LinearMap.ext fun M => (move_back i M).symm⟩

/-- Idle wires of a register are idle on every set of seats. -/
theorem idle_seat {f : S → V} (hf : f.Injective) : idle Q V ≤ (idle Q S).seat f f := by
  classical
  refine ⟨fun k => Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨T, N, ht, hn, rfl⟩
    refine mem_seat.mpr fun t s => ?_
    have he : slice f f t s (bank N) =
        (∏ v ∈ (univ.map ⟨f, hf⟩)ᶜ, N v (s v) (t v)) • bank fun a => N (f a) := by
      ext y x
      rw [slice_apply, bank, Matrix.piKronecker_apply, Matrix.smul_apply, bank,
          Matrix.piKronecker_apply,
        ← Finset.prod_mul_prod_compl (univ.map ⟨f, hf⟩), Finset.prod_map, mul_comm, smul_eq_mul]
      refine congrArg₂ _ (Finset.prod_congr rfl fun v hv => ?_)
        (Finset.prod_congr rfl fun a _ => ?_)
      · have h : ¬∃ a, f a = v := fun ⟨a, ha⟩ =>
          Finset.mem_compl.mp hv (Finset.mem_map.mpr ⟨a, mem_univ _, ha⟩)
        rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      exact congrArg₂ _ (hf.extend_apply _ _ a) (hf.extend_apply _ _ a)
    rw [he]
    refine Submodule.smul_mem _ _ (idle_mem (T.preimage f hf.injOn) ?_ fun a ha =>
      hn _ fun h => ha (Finset.mem_preimage.mpr h))
    refine le_trans ?_ ht
    exact Finset.card_le_card_of_injOn f (fun a ha => Finset.mem_preimage.mp ha) hf.injOn
  rintro _ rfl
  exact ⟨_, rfl, fun _ => rfl⟩

theorem reseat {k : S → Z} {f : Z → V} {g : Z → U} (hk : k.Injective) (hf : f.Injective)
    (hg : g.Injective) : (idle Q Z).seat f g ≤ (idle Q S).seat (f ∘ k) (g ∘ k) :=
  (seat_mono (idle_seat hk) f g).trans (seat_seat hk hk hf hg)

end

/-! ## Junk -/

section

variable {P : Behaviour Q A B}

theorem any_par : (any Q A B).par (any Q C D) ≤ any Q (side A C) (side B D) := by
  refine ⟨fun _ => le_top, ?_⟩
  rintro _ ⟨K, N, hk, hn, rfl⟩
  change pullPair K N 1 = 1
  rw [← beside_one, pullPair_apply, hk, hn, beside_one]

theorem any_wires (i : C ≃ A) (o : D ≃ B) : (any Q A B).wires i o ≤ any Q C D := by
  refine ⟨fun _ => le_top, ?_⟩
  rintro _ ⟨K, hk, rfl⟩
  change realign i o K 1 = 1
  rw [← rename_one o, realign_eq, hk, rename_one]

theorem idle_any : idle Q A ≤ any Q A A := by
  refine ⟨fun _ => le_top, ?_⟩
  rintro _ rfl
  rfl

/-- Wires on which anything may happen are not seated. -/
theorem forget_junk : P.par (any Q X Y) ≤ P.seat (onLeft X id) (onLeft Y id) := by
  have h {A X : Ports} (x : Wire A Q) (t : Wire (side A X) Q) :
      Function.extend (onLeft X (id : A → A)) x t = (split A X Q).symm (x, (split A X Q t).2) := by
    have hi : (onLeft X (id : A → A)).Injective := Sum.inl_injective
    funext v
    rcases v with a | b
    · exact hi.extend_apply x t a
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨a, ha⟩
    exact Sum.inl_ne_inr ha
  refine ⟨fun k => par_le fun a b hk L hl N _ => mem_seat.mpr fun t s => ?_, ?_⟩
  · have he : slice (onLeft X id) (onLeft Y id) t s (beside L N) =
        N (split B Y Q s).2 (split A X Q t).2 • L := by
      ext y x
      rw [slice_apply, h, h]
      exact mul_comm _ _
    rw [he]
    exact Submodule.smul_mem _ _ (P.mono (by omega : a ≤ k) hl)
  rintro _ ⟨K, N, hk, hn, rfl⟩
  refine ⟨K, hk, fun M => ?_⟩
  rw [expose_left, expose_left, pullPair_apply, expose_id, expose_id, hn]

theorem any_seat [IsEmpty S] (f : S → V) (g : S → U) : any Q V U ≤ (idle Q S).seat f g := by
  refine ⟨fun k M _ => mem_seat.mpr fun t s => ?_, fun L hl => ⟨_, rfl, fun M => ?_⟩⟩
  · rw [idle_top (by simp)]
    exact Submodule.mem_top
  obtain ⟨c, hc, hm⟩ := expose_sink g inferInstance M
  rw [hc, map_smul, hl]
  change _ = expose f M
  rw [hm, map_smul, expose_one]

/-- A wire that is only discarded may stay where it is. -/
theorem idle_drop [IsEmpty D] {P : Behaviour Q A D} (hp : ∀ k, P.space k = ⊤) {K : Pull Q A D}
    (hk : P.law K) (h1 : K 1 = 1) (g : D → A) : idle Q A ≤ P.seat id g := by
  refine ⟨fun k M _ => mem_seat.mpr fun t s => ?_, ?_⟩
  · rw [hp]
    exact Submodule.mem_top
  rintro _ rfl
  refine ⟨K, hk, fun M => ?_⟩
  obtain ⟨c, hc, hm⟩ := expose_sink g inferInstance M
  rw [hc, expose_id]
  conv_rhs => rw [hm]
  exact ((K.map_smul c 1).trans (congrArg (c • ·) h1)).symm

/-- An empty set of wires is dropped. -/
def skip (C A : Ports) [IsEmpty C] : side C A ≃ A := Equiv.emptySum C A

/-- Behaviours on no wires at all can be added. -/
theorem add_empty [IsEmpty C] [IsEmpty D] {R : Behaviour Q C D} (P : Behaviour Q A B)
    (hr : ∀ M, M ∈ R.space 0) {N : Pull Q C D} (hn : R.law N) (h1 : N 1 = 1) :
    P.wires (skip C A) (skip D B) ≤ R.par P := by
  have he (L : Act Q B A) : rename (skip D B) (skip C A) L = beside (Matrix.of fun _ _ => 1) L := by
    ext y x
    exact (one_mul _).symm
  refine ⟨?_, ?_⟩
  · rintro k _ ⟨L, hl, rfl⟩
    change rename (skip D B) (skip C A) L ∈ _
    rw [he]
    exact par_mem (Nat.zero_add k).le (hr _) hl
  rintro _ ⟨K, hk, rfl⟩
  refine ⟨N, K, hn, hk, pull_ext fun M L => ?_⟩
  have h1' {A C : Ports} [IsEmpty C] (L : Act Q A A) :
      beside (1 : Act Q C C) L = rename (skip C A) (skip C A) L := by
    ext y x
    refine (congrArg (· * _) ?_).trans (one_mul _)
    rw [Subsingleton.elim (split C A Q y).1 (split C A Q x).1, Matrix.one_apply_eq]
  have hs {A C : Ports} (c : ℂ) (T : Act Q C C) (L : Act Q A A) :
      beside (c • T) L = c • beside T L := by
    rw [beside, Matrix.smul_kronecker]
    rfl
  obtain ⟨c, _, hm⟩ := expose_sink (id : D → D) inferInstance M
  rw [hm, pullPair_apply, map_smul, h1, hs, hs, map_smul, h1', h1', realign_eq]

end

/-! ## Circuits -/

section

/-- A fault on an input or output wire is absorbed. -/
structure Closed (P : Behaviour Q A B) : Prop where
  before : (idle Q A).seq P ≤ P
  after : P.seq (idle Q B) ≤ P

variable {u : Script G A B} {v : Script G B C} {w : Script G C D}

theorem script_mem {k m : ℕ} (h : m ≤ k) {M : Act Q B A} (hm : Branch u m M) :
    M ∈ (script u).space k := Submodule.subset_span ⟨m, h, hm⟩

theorem script_then : (script u).seq (script v) ≤ script (u.thenDo v) := by
  refine ⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine mul_spans ?_ hn hl
    rintro N ⟨m, hm, hn⟩ L ⟨n, hn', hl⟩
    exact script_mem (m := n + m) (by omega) ⟨n, m, L, N, rfl, hl, hn, rfl⟩
  rintro _ ⟨_, _, rfl, rfl, rfl⟩
  exact (LinearMap.ext (pull_comp _ _)).symm

theorem then_script : script (u.thenDo v) ≤ (script u).seq (script v) := by
  refine ⟨fun k => Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨m, hm, a, b, L, N, hk, hl, hn, rfl⟩
    exact seq_mem (a := a) (b := b) (by omega) (script_mem le_rfl hl)
      (script_mem le_rfl hn)
  rintro _ rfl
  exact ⟨_, _, rfl, rfl, LinearMap.ext (pull_comp _ _)⟩

theorem script_both : (script u).par (script w) ≤ script (u.both w) := by
  refine ⟨fun k => par_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine beside_spans ?_ hl hn
    rintro L ⟨n, hn', hl⟩ N ⟨m, hm, hn⟩
    exact script_mem (m := n + m) (by omega) ⟨n, m, L, N, rfl, hl, hn, rfl⟩
  rintro _ ⟨_, _, rfl, rfl, rfl⟩
  exact pullPair_pull _ _

theorem both_script : script (u.both w) ≤ (script u).par (script w) := by
  refine ⟨fun k => Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨m, hm, a, b, L, N, hk, hl, hn, rfl⟩
    exact par_mem (a := a) (b := b) (by omega) (script_mem le_rfl hl)
      (script_mem le_rfl hn)
  rintro _ rfl
  exact ⟨_, _, rfl, rfl, (pullPair_pull _ _).symm⟩

theorem script_wires (i : E ≃ A) (o : F ≃ B) : (script u).wires i o ≤ script (u.wires i o) := by
  refine ⟨fun k => (Submodule.map_span_le _ _ _).mpr ?_, ?_⟩
  · rintro M ⟨m, hm, h⟩
    exact script_mem hm ⟨M, h, rfl⟩
  rintro _ ⟨_, rfl, rfl⟩
  exact realign_pull _ _ _

theorem wires_script (i : E ≃ A) (o : F ≃ B) : script (u.wires i o) ≤ (script u).wires i o := by
  refine ⟨fun k => Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨m, hm, N, hn, rfl⟩
    exact route_mem o i (script_mem hm hn)
  rintro _ rfl
  exact ⟨_, rfl, (realign_pull _ _ _).symm⟩

/-- Every wire of a circuit enters a gate, and a struck gate may do anything to its wires. So a
fault on a wire at the ends of a circuit counts as a fault of the circuit. -/
theorem script_closed : {A B : Ports} → (u : Script G A B) → Closed (script u)
  | _, _, .gate j g => by
    have ht {k : ℕ} (h : 1 ≤ k) :
        (script (Net.gate (G := G) j g)).space k = ⊤ :=
      eq_top_iff.mpr fun M _ => script_mem h (Or.inr rfl)
    refine ⟨⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩,
      ⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        obtain ⟨c, rfl⟩ := idle_zero hl
        rw [Matrix.mul_smul, Matrix.mul_one]
        exact Submodule.smul_mem _ _ hn
      rw [ht h]
      exact Submodule.mem_top
    · rintro _ ⟨_, _, rfl, rfl, rfl⟩
      rfl
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        obtain ⟨c, rfl⟩ := idle_zero hn
        rw [Matrix.smul_mul, Matrix.one_mul]
        exact Submodule.smul_mem _ _ hl
      rw [ht h]
      exact Submodule.mem_top
    rintro _ ⟨_, _, rfl, rfl, rfl⟩
    rfl
  | _, _, .thenDo u v => by
    have hu := script_closed u
    have hv := script_closed v
    exact ⟨((seq_mono le_rfl then_script).trans seq_assoc).trans
      ((seq_mono hu.before le_rfl).trans script_then),
      ((seq_mono then_script le_rfl).trans seq_assoc').trans
      ((seq_mono le_rfl hv.after).trans script_then)⟩
  | _, _, .both u v => by
    have hu := script_closed u
    have hv := script_closed v
    exact ⟨((seq_mono par_idle both_script).trans par_seq).trans
      ((par_mono hu.before hv.before).trans script_both),
      ((seq_mono both_script par_idle).trans par_seq).trans
      ((par_mono hu.after hv.after).trans script_both)⟩
  | _, _, .wires u i o => by
    have hu := script_closed u
    exact ⟨((seq_mono (wires_idle i) (wires_script i o)).trans wires_seq).trans
      ((wires_mono hu.before i o).trans (script_wires i o)),
      ((seq_mono (wires_script i o) (wires_idle o)).trans wires_seq).trans
      ((wires_mono hu.after i o).trans (script_wires i o))⟩

/-- Two circuits in turn, with the same spectators. -/
theorem then_spectators : ((script u).par (idle Q Z)).seq ((script v).par (idle Q Z)) ≤
    (script (u.thenDo v)).par (idle Q Z) :=
  par_seq.trans (par_mono script_then idle_seq)

/-- The spectators of the first of two parallel circuits are the inputs of the second and the
common spectators. -/
theorem first_part : (script u).par (idle Q (side C Z)) ≤
    (((script u).par (idle Q C)).par (idle Q Z)).wires (regroup A C Z) (regroup B C Z) :=
  (par_mono le_rfl par_idle).trans par_regroup

/-- The spectators of the second of two parallel circuits are the outputs of the first and the
common spectators. -/
theorem second_part : (script w).par (idle Q (side B Z)) ≤
    (((idle Q B).par (script w)).par (idle Q Z)).wires (exchange C B Z) (exchange D B Z) :=
  (par_mono le_rfl par_idle).trans par_exchange

/-- Two parallel circuits can be run one after the other: a fault on a wire that waits is absorbed
by the circuit that uses this wire. -/
theorem both_spectators :
    (((script u).par (idle Q C)).par (idle Q Z)).seq (((idle Q B).par (script w)).par (idle Q Z)) ≤
      (script (u.both w)).par (idle Q Z) :=
  par_seq.trans (par_mono (par_seq.trans ((par_mono (script_closed u).after
    (script_closed w).before).trans script_both)) idle_seq)

end

/-! ## Exchanging the two sides, and SWAP -/

section

variable {P : Behaviour Q A B} {R : Behaviour Q C D}

/-- The exchange of two sets of wires. -/
def flip (A B : Ports) : side A B ≃ side B A := Equiv.sumComm A B

theorem beside_flip (L : Act Q B A) (N : Act Q D C) :
    beside L N = rename (flip B D) (flip A C) (beside N L) := by
  ext y x
  exact mul_comm _ _

theorem par_flip : P.par R ≤ (R.par P).wires (flip A C) (flip B D) := by
  refine ⟨fun k => par_le fun a b hk L hl N hn => ?_, ?_⟩
  · rw [beside_flip]
    exact route_mem _ _ (par_mem (by omega : b + a ≤ k) hn hl)
  rintro _ ⟨K, N, hk, hn, rfl⟩
  refine ⟨_, ⟨N, K, hn, hk, rfl⟩, pull_ext fun M O => ?_⟩
  rw [pullPair_apply, beside_flip M O, realign_eq, pullPair_apply]
  exact beside_flip _ _

theorem wires_wires (i : C ≃ A) (o : D ≃ B) (e : E ≃ C) (d : F ≃ D) :
    (P.wires i o).wires e d ≤ P.wires (e.trans i) (d.trans o) := by
  refine ⟨?_, ?_⟩
  · rintro k _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    exact ⟨M, hm, rfl⟩
  rintro _ ⟨_, ⟨K, hk, rfl⟩, rfl⟩
  exact ⟨K, hk, rfl⟩

theorem wires_refl : P.wires (Equiv.refl A) (Equiv.refl B) ≤ P := by
  refine ⟨?_, ?_⟩
  · rintro k _ ⟨M, hm, rfl⟩
    exact hm
  rintro _ ⟨K, hk, rfl⟩
  exact hk

theorem wires_back (i : C ≃ A) (o : D ≃ B) : (P.wires i o).wires i.symm o.symm ≤ P := by
  refine (wires_wires i o i.symm o.symm).trans ?_
  rw [Equiv.symm_trans_self, Equiv.symm_trans_self]
  exact wires_refl

theorem back_wires (i : C ≃ A) (o : D ≃ B) : P ≤ (P.wires i o).wires i.symm o.symm := by
  refine ⟨fun k M hm => ?_, fun K hk => ⟨_, ⟨K, hk, rfl⟩, LinearMap.ext fun M => ?_⟩⟩
  · rw [← rename_back o i M]
    exact route_mem _ _ (route_mem o i hm)
  rw [realign_apply, realign_apply, rename_back]
  exact congrArg K (rename_back o o M).symm

/-- Seats of wires with new names. -/
theorem seat_back {i : C ≃ A} {o : D ≃ B} {f : C → V} {g : D → U} (hf : f.Injective)
    (hg : g.Injective) : P.seat (f ∘ i.symm) (g ∘ o.symm) ≤ (P.wires i o).seat f g := by
  have h := (seat_mono (back_wires (P := P) i o) (f ∘ i.symm) (g ∘ o.symm)).trans
    (seat_wires (hf.comp i.symm.injective) (hg.comp o.symm.injective))
  have he {Y Z : Ports} (i : Y ≃ Z) (f : Y → V) : (f ∘ i.symm) ∘ i.symm.symm = f :=
    funext fun z => congrArg f (i.symm_apply_apply z)
  have he' {Y Z : Ports} (i : Y ≃ Z) (f : Y → U) : (f ∘ i.symm) ∘ i.symm.symm = f :=
    funext fun z => congrArg f (i.symm_apply_apply z)
  rwa [he, he'] at h

/-- Junk on the left is forgotten. -/
theorem forget_left :
    (any Q X Y).par P ≤ P.seat (Sum.inr : A → side X A) (Sum.inr : B → side Y B) :=
  par_flip.trans ((wires_mono forget_junk _ _).trans
    (wires_seat (f := onLeft X id) (g := onLeft Y id) Sum.inl_injective Sum.inl_injective))

/-- Some of the idle wires are kept as spectators, the others are junk. -/
theorem keep {f : A → V} {g : B → U} {h : V ≃ side C A} {k : U ≃ side C B} {z : Z → C}
    (hz : z.Injective) (hf : ∀ a, h (f a) = .inr a) (hg : ∀ b, k (g b) = .inr b) :
    ((idle Q C).par P).wires h k ≤ (P.par (idle Q Z)).seat
      (Sum.elim f fun x => h.symm (.inl (z x))) (Sum.elim g fun x => k.symm (.inl (z x))) := by
  have h₁ := (par_mono (idle_seat (Q := Q) hz) (le_seat P)).trans
    (seat_par hz hz Function.injective_id Function.injective_id)
  have hi {A : Ports} : (onBoth z (id : A → A)).Injective :=
    Sum.map_injective.mpr ⟨hz, Function.injective_id⟩
  have h₂ := (wires_mono h₁ h k).trans (wires_seat hi hi)
  have h₃ := h₂.trans ((seat_mono par_flip _ _).trans
    (seat_wires (h.symm.injective.comp hi) (k.symm.injective.comp hi)))
  refine h₃.trans (le_of_eq ?_)
  congr 1
  · funext x
    rcases x with a | x
    · exact (h.symm_apply_eq.mpr (hf a).symm)
    rfl
  funext x
  rcases x with a | x
  · exact (k.symm_apply_eq.mpr (hg a).symm)
  rfl

theorem spectators_closed (u : Script G A B) : Closed ((script u).par (idle Q Z)) :=
  ⟨((seq_mono par_idle le_rfl).trans par_seq).trans (par_mono (script_closed u).before idle_seq),
    ((seq_mono le_rfl par_idle).trans par_seq).trans (par_mono (script_closed u).after idle_seq)⟩

theorem single_one_pull : (KrausFamily.single (1 : Act Q A A)).adjoint.map = LinearMap.id := by
  refine LinearMap.ext fun M => ?_
  change (KrausFamily.single (1 : Act Q A A)ᴴ).map M = M
  rw [KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]

/-- A permutation of the wires only changes the seats. -/
theorem permuted_mem (π : Equiv.Perm A) (k : ℕ) :
    rename π (Equiv.refl A) (1 : Act Q A A) ∈ ((idle Q A).seat id π.symm).space k := by
  refine mem_seat.mpr fun t s => ?_
  have h : slice id π.symm t s (rename π (Equiv.refl A) (1 : Act Q A A)) = 1 := by
    ext y x
    have h₁ : move Q π (Function.extend π.symm y s) = y :=
      funext fun a => π.symm.injective.extend_apply y s a
    have h₂ : move Q (Equiv.refl A) (Function.extend id x t) = x :=
      funext fun a => Function.injective_id.extend_apply x t a
    change (1 : Act Q A A) (move Q π _) (move Q (Equiv.refl A) _) = _
    rw [h₁, h₂]
  rw [h]
  exact one_mem_idle k

theorem permuted_law (π : Equiv.Perm A) : ((idle Q A).seat id π.symm).law
    (KrausFamily.single (rename π (Equiv.refl A) (1 : Act Q A A))).adjoint.map := by
  refine ⟨_, rfl, fun M => ?_⟩
  have h₁ : expose π.symm M = rename π π M := by
    have h := expose_move (f := (id : A → A)) (g := π.symm) (i := Equiv.refl A) (j := π)
      (fun a => π.apply_symm_apply a) M
    rwa [expose_id] at h
  have h₂ := realign_pull (Equiv.refl A) π (KrausFamily.single (1 : Act Q A A))
  change ((KrausFamily.single (1 : Act Q A A)).reindex (move Q (Equiv.refl A))
    (move Q π)).adjoint.map _ = _
  rw [← h₂, h₁, realign_eq, single_one_pull, expose_id]
  rfl

end

end Behaviour

end

end FTQCLean.AharonovBenOr.Network
