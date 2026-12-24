/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Cone
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Behaviours of noisy circuits and circuits seated in a larger register

A behaviour collects what is used about a noisy circuit when qudits are moved around it: the
operators it can apply with at most `k` faults, and a condition on its map without faults, in the
Heisenberg picture. Behaviours are composed, put side by side, and relabelled as circuits are.

A behaviour on wires `A → B` is seated in a register `V` by maps `A → V` and `B → V`: the wires of
the register outside the images are junk, on which anything may happen.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S U V X Y Z : Ports} {G : Alphabet Q}

/-- The operators possible with at most `k` faults, for each `k`, and a condition on the map
without faults, which acts on observables. -/
structure Behaviour (Q A B : Ports) where
  space : ℕ → Space Q B A
  mono : Monotone space
  law : Pull Q A B → Prop

namespace Behaviour

/-- `P ≤ R` if everything that `P` allows is allowed by `R`. -/
instance : Preorder (Behaviour Q A B) where
  le P R := (∀ k, P.space k ≤ R.space k) ∧ ∀ L, P.law L → R.law L
  le_refl _ := ⟨fun _ => le_rfl, fun _ h => h⟩
  le_trans _ _ _ h k := ⟨fun n => (h.1 n).trans (k.1 n), fun L hl => k.2 L (h.2 L hl)⟩

/-- Wires on which nothing happens; `k` faults are arbitrary operators on `k` wires. -/
def idle (Q A : Ports) : Behaviour Q A A where
  space k := Submodule.span ℂ {M | ∃ (T : Finset A) (N : A → Mat Q Q),
    T.card ≤ k ∧ (∀ a ∉ T, Scalar (N a)) ∧ M = bank N}
  mono _ _ h := Submodule.span_mono fun _ ⟨T, N, ht, hn⟩ => ⟨T, N, ht.trans h, hn⟩
  law L := L = LinearMap.id

/-- Arbitrary operators; only the trace is preserved. -/
def any (Q A B : Ports) : Behaviour Q A B where
  space _ := ⊤
  mono _ _ _ := le_rfl
  law L := L 1 = 1

/-- The behaviour of a circuit. -/
def script (u : Script G A B) : Behaviour Q A B where
  space k := Submodule.span ℂ {M | ∃ m ≤ k, Branch u m M}
  mono _ _ h := Submodule.span_mono fun _ ⟨m, hm, hb⟩ => ⟨m, hm.trans h, hb⟩
  law L := L = u.ideal.adjoint.map

/-- First `P`, then `R`; the numbers of faults add. -/
def seq (P : Behaviour Q A B) (R : Behaviour Q B C) : Behaviour Q A C where
  space k := Submodule.span ℂ {M | ∃ a b, a + b ≤ k ∧ ∃ L ∈ P.space a, ∃ N ∈ R.space b, M = N * L}
  mono _ _ h := Submodule.span_mono fun _ ⟨a, b, hk, hm⟩ => ⟨a, b, hk.trans h, hm⟩
  law L := ∃ K N, P.law K ∧ R.law N ∧ L = K.comp N

/-- `P` and `R` side by side; the numbers of faults add. -/
def par (P : Behaviour Q A B) (R : Behaviour Q C D) : Behaviour Q (side A C) (side B D) where
  space k := Submodule.span ℂ
    {M | ∃ a b, a + b ≤ k ∧ ∃ L ∈ P.space a, ∃ N ∈ R.space b, M = beside L N}
  mono _ _ h := Submodule.span_mono fun _ ⟨a, b, hk, hm⟩ => ⟨a, b, hk.trans h, hm⟩
  law L := ∃ K N, P.law K ∧ R.law N ∧ L = pullPair K N

/-- New names of the wires. -/
def wires (P : Behaviour Q A B) (i : C ≃ A) (o : D ≃ B) : Behaviour Q C D where
  space k := route o i (P.space k)
  mono _ _ h := Submodule.map_mono (P.mono h)
  law L := ∃ K, P.law K ∧ L = realign i o K

/-- The part of an operator on a register that acts on the seated wires, when the junk has the
values `t` at the input and `s` at the output. -/
def slice (f : A → V) (g : B → U) (t : Wire V Q) (s : Wire U Q) : Act Q U V →ₗ[ℂ] Act Q B A where
  toFun M := Matrix.of fun y x => M (Function.extend g y s) (Function.extend f x t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_apply (f : A → V) (g : B → U) (t : Wire V Q) (s : Wire U Q) (M : Act Q U V)
    (y : Wire B Q) (x : Wire A Q) :
    slice f g t s M y x = M (Function.extend g y s) (Function.extend f x t) := rfl

/-- The behaviour `P` on the wires of a register given by `f` and `g`, and anything on the other
wires. -/
def seat (P : Behaviour Q A B) (f : A → V) (g : B → U) : Behaviour Q V U where
  space k := ⨅ t, ⨅ s, (P.space k).comap (slice f g t s)
  mono _ _ h := iInf_mono fun _ => iInf_mono fun _ => Submodule.comap_mono (P.mono h)
  law L := ∃ K, P.law K ∧ ∀ M, L (expose g M) = expose f (K M)

theorem mem_seat {P : Behaviour Q A B} {f : A → V} {g : B → U} {k : ℕ} {M : Act Q U V} :
    M ∈ (P.seat f g).space k ↔ ∀ t s, slice f g t s M ∈ P.space k := by
  simp only [seat, Submodule.mem_iInf, Submodule.mem_comap]

/-! ## Operators of a composition -/

section

variable {P : Behaviour Q A B} {R : Behaviour Q B C} {T : Behaviour Q C D} {a b k : ℕ}

theorem seq_mem (h : a + b ≤ k) {L : Act Q B A} (hl : L ∈ P.space a) {N : Act Q C B}
    (hn : N ∈ R.space b) : N * L ∈ (P.seq R).space k :=
  Submodule.subset_span ⟨a, b, h, L, hl, N, hn, rfl⟩

theorem par_mem (h : a + b ≤ k) {L : Act Q B A} (hl : L ∈ P.space a) {N : Act Q D C}
    {R : Behaviour Q C D} (hn : N ∈ R.space b) : beside L N ∈ (P.par R).space k :=
  Submodule.subset_span ⟨a, b, h, L, hl, N, hn, rfl⟩

theorem seq_le {W : Space Q C A}
    (h : ∀ a b, a + b ≤ k → ∀ L ∈ P.space a, ∀ N ∈ R.space b, N * L ∈ W) :
    (P.seq R).space k ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, hk, L, hl, N, hn, rfl⟩
  exact h a b hk L hl N hn

theorem par_le {R : Behaviour Q C D} {W : Space Q (side B D) (side A C)}
    (h : ∀ a b, a + b ≤ k → ∀ L ∈ P.space a, ∀ N ∈ R.space b, beside L N ∈ W) :
    (P.par R).space k ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, hk, L, hl, N, hn, rfl⟩
  exact h a b hk L hl N hn

/-- A linear map that sends generators of a composition into a space sends every element there. -/
theorem seq_map {W : Space Q E F} (φ : Act Q C A →ₗ[ℂ] Act Q E F)
    (h : ∀ a b, a + b ≤ k → ∀ L ∈ P.space a, ∀ N ∈ R.space b, φ (N * L) ∈ W)
    {M : Act Q C A} (hm : M ∈ (P.seq R).space k) : φ M ∈ W :=
  seq_le (W := W.comap φ) h hm

theorem par_map {R : Behaviour Q C D} {W : Space Q E F}
    (φ : Act Q (side B D) (side A C) →ₗ[ℂ] Act Q E F)
    (h : ∀ a b, a + b ≤ k → ∀ L ∈ P.space a, ∀ N ∈ R.space b, φ (beside L N) ∈ W)
    {M : Act Q (side B D) (side A C)} (hm : M ∈ (P.par R).space k) : φ M ∈ W :=
  par_le (W := W.comap φ) h hm

theorem seq_mono {P' : Behaviour Q A B} {R' : Behaviour Q B C} (h : P ≤ P') (k : R ≤ R') :
    P.seq R ≤ P'.seq R' :=
  ⟨fun _ => seq_le fun _ _ hk _ hl _ hn => seq_mem hk (h.1 _ hl) (k.1 _ hn),
    fun _ ⟨K, N, hk, hn, he⟩ => ⟨K, N, h.2 _ hk, k.2 _ hn, he⟩⟩

theorem par_mono {P' : Behaviour Q A B} {R R' : Behaviour Q C D} (h : P ≤ P') (k : R ≤ R') :
    P.par R ≤ P'.par R' :=
  ⟨fun _ => par_le fun _ _ hk _ hl _ hn => par_mem hk (h.1 _ hl) (k.1 _ hn),
    fun _ ⟨K, N, hk, hn, he⟩ => ⟨K, N, h.2 _ hk, k.2 _ hn, he⟩⟩

theorem wires_mono {P' : Behaviour Q A B} (h : P ≤ P') (i : C ≃ A) (o : D ≃ B) :
    P.wires i o ≤ P'.wires i o :=
  ⟨fun k => Submodule.map_mono (h.1 k), fun _ ⟨K, hk, he⟩ => ⟨K, h.2 _ hk, he⟩⟩

theorem seat_mono {P' : Behaviour Q A B} (h : P ≤ P') (f : A → V) (g : B → U) :
    P.seat f g ≤ P'.seat f g :=
  ⟨fun k _ hm => mem_seat.mpr fun t s => h.1 k (mem_seat.mp hm t s),
    fun _ ⟨K, hk, he⟩ => ⟨K, h.2 _ hk, he⟩⟩

theorem seq_assoc : P.seq (R.seq T) ≤ (P.seq R).seq T := by
  refine ⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine seq_map (mulRightLinearMap _ ℂ L) (fun c d hd K hK O hO => ?_) hn
    change O * K * L ∈ _
    rw [Matrix.mul_assoc]
    exact seq_mem (a := a + c) (by omega) (seq_mem le_rfl hl hK) hO
  rintro _ ⟨K, _, hk, ⟨N, O, hn, ho, rfl⟩, rfl⟩
  exact ⟨_, _, ⟨_, _, hk, hn, rfl⟩, ho, rfl⟩

theorem seq_assoc' : (P.seq R).seq T ≤ P.seq (R.seq T) := by
  refine ⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine seq_map (mulLeftLinearMap _ ℂ N) (fun c d hd K hK O hO => ?_) hl
    change N * (O * K) ∈ _
    rw [← Matrix.mul_assoc]
    exact seq_mem (b := d + b) (by omega) hK (seq_mem le_rfl hO hn)
  rintro _ ⟨_, K, ⟨N, O, hn, ho, rfl⟩, hk, rfl⟩
  exact ⟨_, _, hn, ⟨_, _, ho, hk, rfl⟩, rfl⟩

/-- Two compositions side by side are the composition of two pairs. -/
theorem par_seq {P' : Behaviour Q D E} {R' : Behaviour Q E F} :
    (P.par P').seq (R.par R') ≤ (P.seq R).par (P'.seq R') := by
  refine ⟨fun k => seq_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine par_map (mulLeftLinearMap _ ℂ N) (fun c d hd K hK O hO => ?_) hl
    refine par_map (mulRightLinearMap _ ℂ (beside K O)) (fun c' d' hd' K' hK' O' hO' => ?_)
      hn
    change beside K' O' * beside K O ∈ _
    rw [beside_mul]
    exact par_mem (a := c + c') (b := d + d') (by omega) (seq_mem le_rfl hK hK')
      (seq_mem le_rfl hO hO')
  rintro _ ⟨_, _, ⟨K, N, hk, hn, rfl⟩, ⟨K', N', hk', hn', rfl⟩, rfl⟩
  exact ⟨_, _, ⟨_, _, hk, hk', rfl⟩, ⟨_, _, hn, hn', rfl⟩, (pullPair_comp _ _ _ _).symm⟩

theorem wires_seq {i : D ≃ A} {m : E ≃ B} {o : F ≃ C} :
    (P.wires i m).seq (R.wires m o) ≤ (P.seq R).wires i o := by
  refine ⟨fun k => seq_le ?_, ?_⟩
  · rintro a b hk _ ⟨L, hl, rfl⟩ _ ⟨N, hn, rfl⟩
    change rename o m N * rename m i L ∈ _
    rw [rename_mul]
    exact route_mem o i (seq_mem hk hl hn)
  rintro _ ⟨_, _, ⟨K, hk, rfl⟩, ⟨N, hn, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, _, hk, hn, rfl⟩, (realign_comp i m o K N).symm⟩

end

/-! ## Relabelling -/

section

variable {P : Behaviour Q A B} {R : Behaviour Q C D} {T : Behaviour Q E F}

/-- Two changes of names side by side. -/
def sides (i : X ≃ A) (e : Z ≃ C) : side X Z ≃ side A C := i.sumCongr e

theorem beside_conjugate (i : X ≃ A) (o : Y ≃ B) (e : Z ≃ C) (d : S ≃ D) (L : Act Q B A)
    (N : Act Q D C) : beside (rename o i L) (rename d e N) =
      rename (sides o d) (sides i e) (beside L N) := rfl

theorem wires_par (i : X ≃ A) (o : Y ≃ B) (e : Z ≃ C) (d : S ≃ D) :
    (P.par R).wires (sides i e) (sides o d) ≤
      (P.wires i o).par (R.wires e d) := by
  refine ⟨fun k => ?_, ?_⟩
  · rintro _ ⟨M, hm, rfl⟩
    refine par_map _ (fun a b hk L hl N hn => ?_) hm
    exact par_mem (P := P.wires i o) (R := R.wires e d) hk (route_mem o i hl) (route_mem d e hn)
  rintro _ ⟨_, ⟨K, N, hk, hn, rfl⟩, rfl⟩
  refine ⟨_, _, ⟨_, hk, rfl⟩, ⟨_, hn, rfl⟩, pull_ext fun M O => ?_⟩
  rw [← move_back o M, ← move_back d O, pullPair_apply, realign_eq, realign_eq, beside_conjugate,
    realign_eq, pullPair_apply, beside_conjugate]

/-- The regrouping of three sets of wires. -/
def regroup (A B C : Ports) : side A (side B C) ≃ side (side A B) C :=
  (Equiv.sumAssoc A B C).symm

/-- The exchange of the first two of three sets of wires. -/
def exchange (A B C : Ports) : side A (side B C) ≃ side (side B A) C where
  toFun
    | .inl a => .inl (.inr a)
    | .inr (.inl b) => .inl (.inl b)
    | .inr (.inr c) => .inr c
  invFun
    | .inl (.inl b) => .inr (.inl b)
    | .inl (.inr a) => .inl a
    | .inr c => .inr (.inr c)
  left_inv x := by rcases x with a | b | c <;> rfl
  right_inv x := by rcases x with (a | b) | c <;> rfl

theorem beside_regroup (L : Act Q B A) (M : Act Q D C) (N : Act Q F E) :
    beside L (beside M N) = rename (regroup B D F) (regroup A C E) (beside (beside L M) N) := by
  ext x y
  exact (mul_assoc _ _ _).symm

theorem beside_exchange (L : Act Q B A) (M : Act Q D C) (N : Act Q F E) :
    beside L (beside M N) = rename (exchange B D F) (exchange A C E) (beside (beside M L) N) := by
  ext x y
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem rename_back (o : D ≃ B) (i : C ≃ A) (M : Act Q B A) :
    rename o.symm i.symm (rename o i M) = M := by
  ext x y
  change M (move Q o (move Q o.symm x)) (move Q i (move Q i.symm y)) = _
  have h {A B : Ports} (z : Wire A Q) (e : B ≃ A) : move Q e (move Q e.symm z) = z :=
    funext fun a => congrArg z (e.apply_symm_apply a)
  rw [h, h]

/-- The operator `L ⊗ N` as a linear function of `N`. -/
def besideMap (L : Act Q B A) : Act Q D C →ₗ[ℂ] Act Q (side B D) (side A C) where
  toFun N := beside L N
  map_add' N N' := by ext; simp [beside, Matrix.kroneckerMap_apply, mul_add]
  map_smul' c N := by ext; simp [beside, Matrix.kroneckerMap_apply, mul_left_comm]

private theorem law_three {K : Pull Q A B} {N : Pull Q C D} {O : Pull Q E F}
    {L : Pull Q (side A (side C E)) (side B (side D F))}
    {L' : Pull Q (side A (side C E)) (side B (side D F))}
    (h : ∀ X Y Z, L (beside X (beside Y Z)) = beside (K X) (beside (N Y) (O Z)))
    (h' : ∀ X Y Z, L' (beside X (beside Y Z)) = beside (K X) (beside (N Y) (O Z))) : L = L' := by
  refine pull_ext fun X M => ?_
  let φ (H : Pull Q (side A (side C E)) (side B (side D F))) :
      Pull Q (side A (side C E)) (side D F) :=
    H.comp (besideMap (D := side D F) (C := side D F) X)
  have hφ : φ L = φ L' := pull_ext fun Y Z => (h X Y Z).trans (h' X Y Z).symm
  exact LinearMap.congr_fun hφ M

theorem par_regroup : P.par (R.par T) ≤
    ((P.par R).par T).wires (regroup A C E) (regroup B D F) := by
  refine ⟨fun k => par_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine par_map (besideMap (D := side D F) (C := side C E) L) (fun c d hd K hK O hO => ?_) hn
    change beside L (beside K O) ∈ _
    rw [beside_regroup]
    exact route_mem _ _ (par_mem (a := a + c) (by omega) (par_mem le_rfl hl hK) hO)
  rintro _ ⟨K, _, hk, ⟨N, O, hn, ho, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, _, ⟨_, _, hk, hn, rfl⟩, ho, rfl⟩, law_three (K := K) (N := N) (O := O) ?_ ?_⟩
  · intro X Y Z
    rw [pullPair_apply, pullPair_apply]
  intro X Y Z
  rw [beside_regroup, realign_eq, pullPair_apply, pullPair_apply, beside_regroup]

theorem par_exchange :
    P.par (R.par T) ≤ ((R.par P).par T).wires (exchange A C E) (exchange B D F) := by
  refine ⟨fun k => par_le fun a b hk L hl N hn => ?_, ?_⟩
  · refine par_map (besideMap (D := side D F) (C := side C E) L) (fun c d hd K hK O hO => ?_) hn
    change beside L (beside K O) ∈ _
    rw [beside_exchange]
    exact route_mem _ _ (par_mem (a := c + a) (by omega) (par_mem le_rfl hK hl) hO)
  rintro _ ⟨K, _, hk, ⟨N, O, hn, ho, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, _, ⟨_, _, hn, hk, rfl⟩, ho, rfl⟩, law_three (K := K) (N := N) (O := O) ?_ ?_⟩
  · intro X Y Z
    rw [pullPair_apply, pullPair_apply]
  intro X Y Z
  rw [beside_exchange, realign_eq, pullPair_apply, pullPair_apply, beside_exchange]

end

end Behaviour

end

end FTQCLean.AharonovBenOr.LevelReduction
