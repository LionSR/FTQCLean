/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Fourier

/-!
# Fault-tolerant procedures

Theorems 5 and 6 of Aharonov and Ben-Or say that every gate has a procedure on encoded blocks which
applies the gate to the encoded state, and in which one fault affects few letters of every block at
the end. `FaultTolerant P ℓ U V D` is this statement for a program `P` and an operation `D`.
Without faults the program sends the state `U ρ Uᴴ` to `V D(ρ) Vᴴ`. With one arbitrary fault its
operators send `U` to a combination of operators `E * V * D.op i`, where every `E` acts on at most
`ℓ` columns. A column has one letter of every block.

`Moves.faultTolerant` derives this from the calculus of `BlockPrograms`. The last section carries a
program over to an alphabet with one more gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B : Ports} {G : Alphabet Q} {I J X Y Z : Type}

namespace Program

variable {L : Layout Q X} {M : Layout Q Y}

/-- The channel of a program without faults, on the letters of its registers. -/
def ideal (P : Program G L M) : KrausFamily X Y := P.net.ideal.reindex L.unpack.symm M.unpack.symm

theorem ideal_act (P : Program G L M) (i : P.ideal.Index) : P.act 0 (P.ideal.op i) := by
  have hv {A B : Ports} (v : Script G A B) : v.forget = v := by
    induction v <;> simp_all only [Net.forget, Net.index]
  have h := P.net.run_branch (fun _ => false) (G.intact Unit) i
  rw [hv, Net.fired_false] at h
  exact ⟨_, h, rfl⟩

theorem ideal_tp [Finite X] [DecidableEq X] [Fintype Y] (P : Program G L M) : P.ideal.IsTP := by
  let := Fintype.ofFinite X
  exact P.net.ideal_tp.reindex _ _

end Program

/-- A channel whose operators send `U` to multiples of `V` sends the state `U ρ Uᴴ` to `V ρ Vᴴ`. -/
theorem channel_map [Fintype X] [Fintype Y] [DecidableEq X] [Fintype J]
    [DecidableEq J] {K : KrausFamily X Y} (hK : K.IsTP) {U : Matrix X J ℂ} {V : Matrix Y J ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (h : ∀ i, ∃ z : ℂ, K.op i * U = z • V)
    (ρ : Matrix J J ℂ) : K.map (U * ρ * Uᴴ) = V * ρ * Vᴴ := by
  classical
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j⟩⟩
  · have h₁ : U * ρ * Uᴴ = 0 := by
      ext x y
      simp [Matrix.mul_apply]
    have h₂ : V * ρ * Vᴴ = 0 := by
      ext x y
      simp [Matrix.mul_apply]
    rw [h₁, h₂, map_zero]
  have hu : (KrausFamily.single U).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hU]
  have hv : (KrausFamily.single V).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hV]
  have he : (K.comp (KrausFamily.single U)).map = (KrausFamily.single V).map :=
    line_agreement j (hK.comp hu) hv V (fun x => h x.1) fun _ => ⟨1, (one_smul _ _).symm⟩
  simpa only [KrausFamily.map_comp, KrausFamily.map_single] using LinearMap.congr_fun he ρ

end

end FTQCLean.AharonovBenOr.LevelReduction

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J K X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {G : Alphabet (fieldPorts p)} {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}

/-- A program on encoded blocks is a fault-tolerant procedure of spread `ℓ` for the operation `D`.
The columns of `U` and `V` are the encoded inputs and the encoded outputs. Without faults the
program sends `U ρ Uᴴ` to `V D(ρ) Vᴴ`. With one arbitrary fault, the errors at the end are
combinations of operators on at most `ℓ` columns, that is on at most `ℓ` letters of every block. -/
structure FaultTolerant (P : Program G (L.many I) (M.many I)) (ℓ : ℕ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) (D : KrausFamily J K) : Prop where
  clean : ∀ ρ : Matrix J J ℂ, P.ideal.map (U * ρ * Uᴴ) = V * D.map ρ * Vᴴ
  spread : ∀ T, P.act 1 T → ∃ s : Finset I, s.card ≤ ℓ ∧ T * U ∈ ⨆ i, Window s (V * D.op i)

theorem Moves.faultTolerant {P : Program G (L.many I) (M.many I)}
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) K ℂ} {W : Matrix K J ℂ}
    (h : Moves P 1 U (V * W)) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    FaultTolerant P 1 U V (KrausFamily.single W) where
  clean ρ := by
    have hh : (V * W)ᴴ * (V * W) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hW]
    rw [channel_map P.ideal_tp hU hh (fun i => h.line (P.ideal_act i)), KrausFamily.map_single,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  spread T ht := by
    obtain ⟨s, hs, hm⟩ := h le_rfl ht
    refine ⟨s, hs, Submodule.mem_iSup_of_mem () ?_⟩
    have hh := hm U (t := ∅) (by simp) (window_unit _ _)
    rw [union_empty] at hh
    exact hh

omit [DecidableEq X] in
/-- A procedure without output only has to be a circuit: it is the trace. -/
theorem FaultTolerant.of_unique [Unique Y] [Unique K] (P : Program G (L.many I) (M.many I))
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) K ℂ} {D : KrausFamily J K}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hD : D.IsTP)
    (hs : (⊤ : Submodule ℂ (Matrix K J ℂ)) = Submodule.span ℂ (Set.range D.op)) (ℓ : ℕ) :
    FaultTolerant P ℓ U V D := by
  classical
  have hone : V default default ≠ 0 := by
    intro h
    have h₁ := congrFun (congrFun hV default) default
    rw [Matrix.mul_apply, Fintype.sum_unique, h, mul_zero, Matrix.one_apply_eq] at h₁
    exact zero_ne_one h₁
  have hsurj (T : Matrix (I → Y) J ℂ) : ∃ R : Matrix K J ℂ, T = V * R := by
    refine ⟨Matrix.of fun _ j => (V default default)⁻¹ * T default j, ?_⟩
    ext x j
    rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim x default]
    exact (mul_inv_cancel_left₀ hone _).symm
  refine ⟨fun ρ => ?_, fun T _ => ⟨∅, by simp, ?_⟩⟩
  · have hv : V * Vᴴ = 1 := by
      ext x y
      rw [Subsingleton.elim x default, Subsingleton.elim y default, Matrix.one_apply_eq,
        Matrix.mul_apply, Fintype.sum_unique]
      have h₁ := congrFun (congrFun hV default) default
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at h₁
      rw [mul_comm]
      exact h₁
    have ht : (P.ideal.map (U * ρ * Uᴴ)).trace = (V * D.map ρ * Vᴴ).trace := by
      rw [KrausFamily.trace_map P.ideal_tp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU,
        Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
        KrausFamily.trace_map hD]
    ext x y
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    rwa [Matrix.trace, Matrix.trace, Fintype.sum_unique, Fintype.sum_unique] at ht
  obtain ⟨R, hR⟩ := hsurj (T * U)
  have hr : R ∈ Submodule.span ℂ (Set.range D.op) := hs ▸ Submodule.mem_top
  rw [hR]
  refine Submodule.span_induction (p := fun R _ => V * R ∈ ⨆ i, Window ∅ (V * D.op i))
    ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i (window_unit _ _)
  · rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  · intro A B _ _ ha hb
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ ha hb
  intro c A _ ha
  rw [Matrix.mul_smul]
  exact Submodule.smul_mem _ _ ha

/-! ### Blank registers -/

omit [Fact p.Prime] [Fintype I] [DecidableEq I] in
theorem fresh_gram (x : X) : (freshState x)ᴴ * freshState x = 1 := by
  ext i j
  simp [Matrix.mul_apply, freshState]

/-- Registers with the letter `0` on every wire, one in every column. -/
def blanks (L : Layout (fieldPorts p) X) [Occupied L] (I : Type) [Fintype I] [DecidableEq I]
    [Nonempty I] : Program (polynomialAlphabet p) (vacuum p) (L.many I) :=
  (Program.Batch.assemble (fun _ : I => load L)
    (fun _ => rfl)).program.route (nilView p I) (Wiring.refl _)

theorem blanks_source (L : Layout (fieldPorts p) X) [Occupied L] [Nonempty I] (k : ℕ) :
    Source (blanks L I) (freshState fun _ : I => origin L) k := by
  intro n A _ ha
  obtain ⟨B, hb, rfl⟩ := Program.route_act ha
  obtain ⟨s, hs, hm⟩ := window_batch (J := Unit) _ (F := fun _ : I => freshState (origin L))
    (fun _ => fresh_gram _) (fun _ => (load_exact L).line) hb
  refine ⟨s, hs, ?_⟩
  let u : Matrix (I → Unit) Unit ℂ := Matrix.of fun _ _ => 1
  have h := hm (t := ∅) u _ (window_unit _ _)
  rw [union_empty] at h
  have h₁ : Matrix.piKron (fun _ : I => freshState (origin L)) * u =
      freshState fun _ : I => origin L := by
    ext x i
    rw [Matrix.mul_apply, Fintype.sum_unique]
    exact (mul_one _).trans (delta_product x _)
  rw [h₁] at h
  refine (congrArg (· ∈ Window s (freshState fun _ : I => origin L)) ?_).mpr h
  ext x i
  rw [Matrix.mul_apply, Fintype.sum_unique]
  exact (mul_one _).symm

/-! ### Decoding -/

/-- Every column computes the letter `d r` from the word `r` of the block and adds it to a fresh
letter. Each column works on its own copy of the word. -/
def readOut [Nonempty I] (d : (I → ZMod p) → ZMod p) :
    Program (polynomialAlphabet p) ((cell p).many I) ((cell p).many I) :=
  interact (cell p) (cell p) (fun _ v => Equiv.addRight (d v)) (blanks (cell p) I)
    (Equiv.prodComm (ZMod p) (ZMod p))

theorem readOut_moves [Nonempty I] {d : (I → ZMod p) → ZMod p} {U : Matrix (I → ZMod p) Unit ℂ}
    {a : ZMod p} (h : ∀ r, U r () ≠ 0 → ∀ s : Finset I, s.card ≤ 1 → ∀ w, Agrees s r w → d w = a) :
    Moves (readOut d) 1 U (freshState fun _ : I => a) := by
  have hz : Source (blanks (cell p) I) (freshState (0 : I → ZMod p)) 1 := blanks_source (cell p) 1
  refine interact_moves (cell p) (cell p) _ hz _ ?_
  intro s hs r
  have hr (x : I → ZMod p) : rows (couple (Equiv.prodComm (ZMod p) (ZMod p))
      (besideFresh U (freshState (0 : I → ZMod p)))) r x () =
        U r () * freshState (0 : I → ZMod p) x () := by
    rw [rows, Matrix.submatrix_apply, couple, perm_pull]
    rfl
  by_cases hu : U r () = 0
  · refine Or.inl ?_
    ext x u
    rw [hr, hu, zero_mul]
    rfl
  have hw {t : Finset I} (ht : t.card ≤ 1) {w : I → ZMod p} (hw : Agrees t r w) : d w = a :=
    h r hu t ht w hw
  refine Or.inr ⟨fun i _ w h' => ?_, ?_⟩
  · change Equiv.addRight (d w) = Equiv.addRight (d r)
    rw [hw hs h', hw (t := ∅) (by simp) fun _ _ => rfl]
  have ht : decided (fun (_ : I) v => Equiv.addRight (d v)) r *
      rows (couple (Equiv.prodComm (ZMod p) (ZMod p))
        (besideFresh U (freshState (0 : I → ZMod p)))) r =
      U r () • freshState fun _ : I => a := by
    ext x u
    rw [decided, perm_pull, hr, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [hw (t := ∅) (by simp) fun _ _ => rfl]
    simp only [freshState, Matrix.of_apply]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    simp only [funext_iff, Pi.zero_apply, Equiv.symm_apply_eq, Equiv.coe_addRight, zero_add]
  rw [ht]
  exact Submodule.smul_mem _ _ (window_unit _ _)

/-! ### Changes of register coordinates -/

omit [Fintype J] [DecidableEq J] in
/-- The same program between other names of the values of the registers. -/
theorem Moves.route {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    {L' : Layout (fieldPorts p) X'} {M' : Layout (fieldPorts p) Y'} {k : ℕ}
    {P : Program G (L.many I) (M.many I)} {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ}
    (h : Moves P k U V) (u : Wiring L' L) (v : Wiring M' M) :
    Moves (P.route (u.many (I := I)) (v.many (I := I))) k
      (U.submatrix (fun x i => u.basis (x i)) id) (V.submatrix (fun x i => v.basis (x i)) id) := by
  have key {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (e : X' ≃ X)
      {t : Finset I} {U T : Matrix (I → X) J ℂ} (ht : T ∈ Window t U) :
      T.submatrix (Equiv.piCongrRight fun _ : I => e) id ∈
        Window t (U.submatrix (Equiv.piCongrRight fun _ : I => e) id) := by
    let W := Window t (U.submatrix (Equiv.piCongrRight fun _ : I => e) id)
    refine Submodule.span_induction
      (p := fun M _ => M.submatrix (Equiv.piCongrRight fun _ : I => e) id ∈ W) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨E, he, rfl⟩
      refine Submodule.subset_span ⟨fun i => (E i).submatrix e e, fun i hi => ?_, ?_⟩
      · exact (congrArg (·.submatrix e e) (he i hi)).trans (Matrix.submatrix_one_equiv e)
      rw [← Matrix.submatrix_mul_equiv (Matrix.piKron E) U _
        (Equiv.piCongrRight fun _ : I => e) id]
      rfl
    · exact W.zero_mem
    · exact fun _ _ _ _ ha hb => W.add_mem ha hb
    exact fun c _ _ ha => W.smul_mem c ha
  intro n A hn ha
  obtain ⟨B, hb, rfl⟩ := Program.route_act ha
  obtain ⟨s, hs, hm⟩ := h hn hb
  refine ⟨s, hs, fun {t} T ht hT => ?_⟩
  have h₁ := key u.basis.symm hT
  have h₂ : (U.submatrix (Equiv.piCongrRight fun _ : I => u.basis) id).submatrix
      (Equiv.piCongrRight fun _ : I => u.basis.symm) id = U := by
    ext x j
    exact congrArg (fun y => U y j) (funext fun i => u.basis.apply_symm_apply (x i))
  have h₃ := key v.basis (hm _ ht (h₂ ▸ h₁))
  have h₄ : T = (T.submatrix (Equiv.piCongrRight fun _ : I => u.basis.symm) id).submatrix
      (Equiv.piCongrRight fun _ : I => u.basis) id := by
    ext x j
    exact congrArg (fun y => T y j) (funext fun i => (u.basis.symm_apply_apply (x i)).symm)
  have h₅ : B.submatrix (v.many (I := I)).basis (u.many (I := I)).basis * T =
      (B * T.submatrix (Equiv.piCongrRight fun _ : I => u.basis.symm) id).submatrix
        (Equiv.piCongrRight fun _ : I => v.basis) id := by
    conv_lhs => rw [h₄]
    exact Matrix.submatrix_mul_equiv _ _ _ _ _
  rw [h₅]
  exact h₃

/-- Registers of the wires `A`, with their words as values. -/
def raw (A : Ports) : Layout (fieldPorts p) (Wire A (fieldPorts p)) := ⟨A, Equiv.refl _⟩

/-- The wires of a register, with its values as names of the words. -/
def rawWiring (L : Layout (fieldPorts p) X) : Wiring (raw L.ports) L :=
  ⟨Equiv.refl _, L.unpack, fun x _ => congrFun (L.unpack.symm_apply_apply x).symm _⟩

theorem cleanBank_gram {A S Q : Ports} {E : Mat (words S Q) Q} (hE : Eᴴ * E = 1) :
    (cleanBank E A)ᴴ * cleanBank E A = 1 := by
  ext a b
  have hh (c : A) : ∑ x : S → Q, star (E x (a c)) * E x (b c) = if a c = b c then 1 else 0 := by
    have := congrFun (congrFun hE (a c)) (b c)
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc
    _ = ∑ x : A → S → Q, star (cleanBank E A x a) * cleanBank E A x b := rfl
    _ = ∑ x : A → S → Q, ∏ c, star (E (x c) (a c)) * E (x c) (b c) := by
      refine sum_congr rfl fun x _ => ?_
      rw [prod_mul_distrib, ← star_prod]
      rfl
    _ = ∏ c, ∑ x : S → Q, star (E x (a c)) * E x (b c) :=
      (Fintype.prod_sum fun (c : A) (x : S → Q) => star (E x (a c)) * E x (b c)).symm
    _ = ∏ c, if a c = b c then 1 else 0 := prod_congr rfl fun c _ => hh c
    _ = _ := by rw [delta_product, Matrix.one_apply]

omit [DecidableEq Y] in
/-- Encoding every register in its own block is an isometry. -/
theorem encoded_gram {E : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p)}
    (hE : Eᴴ * E = 1) (L : Layout (fieldPorts p) X) : (L.encoded E)ᴴ * L.encoded E = 1 := by
  rw [Layout.encoded, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    cleanBank_gram hE, Matrix.submatrix_one_equiv]

omit [Fintype J] [DecidableEq J] in
/-- Other names for the logical values. -/
theorem Moves.rename {P : Program G (L.many I) (M.many I)} {k : ℕ} {U : Matrix (I → X) J ℂ}
    {V : Matrix (I → Y) J ℂ} (h : Moves P k U V) {J' : Type} (u : J' ≃ J) :
    Moves P k (U.submatrix id u) (V.submatrix id u) := by
  intro n A hn ha
  obtain ⟨s, hs, hm⟩ := h hn ha
  refine ⟨s, hs, fun {t} T ht hT => ?_⟩
  have h₁ := pull_window hT u.symm
  rw [Matrix.submatrix_submatrix, Function.comp_id, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at h₁
  have h₂ := pull_window (hm _ ht h₁) u
  have h₃ : (A * T.submatrix id u.symm).submatrix id u = A * T := by
    ext x j
    exact sum_congr rfl fun y _ => congrArg (fun i => A x y * T y i) (u.symm_apply_apply j)
  rwa [h₃] at h₂

/-- A procedure between arbitrary registers, seen on the wires of the alphabet. -/
theorem Moves.wires {E : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p)}
    {P : Program G (L.many I) (M.many I)} {k : ℕ} {V : Act (fieldPorts p) M.ports L.ports}
    (h : Moves P k (L.encoded E) (M.encoded E * M.readGate L V)) :
    Moves (P.route ((rawWiring L).many (I := I)) ((rawWiring M).many (I := I))) k
      ((raw L.ports).encoded E) ((raw M.ports).encoded E * V) := by
  have h₁ : Moves (P.route ((rawWiring L).many (I := I)) ((rawWiring M).many (I := I))) k
      (((L.encoded E).submatrix id L.unpack).submatrix (fun x i => (rawWiring L).basis (x i)) id)
      (((M.encoded E * M.readGate L V).submatrix id L.unpack).submatrix
        (fun x i => (rawWiring M).basis (x i)) id) :=
    Moves.route (Moves.rename h L.unpack) (rawWiring L) (rawWiring M)
  have key {Z Z' : Type} [Fintype Z] [Fintype Z'] (N : Layout (fieldPorts p) Z)
      (N' : Layout (fieldPorts p) Z')
      (T : Matrix (Wire N.ports (words (Ports.of I) (fieldPorts p)))
        (Wire N'.ports (fieldPorts p)) ℂ) :
      ((T.submatrix (N.byColumn I).symm N'.unpack.symm).submatrix id N'.unpack).submatrix
        (fun x i => (rawWiring N).basis (x i)) id =
        T.submatrix ((raw N.ports).byColumn I).symm (raw N'.ports).unpack.symm := by
    ext x a
    change T _ (N'.unpack.symm (N'.unpack a)) = T _ a
    rw [N'.unpack.symm_apply_apply]
    refine congrArg (fun y => T y a) (funext fun b => funext fun i => ?_)
    exact congrFun (N.unpack.symm_apply_apply (x i)) b
  rw [Layout.encoded_mul, key M L] at h₁
  rw [Layout.encoded, key L L] at h₁
  have h₂ : (raw M.ports).encoded E * V =
      (cleanBank E M.ports * V).submatrix ((raw M.ports).byColumn I).symm
        (raw L.ports).unpack.symm :=
    Layout.encoded_mul (L := raw L.ports) (M := raw M.ports) E V
  rw [h₂]
  intro n A hn ha
  exact h₁ hn ha

/-! ### Transversal gates -/

/-- A permutation applied in every column, on encoded basis states. -/
theorem transversal_perm {E : Matrix (I → X) J ℂ} (e : I → Equiv.Perm X)
    (g : Equiv.Perm J) (h : ∀ x a, E (fun i => (e i).symm (x i)) a = E x (g a)) :
    Matrix.piKron (fun i => forwardMatrix (e i)) * E = E * forwardMatrix g := by
  ext x a
  rw [perm_pull, post_perm, h]

/-- Phases applied in every column, on encoded basis states. -/
theorem transversal_phase {E : Matrix (I → X) J ℂ} (e : I → X → ℂ) (g : J → ℂ)
    (h : ∀ x a, E x a ≠ 0 → ∏ i, e i (x i) = g a) :
    Matrix.piKron (fun i => Matrix.diagonal (e i)) * E = E * Matrix.diagonal g := by
  have hd : Matrix.piKron (fun i => Matrix.diagonal (e i)) =
      Matrix.diagonal fun x : I → X => ∏ i, e i (x i) := by
    ext x y
    rw [Matrix.piKron_apply, Matrix.diagonal_apply]
    by_cases hx : x = y
    · subst hx
      simp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [ite_eq_right hx]
    exact prod_eq_zero (mem_univ i) (by rw [Matrix.diagonal_apply, ite_eq_right hi])
  ext x a
  rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hx : E x a = 0
  · rw [hx, mul_zero, zero_mul]
  rw [h x a hx, mul_comm]

end

/-! ### One more gate -/

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D : Ports} {G : Alphabet Q} {J X Y : Type}

theorem single_tp (S : Act Q C C) (hS : Sᴴ * S = 1) : (KrausFamily.single S).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hS]

/-- The alphabet with one more gate, a unitary on the letters `C`. -/
def Alphabet.adjoin (G : Alphabet Q) (S : Act Q C C) (hS : Sᴴ * S = 1) : Alphabet Q where
  Symbol := Option G.Symbol
  input g := g.elim C G.input
  output g := g.elim C G.output
  gate
    | none => KrausFamily.single S
    | some g => G.gate g
  complete
    | none => single_tp S hS
    | some g => G.complete g

variable {S : Act Q C C} {hS : Sᴴ * S = 1}

/-- A circuit is also a circuit over an alphabet with one more gate. -/
def Net.adjoin : {A B : Ports} → Net G J A B → Net (G.adjoin S hS) J A B
  | _, _, .gate j g => .gate (G := G.adjoin S hS) j (some g)
  | _, _, .thenDo u v => .thenDo u.adjoin v.adjoin
  | _, _, .both u v => .both u.adjoin v.adjoin
  | _, _, .wires u i o => .wires u.adjoin i o

namespace Net

theorem adjoin_ticks (u : Net G J A B) : (u.adjoin (S := S) (hS := hS)).ticks = u.ticks := by
  induction u <;> simp_all only [adjoin, ticks]

theorem adjoin_timed (u : Net G J A B) :
    (u.adjoin (S := S) (hS := hS)).Timed ↔ u.Timed := by
  induction u <;> simp_all only [adjoin, Timed, adjoin_ticks]

end Net

theorem branch_adjoin : {A B : Ports} → (u : Script G A B) → ∀ {n T},
    Branch (u.adjoin (S := S) (hS := hS)) n T → Branch u n T
  | _, _, .gate _ _, _, _, h => h
  | _, _, .thenDo u v, _, _, h => by
    obtain ⟨a, b, F, R, hn, hu, hv, rfl⟩ := h
    exact ⟨a, b, F, R, hn, branch_adjoin u hu, branch_adjoin v hv, rfl⟩
  | _, _, .both u v, _, _, h => by
    obtain ⟨a, b, F, R, hn, hu, hv, rfl⟩ := h
    exact ⟨a, b, F, R, hn, branch_adjoin u hu, branch_adjoin v hv, rfl⟩
  | _, _, .wires u _ _, _, _, h => by
    obtain ⟨N, hu, rfl⟩ := h
    exact ⟨N, branch_adjoin u hu, rfl⟩

variable {L : Layout Q X} {M : Layout Q Y}

/-- A program is also a program over an alphabet with one more gate. -/
def Program.adjoin (P : Program G L M) : Program (G.adjoin S hS) L M :=
  ⟨P.net.adjoin, P.net.adjoin_timed.mpr P.timed⟩

theorem Program.adjoin_act {P : Program G L M} {n : ℕ} {T : Matrix Y X ℂ}
    (h : (P.adjoin (S := S) (hS := hS)).act n T) : P.act n T := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, branch_adjoin _ ht, rfl⟩

/-- An exact program stays exact over an alphabet with one more gate. -/
theorem Program.Exact.adjoin {P : Program G L M} {V : Matrix Y X ℂ}
    (h : P.Exact V) : (P.adjoin (S := S) (hS := hS)).Exact V :=
  fun _ ht => h _ (Program.adjoin_act ht)

end

end FTQCLean.AharonovBenOr.LevelReduction

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction TwoBlockSumBoundary.PolynomialFrame

theorem Moves.adjoin {p : ℕ} [Fact p.Prime] {I J X Y : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {G : Alphabet (fieldPorts p)}
    {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
    {P : Program G (L.many I) (M.many I)} {k : ℕ} {U : Matrix (I → X) J ℂ}
    {V : Matrix (I → Y) J ℂ} (h : Moves P k U V) {C : Ports} (S : Act (fieldPorts p) C C)
    (hS : Sᴴ * S = 1) : Moves (P.adjoin (S := S) (hS := hS)) k U V :=
  fun _ _ hn ha => h hn (Program.adjoin_act ha)

end FTQCLean.AharonovBenOr.PolynomialMachine
