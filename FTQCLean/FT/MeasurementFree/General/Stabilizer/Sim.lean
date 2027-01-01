/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Len
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Outs
/-!
# The gadgets of a stabilizer code are fault-tolerant (Chapters 12, 13)

Gottesman, Sections 12.2.3, 12.4, 13.3 and 13.4. The gadgets of all elementary locations of a
circuit on the logical qubits of blocks of a stabilizer code of distance at least `2 t + 1`
satisfy the GPP and the GCP (Definitions 10.10, 10.11): on encoded states with errors on at most
`r b` qubits of the block `b`, a run with `s` faults and `∑ b, r b + s ≤ t` gives the encoding of
the ideal result with errors on at most `∑ b, r b + s` qubits of every block. The gadget of a
magic state has this property without fault.

The qubits of a block may be grouped into columns (`cl`), which a fault hits as a whole. The number
of errors is then the number of the columns that contain one, and the distance counts columns.

## Main statements

* `cQ`, `cur`: the configurations of the logical qubits as the logical values of the blocks.
* `prgO`: the logical outcome of the measurement gadget.
* `prg_sim`: the GPP and the GCP of the gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 12.4, 13.3, 13.4, Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire KitCode
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

/-- The equivalence of one label with the only block. -/
def e₁ {B : Type} (a : B) (h : ∀ b, b = a) : Unit ≃ B where
  toFun _ := a
  invFun _ := ()
  left_inv _ := rfl
  right_inv b := (h b).symm

variable {ι κ lam Lb : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype Lb] [DecidableEq Lb] {S : StabCode ι} {F : S.Frame lam κ}
  {z₀ : F.toLogicalFrame.ZeroState} [Fintype κ] [DecidableEq κ] {t : ℕ} {U Uc Cl : Type}
  [Fintype U] [DecidableEq U] [DecidableEq Uc] [DecidableEq Cl] {cl : ι → Cl} {uc : U → Uc} {u₀ : U}
  (eL : Lb ≃ (lam → F2))

/-! ### The logical qubits of the blocks -/

section Labels

variable {N B Q : Type} (e : N ≃ B) (g : Q ≃ B × lam)

/-- The labels of the logical qubits of the blocks `e n`. -/
def eQ : N × lam ≃ Q := (e.prodCongr (Equiv.refl lam)).trans g.symm

/-- **The configuration of the logical qubits** with the logical values `l` of the blocks. -/
def cQ : (B → Lb) ≃ (Q → F2) where
  toFun l q := eL (l (g q).1) (g q).2
  invFun s b := eL.symm fun i => s (g.symm (b, i))
  left_inv l := by simp
  right_inv s := by simp

/-- **Operators on the logical qubits as operators on the logical values of the blocks.** -/
def cur (𝓛 : Set (Matrix (Q → F2) (Q → F2) ℂ)) : Set (Matrix (B → Lb) (B → Lb) ℂ) :=
  (fun L => L.submatrix (cQ eL g) (cQ eL g)) '' 𝓛

variable [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]

variable {eL} in
omit [DecidableEq Lb] in
/-- Operators on the logical qubits of the data and the change of labels. -/
theorem mul_trB_eq {T : Matrix (N × lam → F2) (N × lam → F2) ℂ} {L : Matrix (Q → F2) (Q → F2) ℂ}
    {c : ℂ} (h : T * tr (eQ e g) = c • (tr (eQ e g) * L)) :
    T * trB eL e = c • (trB eL e * L.submatrix (cQ eL g) (cQ eL g)) := by
  have h1 : trB eL e = (tr (eQ e g)).submatrix id (cQ eL g) := by
    ext a l
    refine ite_congr (congrArg (a = ·) (funext fun p => ?_)) (fun _ => rfl) fun _ => rfl
    simp [eQ, cQ]
  have h2 : T * trB eL e = (T * tr (eQ e g)).submatrix id (cQ eL g) := by
    rw [h1]
    rfl
  rw [h2, h, h1, Matrix.submatrix_mul_equiv]
  rfl

end Labels

section Cg

variable {N B Q Bc : Type} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B] [Fintype Q]
  [DecidableEq Q] {eL} {e : N ≃ B} {g : Q ≃ B × lam} {n₀ : N × U} {x₀ : (Fin 2 × N) × ι}
  {n : N × lam}
  {θ : Bc → F2} {s : ℕ} {r' : ℕ → F2} {M : Matrix (B × LA ι U → F2) (B × LA ι U → F2) ℂ} {r : B → ℕ}
  {ρ : B → LR κ ι lam U}

/-- **Rotations and a Pauli operator** on encoded states with errors, followed by locations `P` that
leave the errors as they are. -/
theorem cg_sim_append (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    {Pls : List (List (Option Bc × Pauli (N × lam)))}
    {C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)}
    (hP : ∀ Pl ∈ Pls, enV θ Pl * enV θ Pl = 1) {C₀ : Pauli (N × lam)}
    (hC : ∀ r₁, (Pls = [] → r₁ = 0) → C r₁ θ = C₀) {P : List (MLoc (B × LA ι U) Bc)}
    (hQ : ∀ {l s : ℕ} {r r' : ℕ → F2} {M : Matrix (B × LA ι U → F2) (B × LA ι U → F2) ℂ},
      MRun (Prod.map id (lcl cl uc)) θ l P s r r' M → ∀ {R : ℕ}
        {𝓛 : Set (Matrix (N × lam → F2) (B → Lb) ℂ)} {T : Matrix (B × LA ι U → F2) (B → Lb) ℂ},
        T ∈ DS cl F z₀ (dW (wB e.toEmbedding n₀)) R 𝓛 →
          M * T ∈ DS cl F z₀ (dW (wB e.toEmbedding n₀)) R 𝓛)
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (cg F (wB e.toEmbedding n₀) t x₀ n Pls C ++ P) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) {𝓛 : Set (Matrix (Q → F2) (Q → F2) ℂ)} {c : ℂ}
    {L : Matrix (Q → F2) (Q → F2) ℂ} (hL : L ∈ 𝓛)
    (he : toMatrix C₀ * rotV θ Pls * tr (eQ e g) = c • (tr (eQ e g) * L)) :
    M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s) (cur eL g 𝓛) := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
  rw [Matrix.mul_assoc]
  refine DS_le_outs e n₀ hF hd hs ?_ (ES_mono (by omega) Submodule.subset_span
    (hQ h2 (cg_DS (spaced_wB cl e.toEmbedding n₀ uc) hF hd hP hC h1 (by omega)
      (encCol_mem_DS e n₀ hρ))))
  rintro _ ⟨_, rfl, rfl⟩
  refine ⟨c, _, ⟨L, hL, rfl⟩, ?_⟩
  beta_reduce
  rw [← Matrix.mul_assoc]
  exact mul_trB_eq e g he

/-- **Rotations and a Pauli operator** on encoded states with errors. -/
theorem cg_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    {Pls : List (List (Option Bc × Pauli (N × lam)))}
    {C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)}
    (hP : ∀ Pl ∈ Pls, enV θ Pl * enV θ Pl = 1) {C₀ : Pauli (N × lam)}
    (hC : ∀ r₁, (Pls = [] → r₁ = 0) → C r₁ θ = C₀)
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (cg F (wB e.toEmbedding n₀) t x₀ n Pls C) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) {𝓛 : Set (Matrix (Q → F2) (Q → F2) ℂ)} {c : ℂ}
    {L : Matrix (Q → F2) (Q → F2) ℂ} (hL : L ∈ 𝓛)
    (he : toMatrix C₀ * rotV θ Pls * tr (eQ e g) = c • (tr (eQ e g) * L)) :
    M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s) (cur eL g 𝓛) :=
  cg_sim_append hF hd hP hC (P := []) (fun h _ _ _ hT => by
    cases h
    rwa [Matrix.one_mul]) (by rwa [List.append_nil]) hs hρ hL he

end Cg

section One

variable {B Q Bc : Type} [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q] {eL}
  {g : Q ≃ B × lam} {a : Q} (ha : ∀ b, b = (g a).1) {i₀ : ι} {θ : Bc → F2} {s : ℕ} {r' : ℕ → F2}
  {M : Matrix (B × LA ι U → F2) (B × LA ι U → F2) ℂ} {r : B → ℕ} {ρ : B → LR κ ι lam U}

include ha

omit [Fintype B] [DecidableEq B] in
/-- An operator on one logical qubit and the change of labels. -/
theorem smul_on1_tr (c : ℂ) (U : Matrix F2 F2 ℂ) :
    (c • on1 ((), (g a).2) U) * tr (eQ (e₁ (g a).1 ha) g) =
      c • (tr (eQ (e₁ (g a).1 ha) g) * on1 a U) := by
  have h : eQ (e₁ (g a).1 ha) g ((), (g a).2) = a := g.symm_apply_apply a
  rw [Matrix.smul_mul, on1_mul_tr, h]

/-- **The Hadamard gate.** -/
theorem had_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g (.had a)) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) (b : F2) : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s)
        (cur eL g ((MLoc.had a : MLoc Q Bc).logSet θ b)) := by
  refine cg_sim (e := e₁ (g a).1 ha) (n₀ := ((), u₀)) (C₀ := 1)
    (c := -2 * Complex.I * ((√2 : ℝ) : ℂ))
    (L := on1 a hadM) hF hd ?_ (fun _ _ => rfl) h hs hρ
    ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩ ?_
  · intro Pl hPl
    simp only [hdP, List.mem_cons, List.not_mem_nil, or_false] at hPl
    rcases hPl with rfl | rfl | rfl
    · rw [enV_one, nZ, two_mul_sq (aZ_sq _)]
    · rw [enV_one, nX, two_mul_sq (aX_sq _)]
    · rw [enV_one, nZ, two_mul_sq (aZ_sq _)]
  · rw [map_one, Matrix.one_mul, hdP, rotV_had]
    exact smul_on1_tr ha _ _

/-- **The preparation of `|0⟩`.** -/
theorem prep0_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g (.prep0 a)) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) (b : F2) : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s)
        (cur eL g ((MLoc.prep0 a : MLoc Q Bc).logSet θ b)) := by
  obtain ⟨c, hc⟩ := pz_DS (z₀ := z₀)
    (spaced_wB cl (e₁ (g a).1 ha).toEmbedding ((), u₀) uc) hF hd h hs
    (encCol_mem_DS (eL := eL) (e₁ (g a).1 ha) ((), u₀) hρ)
  refine DS_le_outs (e₁ (g a).1 ha) ((), u₀) hF hd hs ?_ hc
  rintro _ ⟨_, rfl, rfl⟩
  refine ⟨2, _, ⟨_, ⟨0, ⟨rfl, c, rfl⟩, fun h => absurd h Bool.false_ne_true⟩, rfl⟩, ?_⟩
  change toMatrix (pw (aX _) c) * ((1 + sgn c • toMatrix (aZ _)) * trB eL _) = _
  rw [← Matrix.mul_assoc, proj_prep]
  exact mul_trB_eq _ g (smul_on1_tr ha _ _)

variable (F t i₀) in
omit ha in
/-- **The logical outcome** of the gadget of a measurement of the logical qubit `j` of a
block. -/
noncomputable def prgO (j : lam) (r : ℕ → F2) : F2 :=
  mzV F (wB (Function.Embedding.refl Unit) ((), ())) t ((0, ()), i₀) ((), j) Empty 0 r

/-- **The measurement.** -/
theorem meas_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g (.meas a)) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s)
        (cur eL g ((MLoc.meas a : MLoc Q Bc).logSet θ (prgO F t i₀ (g a).2 r'))) := by
  have hc := mz_DS (z₀ := z₀) (spaced_wB cl (e₁ (g a).1 ha).toEmbedding ((), u₀) uc) hF hd h hs
    (encCol_mem_DS (eL := eL) (e₁ (g a).1 ha) ((), u₀) hρ)
  refine DS_le_outs (e₁ (g a).1 ha) ((), u₀) hF hd hs ?_ hc
  rintro _ ⟨_, rfl, rfl⟩
  refine ⟨2, _, ⟨_, ⟨Function.update 0 0 (prgO F t i₀ (g a).2 r'), ⟨_, rfl, rfl⟩, fun _ =>
    Function.update_self _ _ _⟩, rfl⟩, ?_⟩
  have h1 : (1 + sgn (prgO F t i₀ (g a).2 r') • toMatrix (aZ ((), (g a).2))) *
      trB eL (e₁ (g a).1 ha) = (2 : ℂ) • (trB eL (e₁ (g a).1 ha) *
        (on1 a (Matrix.single (prgO F t i₀ (g a).2 r') (prgO F t i₀ (g a).2 r') 1)).submatrix
          (cQ eL g) (cQ eL g)) := by
    rw [proj_meas]
    exact mul_trB_eq _ g (smul_on1_tr ha _ _)
  rw [mzV_indep F _ (wB (Function.Embedding.refl Unit) ((), ())) t _ _ _ _ (Bc' := Empty)]
  exact h1

/-- **Powers of the phase gate** under conditions. -/
theorem ph_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1)) (c : Option Bc) (j : ZMod 4)
    {C : (ℕ → F2) → (Bc → F2) → Pauli (Unit × lam)}
    (hC : ∀ r₁, C r₁ θ = pw (aZ ((), (g a).2)) (ev θ c * phC j))
    (h : MRun (Prod.map id (lcl cl uc)) θ 0
      (cg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) (phP ((), (g a).2) c j) C)
      s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) {𝓛 : Set (Matrix (Q → F2) (Q → F2) ℂ)}
    (hL : on1 a (phaseM (if ev θ c = 1 then j else 0)) ∈ 𝓛) : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s) (cur eL g 𝓛) := by
  set n : Unit × lam := ((), (g a).2) with hn
  have hZ : ∀ v : F2, toMatrix (pw (aZ n) v) = on1 n (pauli1 0 v) := fun v => by
    rcases F2.eq_zero_or_eq_one v with rfl | rfl
    · rw [pw, ite_eq_right zero_ne_one, ← toMatrix_ofZ_single, Pi.single_zero, GenPauli.ofZ_zero]
    · rw [pw, ite_eq_left rfl, toMatrix_aZ]
  have hv : ∀ Pl ∈ phP n c j, enV θ Pl = pw (nZ n) (ev θ c) := by
    intro Pl hPl
    unfold phP at hPl
    split_ifs at hPl
    · rw [List.mem_singleton.1 hPl, enV, enV, one_mul]
    · exact absurd hPl List.not_mem_nil
  have hP : ∀ Pl ∈ phP n c j, enV θ Pl * enV θ Pl = 1 := by
    intro Pl hPl
    rw [hv Pl hPl]
    unfold pw
    split_ifs
    · exact two_mul_sq (aZ_sq _)
    · exact one_mul 1
  have hr : rotV θ (phP n c j) = if j.val % 2 = 1 then
      1 + Complex.I • toMatrix (pw (nZ n) (ev θ c)) else 1 := by
    unfold phP at hv ⊢
    split_ifs with hj
    · rw [rotV, rotV, Matrix.one_mul, hv _ (by simp [hj])]
    · rfl
  have h0 : ∀ U : Matrix F2 F2 ℂ, on1 n (1 + (0 : ℂ) • U) = 1 := fun U => by
    rw [← one_add_smul_on1, zero_smul, add_zero]
  have key : ∃ c' : ℂ, toMatrix (pw (aZ n) (ev θ c * phC j)) * rotV θ (phP n c j) =
      c' • on1 n (phaseM (if ev θ c = 1 then j else 0)) := by
    rcases F2.eq_zero_or_eq_one (ev θ c) with h1 | h1
    · have h2 : phaseM 0 = 1 + (0 : ℂ) • (0 : Matrix F2 F2 ℂ) := by
        ext x y
        rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
          rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [phaseM]
      refine ⟨if j.val % 2 = 1 then 1 + Complex.I else 1, ?_⟩
      rw [hr, h1, zero_mul, ite_eq_right zero_ne_one, h2, h0]
      unfold pw
      rw [ite_eq_right zero_ne_one, ite_eq_right zero_ne_one, map_one, Matrix.one_mul]
      split_ifs
      · rw [add_smul, one_smul]
      · rw [one_smul]
    · obtain ⟨c', -, hc'⟩ := phase_eq j
      refine ⟨c', ?_⟩
      have h2 : rotV θ (phP n c j) =
          on1 n (if j.val % 2 = 1 then 1 + -Complex.I • pauli1 0 1 else 1) := by
        rw [hr, h1, pw, ite_eq_left rfl, nZ, toMatrix_two_mul, smul_neg, ← neg_smul, toMatrix_aZ,
          one_add_smul_on1]
        split_ifs
        · rfl
        · have h3 := h0 0
          rw [zero_smul, add_zero] at h3
          exact h3.symm
      rw [h2, h1, one_mul, ite_eq_left rfl, hZ, WRun.on1_mul, phC, hc', ← smul_on1]
  obtain ⟨c', hc'⟩ := key
  refine cg_sim (e := e₁ (g a).1 ha) (n₀ := ((), u₀)) (c := c') hF hd hP
    (fun r₁ _ => hC r₁) h hs hρ hL ?_
  rw [hc']
  exact smul_on1_tr ha _ _

/-- **The Pauli operators.** -/
theorem pauli_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (f f' : (ℕ → F2) → (Bc → F2) → F2)
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g (.pauli a f f')) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) (b : F2) : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s)
        (cur eL g ((MLoc.pauli a f f').logSet θ b)) := by
  have hw := spaced_wB (ι := ι) cl (e₁ (g a).1 ha).toEmbedding ((), u₀) uc
  refine cg_sim_append (e := e₁ (g a).1 ha) (n₀ := ((), u₀)) (c := 1)
    (L := on1 a (pauli1 (f 0 θ) (f' 0 θ)))
    (C₀ := GenPauli.ofX (Pi.single ((), (g a).2) (f 0 θ)) *
      GenPauli.ofZ (Pi.single ((), (g a).2) (f' 0 θ))) hF hd
    (fun _ h => absurd h List.not_mem_nil) (fun r₁ h => by rw [h rfl])
    (fun h _ _ _ hT => anT_ES hw h hT) h hs hρ
    ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩ ?_
  rw [rotV, Matrix.mul_one, toMatrix_single, ← one_smul ℂ (on1 _ _)]
  exact smul_on1_tr ha _ _

/-- **The preparation of a magic state** without fault. -/
theorem prepT_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g (.prepT a)) 0 0 r' M)
    (hs : ∑ b, r b ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b)) (b : F2) : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b)
        (cur eL g ((MLoc.prepT a : MLoc Q Bc).logSet θ b)) := by
  have h' : MRun (Prod.map id (lcl cl uc)) θ 0
    (mg F (wB (e₁ (g a).1 ha).toEmbedding ((), u₀)) t ((0, ()), i₀) ((), (g a).2) Bc)
    0 0 r' M := h
  have hw := (spaced_wB cl (e₁ (g a).1 ha).toEmbedding ((), u₀) uc)
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h'
  rw [zero_add] at h2
  obtain ⟨r₂, M₃, M₄, h3, h4, rfl⟩ := MRun.append_ideal h2
  have k1 := ec_good hw hF hd h1 (by omega)
    (encCol_mem_DS (z₀ := z₀) (eL := eL) (e₁ (g a).1 ha) ((), u₀) hρ)
  obtain ⟨c, k2⟩ := pz_DS (z₀ := z₀) (R := 0) (s := 0) hw hF hd h3 (Nat.zero_le t) k1
  have k3 := tg_DS hw (b := c) (𝓛 := {trB eL (e₁ (g a).1 ha)}) h4 (ES_mono le_rfl ?_ k2)
  · rw [Matrix.mul_assoc, Matrix.mul_assoc]
    refine DS_le_outs (e₁ (g a).1 ha) ((), u₀) hF hd hs ?_
      (ES_mono (Nat.zero_le (∑ b, r b)) Submodule.subset_span k3)
    rintro _ ⟨_, rfl, rfl⟩
    refine ⟨1, _, ⟨_, ⟨0, ⟨rfl, c, rfl⟩, fun h => absurd h Bool.false_ne_true⟩, rfl⟩, ?_⟩
    change on1 _ (Matrix.ketbra MLoc.tAmp c) * trB eL _ = _
    rw [← one_smul ℂ (on1 _ _)]
    exact mul_trB_eq _ g (smul_on1_tr ha _ _)
  · rintro _ ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩
    have h5 : (2 : ℂ) • (iot x * (on1 ((), (g a).2)
        (Matrix.ketbra (fun y => if y = 0 then 1 else 0) c) * L)) ∈ Submodule.span ℂ
          {K : Matrix ((Fin 2 × Unit) × lam → F2) (B → Lb) ℂ | ∃ x, ∃ L ∈
            (fun L => on1 ((), (g a).2) (Matrix.ketbra (fun y => if y = 0 then 1 else 0) c) * L) ''
              {trB eL (e₁ (g a).1 ha)}, K = iot x * L} :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩)
    refine (congrArg (· ∈ Submodule.span ℂ _) ?_).mpr h5
    change iot x * (toMatrix (pw (aX _) c) * ((1 + sgn c • toMatrix (aZ _)) * L)) = _
    rw [← Matrix.mul_assoc (toMatrix _), proj_prep, Matrix.smul_mul, Matrix.mul_smul]

end One

section Two

variable {B Q Bc : Type} [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q] {eL}
  {g : Q ≃ B × lam} {i₀ : ι} {θ : Bc → F2} {s : ℕ} {r' : ℕ → F2}
  {M : Matrix (B × LA ι U → F2) (B × LA ι U → F2) ℂ} {r : B → ℕ} {ρ : B → LR κ ι lam U}

/-- **The `CNOT` gate** between two logical qubits of the blocks `e n`. -/
theorem cnot_sim_aux {N : Type} [Fintype N] [DecidableEq N] {e : N ≃ B} {n₀ : N × U}
    {x₀ : (Fin 2 × N) × ι} {n m : N × lam} (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (hnm : n ≠ m)
    (h : MRun (Prod.map id (lcl cl uc)) θ 0
      (cg F (wB e.toEmbedding n₀) t x₀ n (cnP Bc n m) fun _ _ => 1)
      s 0 r' M) (hs : ∑ b, r b + s ≤ t) (hρ : ∀ b, lpass cl F (r b) (ρ b)) (b : F2) :
    M * encCol (lay cl F z₀ eL) ρ ∈ outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s)
      (cur eL g ((MLoc.cnot (eQ e g n) (eQ e g m) : MLoc Q Bc).logSet θ b)) := by
  refine cg_sim (C₀ := 1) (c := 2 * (1 + Complex.I))
    (L := DepthOne.permM (F2.cnotMap (eQ e g n) (eQ e g m))) hF hd ?_ (fun _ _ => rfl) h hs hρ
    ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩ ?_
  · intro Pl hPl
    simp only [cnP, List.mem_cons, List.not_mem_nil, or_false] at hPl
    rcases hPl with rfl | rfl | rfl
    · rw [enV_one, two_mul_sq (zx_sq hnm)]
    · rw [enV_one, aX_sq]
    · rw [enV_one, aZ_sq]
  · rw [map_one, Matrix.one_mul, cnP, rotV_cnot θ hnm, Matrix.smul_mul, cnot_mul_tr]

/-- **The `CNOT` gate** on two blocks, or on two logical qubits of one block. -/
theorem cnot_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1)) {a₁ a₂ : Q} (h₁ : a₁ ≠ a₂)
    (hu : ∀ b, b = (g a₁).1 ∨ b = (g a₂).1)
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g (.cnot a₁ a₂)) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t) (hρ : ∀ b, lpass cl F (r b) (ρ b)) (b : F2) :
    M * encCol (lay cl F z₀ eL) ρ ∈ outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s)
      (cur eL g ((MLoc.cnot a₁ a₂ : MLoc Q Bc).logSet θ b)) := by
  rw [prg] at h
  by_cases h2 : (g a₁).1 = (g a₂).1
  · have h3 : (g a₁).2 ≠ (g a₂).2 := fun h3 => h₁ (g.injective (Prod.ext h2 h3))
    rw [dite_eq_left h2, ite_eq_right h3] at h
    have ha : ∀ b, b = (g a₁).1 := fun b => (hu b).elim id fun h => h.trans h2.symm
    have h4 := cnot_sim_aux (z₀ := z₀) (eL := eL) (g := g) (e := e₁ (g a₁).1 ha) (n₀ := ((), u₀))
      hF hd (fun h' => h3 (congrArg (Prod.snd : Unit × lam → lam) h')) h hs hρ b
    have h5 : eQ (e₁ (g a₁).1 ha) g ((), (g a₁).2) = a₁ := g.symm_apply_apply a₁
    have h6 : eQ (e₁ (g a₁).1 ha) g ((), (g a₂).2) = a₂ :=
      g.symm_apply_eq.2 (Prod.ext h2 rfl)
    rwa [h5, h6] at h4
  · rw [dite_eq_right h2] at h
    have hb : Function.Bijective (e₂ h2) := ⟨(e₂ h2).injective, fun b => by
      rcases hu b with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩⟩
    have h4 := cnot_sim_aux (z₀ := z₀) (eL := eL) (g := g) (e := Equiv.ofBijective _ hb)
      (n₀ := (0, u₀)) hF hd (fun h => zero_ne_one (congrArg Prod.fst h)) h hs hρ b
    have h5 : eQ (Equiv.ofBijective _ hb) g (0, (g a₁).2) = a₁ := g.symm_apply_apply a₁
    have h6 : eQ (Equiv.ofBijective _ hb) g (1, (g a₂).2) = a₂ := g.symm_apply_apply a₂
    rwa [h5, h6] at h4

/-- **The gadgets of a stabilizer code satisfy the GPP and the GCP** (Gottesman,
Definitions 10.10, 10.11; Sections 12.2.3, 13.3, 13.4), for wires held by the registers `lcl cl uc`
and the weight in the columns `cl`: the location `k` acts on logical qubits of
all blocks, and `v` is the logical outcome of the gadget if `k` is a measurement. -/
theorem prg_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1)) (k : MLoc Q Bc) (hk : k.Ok)
    (hi : ∀ b, k ≠ .idle b) (hw : ∀ b, ∃ q ∈ k.wires, (g q).1 = b)
    (hT : (∃ b, k = .prepT b) → s = 0) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass cl F (r b) (ρ b))
    (h : MRun (Prod.map id (lcl cl uc)) θ 0 (prg F t i₀ u₀ g k) s 0 r' M) {v : F2}
    (hv : ∀ a, k = .meas a → v = prgO F t i₀ (g a).2 r') : M * encCol (lay cl F z₀ eL) ρ ∈
      outs (lay cl F z₀ eL) (lpass cl F) (fun _ => ∑ b, r b + s) (cur eL g (k.logSet θ v)) := by
  have h1 : ∀ a : Q, (∀ b, ∃ q ∈ ({a} : Finset Q), (g q).1 = b) → ∀ b, b = (g a).1 :=
    fun a h b => by
      obtain ⟨q, hq, rfl⟩ := h b
      rw [mem_singleton.1 hq]
  cases k with
  | idle a => exact absurd rfl (hi a)
  | cnot a₁ a₂ =>
    refine cnot_sim hF hd hk (fun b => ?_) h hs hρ _
    obtain ⟨q, hq, rfl⟩ := hw b
    have hq' : q ∈ ({a₁, a₂} : Finset Q) := hq
    rcases mem_insert.1 hq' with rfl | hq'
    · exact .inl rfl
    · exact .inr (by rw [mem_singleton.1 hq'])
  | had a => exact had_sim (h1 a hw) hF hd h hs hρ _
  | prep0 a => exact prep0_sim (h1 a hw) hF hd h hs hρ _
  | prepT a =>
    obtain rfl := hT ⟨a, rfl⟩
    exact prepT_sim (h1 a hw) hF hd h hs hρ _
  | phase a j =>
    exact ph_sim (h1 a hw) hF hd none j (fun _ => by rw [ev, Option.elim_none, one_mul]) h hs hρ
      ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩
  | cphase c a j =>
    exact ph_sim (h1 a hw) hF hd (some c) j (fun _ => rfl) h hs hρ
      ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩
  | meas a =>
    rw [hv a rfl]
    exact meas_sim (h1 a hw) hF hd h hs hρ
  | pauli a f f' => exact pauli_sim (h1 a hw) hF hd f f' h hs hρ _

end Two

end StabKit

end HilbertMB
