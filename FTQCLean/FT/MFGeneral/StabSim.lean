/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabLen
import FTQCLean.FT.MFGeneral.StabOuts
/-!
# The gadgets of a stabilizer code are fault-tolerant (Chapters 12, 13)

Gottesman, Sections 12.2.3, 12.4, 13.3 and 13.4. The gadgets of all elementary locations of a
circuit for a stabilizer code with one logical qubit and distance at least `2 t + 1` satisfy the
GPP and the GCP (Definitions 10.10, 10.11): on encoded states with errors on at most `r b` qubits
of the block `b`, a run with `s` faults and `∑ b, r b + s ≤ t` gives the encoding of the ideal
result with errors on at most `∑ b, r b + s` qubits of every block. The gadget of a magic state
has this property without fault.

## Main statements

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

/-- The equivalence of one label with the only logical qubit. -/
def e₁ {B : Type} (a : B) (h : ∀ b, b = a) : Unit ≃ B where
  toFun _ := a
  invFun _ := ()
  left_inv _ := rfl
  right_inv b := (h b).symm

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {F : S.Frame Unit κ}
  {z₀ : F.toLogicalFrame.ZeroState} [Fintype κ] [DecidableEq κ] {t : ℕ}

section Cg

variable {N B Bc : Type} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B] {e : N ≃ B}
  {n₀ : N} {x₀ : (Fin 2 × N) × ι} {n : N} {θ : Bc → F2} {s : ℕ} {r' : ℕ → F2}
  {M : Matrix (B × LA ι → F2) (B × LA ι → F2) ℂ} {r : B → ℕ} {ρ : B → LR κ ι}

/-- **Rotations and a Pauli operator** on encoded states with errors. -/
theorem cg_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    {Pls : List (List (Option Bc × Pauli N))} {C : (ℕ → F2) → (Bc → F2) → Pauli N}
    (hP : ∀ Pl ∈ Pls, enV θ Pl * enV θ Pl = 1) {C₀ : Pauli N}
    (hC : ∀ r₁, (Pls = [] → r₁ = 0) → C r₁ θ = C₀)
    (h : MRun θ 0 (cg F (wB e.toEmbedding n₀) t x₀ n Pls C) s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) {𝓛 : Set (Matrix (B → F2) (B → F2) ℂ)} {c : ℂ}
    {L : Matrix (B → F2) (B → F2) ℂ} (hL : L ∈ 𝓛)
    (he : toMatrix C₀ * (rotV θ Pls * tr e) = c • (tr e * L)) :
    M * encCol (lay F z₀) ρ ∈ outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s) 𝓛 := by
  refine DS_le_outs e n₀ hF hd hs ?_ (cg_DS hF hd hP hC h hs (encCol_mem_DS e n₀ hρ))
  rintro _ ⟨_, rfl, rfl⟩
  exact ⟨c, L, hL, he⟩

end Cg

section One

variable {B Bc : Type} [Fintype B] [DecidableEq B] {a : B} (ha : ∀ b, b = a) {i₀ : ι}
  {θ : Bc → F2} {s : ℕ} {r' : ℕ → F2}
  {M : Matrix (B × LA ι → F2) (B × LA ι → F2) ℂ} {r : B → ℕ} {ρ : B → LR κ ι}

include ha

/-- **The Hadamard gate.** -/
theorem had_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (h : MRun θ 0 (prg F t i₀ (.had a)) s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) (b : F2) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s) ((MLoc.had a : MLoc B Bc).logSet θ b) := by
  refine cg_sim (e := e₁ a ha) (n₀ := ()) (C₀ := 1) (c := -2 * Complex.I * ((√2 : ℝ) : ℂ))
    (L := on1 a hadM) hF hd ?_ (fun _ _ => rfl) h hs hρ
    ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩ ?_
  · intro Pl hPl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPl
    rcases hPl with rfl | rfl | rfl
    · rw [enV_one, nZ, two_mul_sq (aZ_sq _)]
    · rw [enV_one, nX, two_mul_sq (aX_sq _)]
    · rw [enV_one, nZ, two_mul_sq (aZ_sq _)]
  · rw [map_one, Matrix.one_mul, rotV_had, Matrix.smul_mul, on1_mul_tr]
    rfl

/-- **The preparation of `|0⟩`.** -/
theorem prep0_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (h : MRun θ 0 (prg F t i₀ (.prep0 a)) s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) (b : F2) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s)
        ((MLoc.prep0 a : MLoc B Bc).logSet θ b) := by
  obtain ⟨c, hc⟩ := pz_DS (z₀ := z₀) hF hd (w := wB (e₁ a ha).toEmbedding ()) h hs
    (encCol_mem_DS (e₁ a ha) () hρ)
  refine DS_le_outs (e₁ a ha) () hF hd hs ?_ hc
  rintro _ ⟨_, rfl, rfl⟩
  refine ⟨2, _, ⟨0, ⟨rfl, c, rfl⟩, fun h => absurd h Bool.false_ne_true⟩, ?_⟩
  change toMatrix (pw (aX ()) c) * ((1 + sgn c • toMatrix (aZ ())) * tr (e₁ a ha)) = _
  rw [← Matrix.mul_assoc, proj_prep, Matrix.smul_mul, on1_mul_tr]
  rfl

variable (F t i₀) in
omit ha in
/-- **The logical outcome** of the gadget of a measurement. -/
noncomputable def prgO (r : ℕ → F2) : F2 :=
  mzV F (wB (Function.Embedding.refl Unit) ()) t ((0, ()), i₀) () Empty 0 r

/-- **The measurement.** -/
theorem meas_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (h : MRun θ 0 (prg F t i₀ (.meas a)) s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s)
        ((MLoc.meas a : MLoc B Bc).logSet θ (prgO F t i₀ r')) := by
  have hc := mz_DS (z₀ := z₀) hF hd (w := wB (e₁ a ha).toEmbedding ()) h hs
    (encCol_mem_DS (e₁ a ha) () hρ)
  refine DS_le_outs (e₁ a ha) () hF hd hs ?_ hc
  rintro _ ⟨_, rfl, rfl⟩
  refine ⟨2, _, ⟨Function.update 0 0 (prgO F t i₀ r'), ⟨_, rfl, rfl⟩, fun _ =>
    Function.update_self _ _ _⟩, ?_⟩
  have h1 : (1 + sgn (prgO F t i₀ r') • toMatrix (aZ ())) * tr (e₁ a ha) =
      (2 : ℂ) • (tr (e₁ a ha) * on1 a (Matrix.single (prgO F t i₀ r') (prgO F t i₀ r') 1)) := by
    rw [proj_meas, Matrix.smul_mul, on1_mul_tr]
    rfl
  rw [mzV_indep F _ (wB (Function.Embedding.refl Unit) ()) t _ _ _ _ (Bc' := Empty)]
  exact h1

/-- **Powers of the phase gate** under conditions. -/
theorem ph_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (c : Option Bc) (j : ZMod 4)
    {C : (ℕ → F2) → (Bc → F2) → Pauli Unit} (hC : ∀ r₁, C r₁ θ = pw (aZ ()) (ev θ c * phC j))
    (h : MRun θ 0 (cg F (w₁ a) t ((0, ()), i₀) () (phP c j) C) s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) {𝓛 : Set (Matrix (B → F2) (B → F2) ℂ)}
    (hL : on1 a (phaseM (if ev θ c = 1 then j else 0)) ∈ 𝓛) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s) 𝓛 := by
  have hZ : ∀ v : F2, toMatrix (pw (aZ ()) v) = on1 () (pauli1 0 v) := fun v => by
    rcases F2.eq_zero_or_eq_one v with rfl | rfl
    · rw [pw, ite_eq_right zero_ne_one, ← toMatrix_ofZ_single, Pi.single_zero, GenPauli.ofZ_zero]
    · rw [pw, ite_eq_left rfl, toMatrix_aZ]
  have hv : ∀ Pl ∈ phP c j, enV θ Pl = pw (nZ ()) (ev θ c) := by
    intro Pl hPl
    unfold phP at hPl
    split_ifs at hPl
    · rw [List.mem_singleton.1 hPl, enV, enV, one_mul]
    · exact absurd hPl List.not_mem_nil
  have hP : ∀ Pl ∈ phP c j, enV θ Pl * enV θ Pl = 1 := by
    intro Pl hPl
    rw [hv Pl hPl]
    unfold pw
    split_ifs
    · exact two_mul_sq (aZ_sq _)
    · exact one_mul 1
  have hr : rotV θ (phP c j) = if j.val % 2 = 1 then
      1 + Complex.I • toMatrix (pw (nZ ()) (ev θ c)) else 1 := by
    unfold phP at hv ⊢
    split_ifs with hj
    · rw [rotV, rotV, Matrix.one_mul, hv _ (by simp [hj])]
    · rfl
  rcases F2.eq_zero_or_eq_one (ev θ c) with h0 | h0
  · have h1 : toMatrix (pw (aZ ()) (ev θ c * phC j)) * (rotV θ (phP c j) * tr (e₁ a ha)) =
        (if j.val % 2 = 1 then 1 + Complex.I else 1 : ℂ) • (tr (e₁ a ha) *
          on1 a (phaseM (if ev θ c = 1 then j else 0))) := by
      have h2 : on1 a (phaseM 0) = (1 : Matrix (B → F2) (B → F2) ℂ) := by
        have h3 : phaseM 0 = 1 + (0 : ℂ) • (0 : Matrix F2 F2 ℂ) := by
          ext x y
          rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
            rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [phaseM]
        rw [h3, ← one_add_smul_on1, zero_smul, add_zero]
      rw [hr, h0, zero_mul, ite_eq_right zero_ne_one, h2, Matrix.mul_one]
      unfold pw
      rw [ite_eq_right zero_ne_one, ite_eq_right zero_ne_one, map_one, Matrix.one_mul]
      split_ifs
      · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_smul, one_smul]
      · rw [Matrix.one_mul, one_smul]
    exact cg_sim (e := e₁ a ha) (n₀ := ()) hF hd hP (fun r₁ _ => hC r₁) h hs hρ hL h1
  · obtain ⟨c', -, hc'⟩ := phase_eq j
    have h1 : toMatrix (pw (aZ ()) (ev θ c * phC j)) * (rotV θ (phP c j) * tr (e₁ a ha)) =
        c' • (tr (e₁ a ha) * on1 a (phaseM (if ev θ c = 1 then j else 0))) := by
      have h2 : rotV θ (phP c j) =
          on1 () (if j.val % 2 = 1 then 1 + -Complex.I • pauli1 0 1 else 1) := by
        rw [hr, h0, pw, ite_eq_left rfl, nZ, toMatrix_two_mul, smul_neg, ← neg_smul, toMatrix_aZ,
          one_add_smul_on1]
        split_ifs
        · rfl
        · have h3 := one_add_smul_on1 () (0 : ℂ) (0 : Matrix F2 F2 ℂ)
          rwa [zero_smul, zero_smul, add_zero, add_zero] at h3
      rw [h2, h0, one_mul, ite_eq_left rfl, hZ, ← Matrix.mul_assoc, WRun.on1_mul, phC, hc',
        ← smul_on1, Matrix.smul_mul, on1_mul_tr]
      rfl
    exact cg_sim (e := e₁ a ha) (n₀ := ()) hF hd hP (fun r₁ _ => hC r₁) h hs hρ hL h1

/-- **The Pauli operators.** -/
theorem pauli_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (f g : (ℕ → F2) → (Bc → F2) → F2)
    (h : MRun θ 0 (prg F t i₀ (.pauli a f g)) s 0 r' M) (hs : ∑ b, r b + s ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) (b : F2) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s) ((MLoc.pauli a f g).logSet θ b) := by
  refine cg_sim (e := e₁ a ha) (n₀ := ()) (c := 1) (L := on1 a (pauli1 (f 0 θ) (g 0 θ)))
    (C₀ := GenPauli.ofX (Pi.single () (f 0 θ)) * GenPauli.ofZ (Pi.single () (g 0 θ))) hF hd
    (fun _ h => absurd h List.not_mem_nil) (fun r₁ h => by rw [h rfl]) h hs hρ
    ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩ ?_
  rw [rotV, Matrix.one_mul, toMatrix_single, on1_mul_tr, one_smul]
  rfl

/-- **The preparation of a magic state** without fault. -/
theorem prepT_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (h : MRun θ 0 (prg F t i₀ (.prepT a)) 0 0 r' M) (hs : ∑ b, r b ≤ t)
    (hρ : ∀ b, lpass F (r b) (ρ b)) (b : F2) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b) ((MLoc.prepT a : MLoc B Bc).logSet θ b) := by
  have h' : MRun θ 0 (mg F (wB (e₁ a ha).toEmbedding ()) t ((0, ()), i₀) () Bc) 0 0 r' M := h
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h'
  rw [zero_add] at h2
  obtain ⟨r₂, M₃, M₄, h3, h4, rfl⟩ := MRun.append_ideal h2
  have k1 := ec_good hF hd h1 (by omega) (encCol_mem_DS (z₀ := z₀) (e₁ a ha) () hρ)
  obtain ⟨c, k2⟩ := pz_DS (z₀ := z₀) (R := 0) (s := 0) hF hd h3 (Nat.zero_le t) k1
  have k3 := tg_DS (b := c) (𝓛 := {tr (e₁ a ha)}) h4 (ES_mono le_rfl ?_ k2)
  · rw [Matrix.mul_assoc, Matrix.mul_assoc]
    refine DS_le_outs (e₁ a ha) () hF hd hs ?_
      (ES_mono (Nat.zero_le (∑ b, r b)) Submodule.subset_span k3)
    rintro _ ⟨_, rfl, rfl⟩
    refine ⟨1, _, ⟨0, ⟨rfl, c, rfl⟩, fun h => absurd h Bool.false_ne_true⟩, ?_⟩
    change on1 () (MLoc.ketbra MLoc.tAmp c) * tr (e₁ a ha) = _
    rw [on1_mul_tr, one_smul]
    rfl
  · rintro _ ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩
    have h5 : (2 : ℂ) • (iot x * (on1 () (MLoc.ketbra (fun y => if y = 0 then 1 else 0) c) *
        L)) ∈ Submodule.span ℂ {K : Matrix (Fin 2 × Unit → F2) (B → F2) ℂ | ∃ x, ∃ L ∈
          (fun L => on1 () (MLoc.ketbra (fun y => if y = 0 then 1 else 0) c) * L) ''
            {tr (e₁ a ha)}, K = iot x * L} :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩)
    refine (congrArg (· ∈ Submodule.span ℂ _) ?_).mpr h5
    change iot x * (toMatrix (pw (aX ()) c) * ((1 + sgn c • toMatrix (aZ ())) * L)) = _
    rw [← Matrix.mul_assoc (toMatrix _), proj_prep, Matrix.smul_mul, Matrix.mul_smul]

end One

section Two

variable {B Bc : Type} [Fintype B] [DecidableEq B] {i₀ : ι} {θ : Bc → F2} {s : ℕ} {r' : ℕ → F2}
  {M : Matrix (B × LA ι → F2) (B × LA ι → F2) ℂ} {r : B → ℕ} {ρ : B → LR κ ι}

/-- **The `CNOT` gate.** -/
theorem cnot_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) {a₁ a₂ : B} (h₁ : a₁ ≠ a₂)
    (hu : ∀ b, b = a₁ ∨ b = a₂) (h : MRun θ 0 (prg F t i₀ (.cnot a₁ a₂)) s 0 r' M)
    (hs : ∑ b, r b + s ≤ t) (hρ : ∀ b, lpass F (r b) (ρ b)) (b : F2) :
    M * encCol (lay F z₀) ρ ∈ outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s)
      ((MLoc.cnot a₁ a₂ : MLoc B Bc).logSet θ b) := by
  rw [prg, dite_eq_right h₁] at h
  have hb : Function.Bijective (e₂ h₁) := ⟨(e₂ h₁).injective, fun b => by
    rcases hu b with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩⟩
  refine cg_sim (e := Equiv.ofBijective _ hb) (n₀ := 0) (C₀ := 1) (c := 2 * (1 + Complex.I))
    (L := DepthOne.permM (cnotMap a₁ a₂)) hF hd ?_ (fun _ _ => rfl) h hs hρ
    ⟨0, ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩ ?_
  · intro Pl hPl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPl
    rcases hPl with rfl | rfl | rfl
    · rw [enV_one, two_mul_sq (zx_sq zero_ne_one)]
    · rw [enV_one, aX_sq]
    · rw [enV_one, aZ_sq]
  · rw [map_one, Matrix.one_mul, rotV_cnot θ zero_ne_one, Matrix.smul_mul, cnot_mul_tr]
    rfl

/-- **The gadgets of a stabilizer code satisfy the GPP and the GCP** (Gottesman,
Definitions 10.10, 10.11; Sections 12.2.3, 13.3, 13.4). -/
theorem prg_sim (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (k : MLoc B Bc) (hk : k.Ok)
    (hi : ∀ b, k ≠ .idle b) (hw : k.wires = univ) (hT : (∃ b, k = .prepT b) → s = 0)
    (hs : ∑ b, r b + s ≤ t) (hρ : ∀ b, lpass F (r b) (ρ b))
    (h : MRun θ 0 (prg F t i₀ k) s 0 r' M) : M * encCol (lay F z₀) ρ ∈
      outs (lay F z₀) (lpass F) (fun _ => ∑ b, r b + s) (k.logSet θ (prgO F t i₀ r')) := by
  have h1 : ∀ a : B, ({a} : Finset B) = univ → ∀ b, b = a := fun a h b =>
    mem_singleton.1 (h ▸ mem_univ b)
  cases k with
  | idle a => exact absurd rfl (hi a)
  | cnot a₁ a₂ =>
    refine cnot_sim hF hd hk (fun b => ?_) h hs hρ _
    have hb : ({a₁, a₂} : Finset B) = univ := hw
    simpa using hb.symm.le (mem_univ b)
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
  | meas a => exact meas_sim (h1 a hw) hF hd h hs hρ
  | pauli a f g => exact pauli_sim (h1 a hw) hF hd f g h hs hρ _

end Two

end StabKit

end HilbertMB
