/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTErrorCorrection

/-!
# Postselected preparations and repeat until success

A verified preparation (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§7) is a preparation gadget with an *acceptance predicate* on its branches: the block is
discarded when the verification finds a nontrivial outcome. Its fault-tolerance properties hold
only on the accepted branches:

* `PauliFrame.PrepGadget.IsPPPPost`, `PauliFrame.PrepGadget.IsPCPPost`: PPP and PCP restricted to
  accepted branches (with `s ≤ t` faults, an accepted output passes the `s`-filter and decodes to
  the target);
* `PauliFrame.PrepGadget.restrict`: the gadget on the accepted branches, for which these are the
  plain PPP and PCP (`isPPPPost_iff_restrict`, `isPCPPost_iff_restrict`).

The postselection is used by repeat until success, in the form of Gottesman, Section 14.5.2:
make `m + 1` attempts in a fixed order, use the first accepted one, and if all are rejected use
the last one anyway (`PauliFrame.PrepGadget.attempts`). If an attempt without faults is always
accepted, every rejected attempt carries a fault; so with at most `t` faults in total and
`m + 1 ≥ t + 1` attempts some attempt is accepted, and the selected one has at most `t` faults.
Hence the gadget of the attempts satisfies the *unconditional* PPP and PCP
(`isPPP_attempts`, `isPCP_attempts`: "`t + 1` attempts to create the ancilla are sufficient",
Gottesman, p. 259), and Steane error correction with such ancillas is fault tolerant
(`steaneEC_attempts_isFTEC`). The selection also certifies that the attempts before the
selected one were rejected (`not_acc_of_lt_select`), which is what the malignant-set count of
Gottesman, eq. (14.33), uses (`FTQCLean.FT.Tower.Post.Attempts`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2 (eq. (14.33)), Definitions 10.12–10.14, Theorem 12.5; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 (verified ancillas, "many encoding and verification circuits are executed
in parallel").
-/

open Finset

namespace PauliFrame

variable {ι Φ : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

namespace PrepGadget

/-! ### Postselected PPP and PCP -/

/-- **Postselected PPP** (Gottesman, Definition 10.13 with Section 13.1): with `s ≤ t` faults, an
accepted output passes the `s`-filter. -/
def IsPPPPost (G : PrepGadget ι Φ) (acc : Φ → Prop) (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    Prop :=
  ∀ φ, acc φ → G.faults φ ≤ t → PassesFilter V (G.faults φ) (G.out φ)

/-- **Postselected PCP** (Gottesman, Definition 10.14 with Section 13.1): with `s ≤ t` faults, an
accepted output decodes to the target. -/
def IsPCPPost (G : PrepGadget ι Φ) (acc : Φ → Prop) (T : Submodule F2 (Symp ι F2)) (t : ℕ) :
    Prop :=
  ∀ φ, acc φ → G.faults φ ≤ t → Decodes T t (G.out φ) 0

/-- The gadget on its accepted branches (Gottesman, Section 13.1: the preparation conditioned on
passing the verification). -/
def restrict (G : PrepGadget ι Φ) (acc : Φ → Prop) : PrepGadget ι {φ // acc φ} where
  out φ := G.out φ.val
  faults φ := G.faults φ.val

/-- Postselected PPP is PPP of the gadget on the accepted branches. -/
theorem isPPPPost_iff_restrict (G : PrepGadget ι Φ) (acc : Φ → Prop) (t : ℕ) :
    G.IsPPPPost acc V t ↔ (G.restrict acc).IsPPP V t :=
  ⟨fun h φ hφ => h φ.val φ.property hφ, fun h φ ha hφ => h ⟨φ, ha⟩ hφ⟩

/-- Postselected PCP is PCP of the gadget on the accepted branches. -/
theorem isPCPPost_iff_restrict (G : PrepGadget ι Φ) (acc : Φ → Prop)
    (T : Submodule F2 (Symp ι F2)) (t : ℕ) :
    G.IsPCPPost acc T t ↔ (G.restrict acc).IsPCP T t :=
  ⟨fun h φ hφ => h φ.val φ.property hφ, fun h φ ha hφ => h ⟨φ, ha⟩ hφ⟩

/-- An unconditional PPP is a postselected PPP for every acceptance predicate (the case of a
preparation that is never rejected). -/
theorem IsPPP.isPPPPost {G : PrepGadget ι Φ} {t : ℕ} (h : G.IsPPP V t) (acc : Φ → Prop) :
    G.IsPPPPost acc V t :=
  fun φ _ hφ => h φ hφ

/-- An unconditional PCP is a postselected PCP for every acceptance predicate. -/
theorem IsPCP.isPCPPost {G : PrepGadget ι Φ} {T : Submodule F2 (Symp ι F2)} {t : ℕ}
    (h : G.IsPCP T t) (acc : Φ → Prop) : G.IsPCPPost acc T t :=
  fun φ _ hφ => h φ hφ

/-- If every branch with at most `t` faults is accepted, the postselected PPP is the
unconditional one. -/
theorem IsPPPPost.isPPP {G : PrepGadget ι Φ} {acc : Φ → Prop} {t : ℕ} (h : G.IsPPPPost acc V t)
    (hacc : ∀ φ, G.faults φ ≤ t → acc φ) : G.IsPPP V t :=
  fun φ hφ => h φ (hacc φ hφ) hφ

/-- If every branch with at most `t` faults is accepted, the postselected PCP is the
unconditional one. -/
theorem IsPCPPost.isPCP {G : PrepGadget ι Φ} {acc : Φ → Prop} {T : Submodule F2 (Symp ι F2)}
    {t : ℕ} (h : G.IsPCPPost acc T t) (hacc : ∀ φ, G.faults φ ≤ t → acc φ) : G.IsPCP T t :=
  fun φ hφ => h φ (hacc φ hφ) hφ

/-! ### Repeat until success -/

variable {m : ℕ} (acc : Φ → Prop) [DecidablePred acc]

/-- **The selected attempt** (Gottesman, Section 14.5.2): the first accepted attempt among
`m + 1` ordered attempts, or the last one if all are rejected. -/
def select (φ : Fin (m + 1) → Φ) : Fin (m + 1) :=
  if h : ({i | acc (φ i)} : Finset (Fin (m + 1))).Nonempty then
    ({i | acc (φ i)} : Finset (Fin (m + 1))).min' h
  else Fin.last m

/-- The attempts before the selected one are rejected. -/
theorem not_acc_of_lt_select (φ : Fin (m + 1) → Φ) {i : Fin (m + 1)} (hi : i < select acc φ) :
    ¬ acc (φ i) := by
  intro ha
  unfold select at hi
  have hne : ({i | acc (φ i)} : Finset (Fin (m + 1))).Nonempty := ⟨i, by simpa using ha⟩
  simp only [hne, ↓reduceDIte] at hi
  exact absurd (min'_le _ i (by simpa using ha)) (not_le.2 hi)

/-- The selected attempt is accepted, unless every attempt is rejected. -/
theorem acc_select_or (φ : Fin (m + 1) → Φ) : acc (φ (select acc φ)) ∨ ∀ i, ¬ acc (φ i) := by
  unfold select
  split_ifs with h
  · left
    simpa using min'_mem _ h
  · right
    intro i hi
    exact h ⟨i, by simpa using hi⟩

/-- **The gadget of `m + 1` attempts with selection** (Gottesman, Section 14.5.2): a branch is a
branch of every attempt; the output is that of the selected attempt; all the faults of all the
attempts count. -/
def attempts (G : PrepGadget ι Φ) (m : ℕ) : PrepGadget ι (Fin (m + 1) → Φ) where
  out φ := G.out (φ (select acc φ))
  faults φ := ∑ i, G.faults (φ i)

/-- With at most `m` faults in total and an attempt without faults always accepted, the selected
attempt is accepted. -/
theorem acc_select_of_faults_le {G : PrepGadget ι Φ} (hrej : ∀ φ, ¬ acc φ → 1 ≤ G.faults φ)
    (φ : Fin (m + 1) → Φ) (hφ : (G.attempts acc m).faults φ ≤ m) : acc (φ (select acc φ)) := by
  rcases acc_select_or acc φ with h | h
  · exact h
  · exfalso
    have : ∑ _i : Fin (m + 1), 1 ≤ ∑ i, G.faults (φ i) := sum_le_sum fun i _ => hrej _ (h i)
    change ∑ i, G.faults (φ i) ≤ m at hφ
    simp at this
    omega

/-- The selected attempt has at most the faults of all attempts. -/
theorem faults_select_le (G : PrepGadget ι Φ) (φ : Fin (m + 1) → Φ) :
    G.faults (φ (select acc φ)) ≤ (G.attempts acc m).faults φ :=
  single_le_sum (f := fun i => G.faults (φ i)) (fun _ _ => Nat.zero_le _) (mem_univ _)

/-- **`t + 1` attempts suffice for PPP** (Gottesman, Section 14.5.2, p. 259): if an attempt without
faults is accepted and the attempt satisfies the postselected PPP for `t` errors, the gadget of
`m + 1 ≥ t + 1` attempts with selection satisfies PPP for `t` errors, without conditioning. -/
theorem isPPP_attempts {G : PrepGadget ι Φ} {t : ℕ} (hrej : ∀ φ, ¬ acc φ → 1 ≤ G.faults φ)
    (hP : G.IsPPPPost acc V t) (htm : t ≤ m) : (G.attempts acc m).IsPPP V t := by
  intro φ hφ
  have hs := faults_select_le acc G φ
  exact (hP _ (acc_select_of_faults_le acc hrej φ (hφ.trans htm)) (hs.trans hφ)).mono hs

/-- **`t + 1` attempts suffice for PCP** (Gottesman, Section 14.5.2, p. 259): the gadget of
`m + 1 ≥ t + 1` attempts with selection satisfies PCP for `t` errors without conditioning. -/
theorem isPCP_attempts {G : PrepGadget ι Φ} {T : Submodule F2 (Symp ι F2)} {t : ℕ}
    (hrej : ∀ φ, ¬ acc φ → 1 ≤ G.faults φ) (hC : G.IsPCPPost acc T t) (htm : t ≤ m) :
    (G.attempts acc m).IsPCP T t := by
  intro φ hφ
  exact hC _ (acc_select_of_faults_le acc hrej φ (hφ.trans htm))
    ((faults_select_le acc G φ).trans hφ)

end PrepGadget

/-! ### Steane error correction with selected ancillas -/

variable {ρX ρZ Φ0 Φp : Type*} [DecidableEq ι] {C : CSSCode ι}

/-- **Steane error correction with verified ancillas made by repeat until success** (Gottesman,
Theorem 12.5 with Sections 13.1 and 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§7): for a CSS code of distance at least `2 t + 1` and bounded syndrome decoders, ancilla
preparations that satisfy PPP and PCP only on their accepted branches, accept every branch
without faults, and are made with `m + 1 ≥ t + 1` attempts, give a fault-tolerant Steane
error-correction gadget. -/
theorem steaneEC_attempts_isFTEC {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {t m : ℕ}
    {δX : (ρX → F2) → ι → F2} {δZ : (ρZ → F2) → ι → F2} {A0 : PrepGadget ι Φ0}
    {Ap : PrepGadget ι Φp} (acc0 : Φ0 → Prop) [DecidablePred acc0] (accp : Φp → Prop)
    [DecidablePred accp] (hHX : LinearCode.ofCheck HX = C.C_X.dual)
    (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδX : IsWordDecoder HX t δX) (hδZ : IsWordDecoder HZ t δZ)
    (hrej0 : ∀ φ, ¬ acc0 φ → 1 ≤ A0.faults φ) (hrejp : ∀ φ, ¬ accp φ → 1 ≤ Ap.faults φ)
    (h0P : A0.IsPPPPost acc0 C.toStabCode.hat t) (h0C : A0.IsPCPPost acc0 (zeroHat C) t)
    (hpP : Ap.IsPPPPost accp C.toStabCode.hat t) (hpC : Ap.IsPCPPost accp (plusHat C) t)
    (htm : t ≤ m) :
    (steaneEC C HX HZ δX δZ (A0.attempts acc0 m) (Ap.attempts accp m)).IsFTEC
      C.toStabCode.hat t :=
  steaneEC_isFTEC hHX hHZ hd hδX hδZ (PrepGadget.isPPP_attempts acc0 hrej0 h0P htm)
    (PrepGadget.isPCP_attempts acc0 hrej0 h0C htm) (PrepGadget.isPPP_attempts accp hrejp hpP htm)
    (PrepGadget.isPCP_attempts accp hrejp hpC htm)

end PauliFrame
