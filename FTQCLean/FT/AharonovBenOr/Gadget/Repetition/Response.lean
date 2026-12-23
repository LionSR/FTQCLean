/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedChannel
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Threshold

/-!
# A selected device enters the recursive circuit at most once

Each prefix names either a fanout, a private correction, or one
transversal gate. Injectivity of input-port wiring is used at the first
two stages. Distinct slots cannot share the differentiated operation.
-/

namespace FTQCLean.AharonovBenOr.Repetition

open SignedClock

noncomputable section

def Focus {A : Type} (P : A → Prop) : Prop := ∀ i j, P i → P j → i = j

variable {m r : ℕ} {I O : Type} {δ : ℝ}

theorem Focus.child {A B : Type} {P : A → Prop} (h : Focus P) (e : B → A)
    (he : Function.Injective e) : Focus (fun b => P (e b)) :=
  fun _ _ hi hj => he (h _ _ hi hj)

theorem Focus.image {A B : Type} {P : A × B → Prop} (h : Focus P) :
    Focus (fun a => ∃ b, P (a, b)) := by
  rintro i j ⟨a, ha⟩ ⟨b, hb⟩
  exact congrArg Prod.fst (h _ _ ha hb)

def RowResponse (P : Address (width m) r → Prop) (δ : ℝ)
    (F : Mode → Labels (width m) r) (d : Mode → Devices m r) : Prop :=
  ∀ (a : Address (width m) r) {U V : Type} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (g : Gate U V), Response (P a) δ
      (fun t => (d t a g (Address.get (F t) a)).channel)

def left (e : I ↪ Fin m) (ij : I × Fin m) : Slot m := .inl (e ij.1, ij.2)
def mid (e : I ↪ Fin m) (ij : I × Fin m) : Slot m := .inr (.inl (e ij.1, ij.2))
def right (j : Fin m) : Slot m := .inr (.inr j)

theorem left_inj (e : I ↪ Fin m) : Function.Injective (left e) := by
  intro i j h
  have he := Sum.inl.inj h
  exact Prod.ext (e.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem mid_inj (e : I ↪ Fin m) : Function.Injective (mid e) := by
  intro i j h
  have he := Sum.inl.inj (Sum.inr.inj h)
  exact Prod.ext (e.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem right_inj : Function.Injective (right (m := m)) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

theorem slot_focus {P : Address (width m) (r + 1) → Prop} (h : Focus P) :
    Focus (fun s : Slot m => ∃ a : Address (width m) r, P (index m s, a)) := by
  rintro i j ⟨a, ha⟩ ⟨b, hb⟩
  exact (index m).injective (congrArg Prod.fst (h _ _ ha hb))

theorem compile_response [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (e : I ↪ Fin m) (g : Gate I O) (P : Address (width m) r → Prop)
    (F : Mode → Labels (width m) r) (d : Mode → Devices m r)
    (hp : Focus P) (hd : RowResponse P δ F d) :
    Response (∃ a, P a) δ (fun t => (compile m r e g (F t) (d t)).channel) := by
  induction r generalizing I O with
  | zero =>
    simp only [compile]
    exact (hd () g).extend (fun h => ⟨(), h⟩)
  | succ r ih =>
    let q (s : Slot m) := ∃ a : Address (width m) r, P (index m s, a)
    have hq : Focus q := slot_focus hp
    have hh {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
        (s : Slot m) (a : U ↪ Fin m) (u : Gate U V) :
        Response (q s) δ (fun t =>
          (compile m r a u (F t (index m s)) (sub (d t) s)).channel) :=
      ih a u (fun x => P (index m s, x)) (fun t => F t (index m s))
        (fun t => sub (d t) s) (hp.child _ (fun _ _ h => congrArg Prod.snd h))
        (fun x _ _ _ _ _ _ v => hd (index m s, x) v)
    have hA := (Response.parallel _ (fun ij => hh (left e ij) (singletonAt ij.2) (fan m))
      (hq.child (left e) (left_inj e))).reindex (splitRows I m r) (Equiv.refl _)
    have hB := (Response.parallel _ (fun ij =>
      hh (mid e ij) (Function.Embedding.refl _) (correct ij.2))
      (hq.child (mid e) (mid_inj e))).reindex (transposeBank I m r) (Equiv.refl _)
    have hC := (Response.parallel _ (fun j => hh (right j) e g)
      (hq.child right right_inj)).reindex (feed I m r) (columns O m r)
    have hBC := hB.comp hC (by
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (Sum.inr.inj (hq _ _ hi hj)))
    have hABC := hA.comp hBC (by
      rintro ⟨i, hi⟩ (⟨j, hj⟩ | ⟨j, hj⟩) <;> exact Sum.inl_ne_inr (hq _ _ hi hj))
    simp only [compile]
    apply hABC.extend
    rintro (⟨i, a, ha⟩ | ⟨i, a, ha⟩ | ⟨i, a, ha⟩) <;> exact ⟨_, ha⟩

def DetectorResponse (P : Address (width m) r → Prop) (δ : ℝ)
    (F : Mode → Labels (width m) r) (d : Mode → Detectors m r) : Prop :=
  ∀ a, Response (P a) δ (fun t => (d t a (Address.get (F t) a)).channel)

theorem detector_response (P : Address (width m) r → Prop) (F : Mode → Labels (width m) r)
    (d : Mode → Detectors m r) (hp : Focus P) (hd : DetectorResponse P δ F d) :
    Response (∃ a, P a) δ (fun t => (detector m r (F t) (d t)).channel) := by
  induction r with
  | zero =>
    simp only [detector]
    exact (hd ()).extend (fun h => ⟨(), h⟩)
  | succ r ih =>
    have hh (j : Fin m) :=
      ih (fun a => P (index m (right j), a))
        (fun t => F t (index m (right j))) (fun t a => d t (index m (right j), a))
        (hp.child _ (fun _ _ h => congrArg Prod.snd h))
        (fun a => hd (index m (right j), a))
    simp only [detector]
    apply (Response.parallel _ hh ((slot_focus hp).child right right_inj)).extend
    rintro ⟨j, a, ha⟩
    exact ⟨_, ha⟩

end

end FTQCLean.AharonovBenOr.Repetition
