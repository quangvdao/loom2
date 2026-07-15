/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Gladshtein, Sebastian Graf
-/
module

prelude
public import Std.Internal.Do.Assertion
universe u v w
@[expose] public section

set_option linter.missingDocs true

namespace Lean.Order

/-!
# Additional Complete Lattice Operations

Extensions to `Lean.Order.CompleteLattice` providing additional operations
needed for program verification.
-/

section LatticeExtensions

attribute [refl] PartialOrder.rel_refl

variable {α : Type u} [CompleteLattice α]

/-- Compatibility name for the bottom element of a complete lattice. -/
noncomputable abbrev latticeBot : α := ⊥

theorem latticeBot_le (x : α) : latticeBot ⊑ x := by
  exact bot_le x

end LatticeExtensions

/-!
# Prop Embedding into Partial Order

Embedding propositions into a partial order with top and bottom.
-/

@[simp]
theorem trueE (l : Type v) [CompleteLattice l] : ⌜True⌝ = (⊤ : l) := by
  exact CompleteLattice.ofProp_true l

@[simp]
theorem falseE (l : Type v) [CompleteLattice l] : ⌜False⌝ = (latticeBot : l) := by
  exact CompleteLattice.ofProp_false l

theorem LE.pure_imp {l : Type u} [CompleteLattice l]
  (p₁ p₂ : Prop) : (p₁ → p₂) → ⌜p₁⌝ ⊑ (⌜p₂⌝ : l) := by
  exact CompleteLattice.ofProp_imp p₁ p₂

@[simp]
theorem LE.pure_intro {l : Type u} [CompleteLattice l]
  (p : Prop) (h : l) : (⌜p⌝ ⊑ h) = (p → ⊤ ⊑ h) := by
  exact CompleteLattice.ofProp_intro p h

/-- Proving `pre ⊑ ⌜p⌝` reduces to proving `p`. -/
theorem le_pure {l : Type u} [CompleteLattice l] (x : l) (p : Prop) : p → x ⊑ ⌜p⌝ :=
  le_ofProp x p

/-- Pointwise characterization of `⌜p⌝` on function lattices: `(⌜p⌝ : σ → β) s = (⌜p⌝ : β)`. -/
theorem top_fun_apply {σ : Type v} {β : Type w} [CompleteLattice β] (s : σ) :
    (⊤ : σ → β) s = (⊤ : β) :=
  top_apply s

theorem bot_fun_apply {σ : Type v} {β : Type w} [CompleteLattice β] (s : σ) :
    (latticeBot : σ → β) s = (latticeBot : β) :=
  bot_apply s

@[simp] theorem pure_fun_apply
    {σ : Type v} {β : Type w} [CompleteLattice β]
    (p : Prop) (s : σ) :
    (⌜p⌝ : σ → β) s = (⌜p⌝ : β) :=
  CompleteLattice.ofProp_apply p s

@[simp]
theorem pure_intro_l {l : Type u} [CompleteLattice l] (p : Prop) (x y : l) :
  (x ⊓ ⌜ p ⌝ ⊑ y) = (p → x ⊑ y) :=
  CompleteLattice.ofProp_intro_l p x y

@[simp]
theorem pure_intro_r {l : Type u} [CompleteLattice l] (p : Prop) (x y : l) :
  (⌜ p ⌝ ⊓ x ⊑ y) = (p → x ⊑ y) :=
  CompleteLattice.ofProp_intro_r p x y

/-!
# CompleteLattice instance for Prop

We define a CompleteLattice structure on Prop where:
- rel is implication (→)
- sup is existential quantification over the predicate
-/

theorem loom_prop_pre_intro (x y : Prop) : (x → True ⊑ y) → x ⊑ y :=
  fun h hx => h hx trivial

theorem loom_prop_pre_elim (x : Prop) : x → True ⊑ x :=
  fun hx _ => hx

/-- Intro the left component of a meet precondition: `a ⊓ b ⊑ c` becomes `a → b ⊑ c`. -/
theorem meet_pre_intro (a b c : Prop) : (a → b ⊑ c) → a ⊓ b ⊑ c :=
  fun h hab => h ((meet_le_left a b) hab) ((meet_le_right a b) hab)

/-- Intro the right component of a meet precondition: `a ⊓ b ⊑ c` becomes `a → b ⊑ c`. -/
theorem meet_pre_intro' (a b c : Prop) : (b → a ⊑ c) → a ⊓ b ⊑ c :=
  sorry


/-- Eliminate `True` from the left of a meet precondition. -/
theorem true_meet_pre_elim (b c : Prop) : b ⊑ c → True ⊓ b ⊑ c :=
  fun h hab => h ((meet_le_right True b) hab)

end Lean.Order
