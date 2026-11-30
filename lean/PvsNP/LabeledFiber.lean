module

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

namespace PvsNP.LabeledFiber

/-- A map on group labels that commutes with left translation is determined by
the image of the identity label. -/
theorem equivariant_apply {G : Type*} [Monoid G] (φ : G → G)
    (hφ : ∀ g x, φ (g * x) = g * φ x) (x : G) : φ x = x * φ 1 := by
  simpa using hφ x 1

theorem equivariant_iterate {G : Type*} [Monoid G] (φ : G → G)
    (hφ : ∀ g x, φ (g * x) = g * φ x) (n : ℕ) (x : G) :
    φ^[n] x = x * (φ 1) ^ n := by
  have he : φ = (· * φ 1) := funext (equivariant_apply φ hφ)
  exact (congrArg (fun f : G → G => f^[n] x) he).trans (mul_right_iterate_apply _ _)

/-- Every label returns at exactly the multiples of the same group order. -/
theorem iterate_eq_self_iff {G : Type*} [Group G] (φ : G → G)
    (hφ : ∀ g x, φ (g * x) = g * φ x) (n : ℕ) (x : G) :
    φ^[n] x = x ↔ orderOf (φ 1) ∣ n := by
  rw [equivariant_iterate φ hφ, orderOf_dvd_iff_pow_eq_one, mul_eq_left]

/-- Over a finite group the left cosets of the cyclic subgroup index exactly
the cycles of the forward iteration, including fixed points. -/
theorem same_coset_iff_iterate {G : Type*} [Group G] [Finite G] (φ : G → G)
    (hφ : ∀ g x, φ (g * x) = g * φ x) (x y : G) :
    (x : G ⧸ Subgroup.zpowers (φ 1)) = y ↔ ∃ n : ℕ, φ^[n] x = y := by
  rw [QuotientGroup.eq, ← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  exact exists_congr fun n => by rw [equivariant_iterate φ hφ, eq_inv_mul_iff_mul_eq]

/-- In four letters any cycle of length at least three uses all but at most
one letter. In its absence all nontrivial cycles have length two. -/
theorem four_letter_order_le (g : Equiv.Perm (Fin 4)) : orderOf g ≤ 4 := by
  by_cases h : ∃ m ∈ g.cycleType, 3 ≤ m
  · obtain ⟨m, hm, h3⟩ := h
    have hcard : Fintype.card (Fin 4) < m + 2 := by simp; omega
    have ht := Equiv.Perm.cycleType_of_card_le_mem_cycleType_add_two hcard hm
    have bound := g.sum_cycleType_le
    simpa [← g.lcm_cycleType, ht] using bound
  · have hd : orderOf g ∣ 2 := by
      rw [← g.lcm_cycleType, Multiset.lcm_dvd]
      intro m hm
      have h2 := Equiv.Perm.two_le_of_mem_cycleType hm
      have h3 : ¬ 3 ≤ m := fun h3 => h ⟨m, hm, h3⟩
      obtain rfl : m = 2 := by omega
      rfl
    exact (Nat.le_of_dvd (by decide : 0 < 2) hd).trans (by decide)

/-- On a regular four-letter permutation fiber the number of cycles and
their common length multiply to 24. In particular there are at least six. -/
theorem four_letter_cycles (g : Equiv.Perm (Fin 4)) :
    let c := Nat.card (Equiv.Perm (Fin 4) ⧸ Subgroup.zpowers g)
    c * orderOf g = 24 ∧ 6 ≤ c := by
  dsimp only
  have hc := (Subgroup.zpowers g).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_zpowers, Nat.card_perm, Nat.card_fin] at hc
  change 24 = _ at hc
  refine ⟨hc.symm, ?_⟩
  have hb := four_letter_order_le g
  have h := Nat.mul_le_mul_left (Nat.card (Equiv.Perm (Fin 4) ⧸ Subgroup.zpowers g)) hb
  omega

end PvsNP.LabeledFiber
