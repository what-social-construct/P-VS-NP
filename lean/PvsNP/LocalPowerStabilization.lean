module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace PvsNP.LocalPowerStabilization

/-- A finitely generated power of an ideal in the Jacobson radical vanishes
as soon as it equals the next power. -/
theorem pow_eq_bot_of_stabilizes {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (hfg : (I ^ n).FG) (hjac : I ≤ Ideal.jacobson ⊥)
    (h : I ^ n = I ^ (n + 1)) : I ^ n = ⊥ := by
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I (I ^ n) hfg _ hjac
  simpa only [Ideal.smul_eq_mul, ← pow_succ'] using h.le

/-- Equality of consecutive maximal-ideal powers is a stopping criterion for
the local Artin length calculation in a Noetherian local ring. -/
theorem maximalIdeal_pow_eq_bot {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (n : ℕ) (h : IsLocalRing.maximalIdeal R ^ n = IsLocalRing.maximalIdeal R ^ (n + 1)) :
    IsLocalRing.maximalIdeal R ^ n = ⊥ :=
  pow_eq_bot_of_stabilizes _ n (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) h

end PvsNP.LocalPowerStabilization
