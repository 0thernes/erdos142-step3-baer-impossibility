-- SPDX-License-Identifier: Apache-2.0
module

public import Step3Baer.Midpoint

/-!
# Adversarial & Positive-Contrast Checks for Step-3 Baer Impossibility

Verifies that:
1. The abelian group `A(m) = (ℤ/mℤ)^4` (having the identical cardinality `m^4` and, for every
   prime `p ≥ 5`, the identical element-order spectrum `{1: 1, p: p^4 - 1}` as `G(p)`) forms a
   valid `GroupStruct` satisfying `IsAbelian` (and hence `IsClass2`).
2. Right 3-AP midpoints in `A(m)` are unique for every odd `m ≥ 1`, and therefore satisfy left
   self-distributivity everywhere by `class2_left_self_distrib`.
3. Combining (1) with `no_right3AP_bijection_to_abelian` directly proves: for EVERY odd `m ≥ 3`,
   there exists NO right-3-AP-preserving bijection between `G(m)` and `(ℤ/mℤ)^4`!
-/

set_option autoImplicit false

namespace Step3Baer

/-- Additive group structure `A(m) = (ℤ/mℤ)^4` on the exact same underlying type `Elem m`. -/
@[expose] public def abAdd (m : Nat) (x y : Elem m) : Elem m :=
  mkElem m (x.a + y.a) (x.b + y.b) (x.c + y.c) (x.t + y.t)

@[expose] public def abNeg (m : Nat) (x : Elem m) : Elem m :=
  mkElem m (-x.a) (-x.b) (-x.c) (-x.t)

public theorem abAdd_assoc (m : Nat) (x y z : Elem m) :
    abAdd m (abAdd m x y) z = abAdd m x (abAdd m y z) := by
  apply Elem.ext
  · change ((x.a + y.a) % (m : Int) + z.a) % (m : Int) =
      (x.a + (y.a + z.a) % (m : Int)) % (m : Int)
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := dvd_mod_sub m (x.a + y.a)
    obtain ⟨q2, hq2⟩ := dvd_mod_sub m (y.a + z.a)
    refine ⟨q1 - q2, ?_⟩; rw [Int.mul_sub]; omega
  · change ((x.b + y.b) % (m : Int) + z.b) % (m : Int) =
      (x.b + (y.b + z.b) % (m : Int)) % (m : Int)
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := dvd_mod_sub m (x.b + y.b)
    obtain ⟨q2, hq2⟩ := dvd_mod_sub m (y.b + z.b)
    refine ⟨q1 - q2, ?_⟩; rw [Int.mul_sub]; omega
  · change ((x.c + y.c) % (m : Int) + z.c) % (m : Int) =
      (x.c + (y.c + z.c) % (m : Int)) % (m : Int)
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := dvd_mod_sub m (x.c + y.c)
    obtain ⟨q2, hq2⟩ := dvd_mod_sub m (y.c + z.c)
    refine ⟨q1 - q2, ?_⟩; rw [Int.mul_sub]; omega
  · change ((x.t + y.t) % (m : Int) + z.t) % (m : Int) =
      (x.t + (y.t + z.t) % (m : Int)) % (m : Int)
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := dvd_mod_sub m (x.t + y.t)
    obtain ⟨q2, hq2⟩ := dvd_mod_sub m (y.t + z.t)
    refine ⟨q1 - q2, ?_⟩; rw [Int.mul_sub]; omega

public theorem abAdd_comm (m : Nat) (x y : Elem m) : abAdd m x y = abAdd m y x := by
  apply Elem.ext
  · change (x.a + y.a) % (m : Int) = (y.a + x.a) % (m : Int); rw [Int.add_comm]
  · change (x.b + y.b) % (m : Int) = (y.b + x.b) % (m : Int); rw [Int.add_comm]
  · change (x.c + y.c) % (m : Int) = (y.c + x.c) % (m : Int); rw [Int.add_comm]
  · change (x.t + y.t) % (m : Int) = (y.t + x.t) % (m : Int); rw [Int.add_comm]

public theorem abZero_add (m : Nat) (x : Elem m) : abAdd m (one m) x = x := by
  apply Elem.ext
  · change (0 + x.a) % (m : Int) = x.a; simpa using x.ha
  · change (0 + x.b) % (m : Int) = x.b; simpa using x.hb
  · change (0 + x.c) % (m : Int) = x.c; simpa using x.hc
  · change (0 + x.t) % (m : Int) = x.t; simpa using x.ht

public theorem abAdd_zero (m : Nat) (x : Elem m) : abAdd m x (one m) = x := by
  rw [abAdd_comm, abZero_add]

public theorem abNeg_add (m : Nat) (x : Elem m) : abAdd m (abNeg m x) x = one m := by
  apply Elem.ext
  · change ((-x.a) % (m : Int) + x.a) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_mod_sub m (-x.a)
    refine ⟨q, ?_⟩; omega
  · change ((-x.b) % (m : Int) + x.b) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_mod_sub m (-x.b)
    refine ⟨q, ?_⟩; omega
  · change ((-x.c) % (m : Int) + x.c) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_mod_sub m (-x.c)
    refine ⟨q, ?_⟩; omega
  · change ((-x.t) % (m : Int) + x.t) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_mod_sub m (-x.t)
    refine ⟨q, ?_⟩; omega

public theorem abAdd_neg (m : Nat) (x : Elem m) : abAdd m x (abNeg m x) = one m := by
  rw [abAdd_comm, abNeg_add]

/-- Concrete abelian group `(ℤ/mℤ)^4` as a `GroupStruct (Elem m)`. -/
@[expose] public def abelianGroupZ4 (m : Nat) : GroupStruct (Elem m) where
  mul := abAdd m
  one := one m
  inv := abNeg m
  mul_assoc := abAdd_assoc m
  one_mul := abZero_add m
  mul_one := abAdd_zero m
  inv_mul := abNeg_add m
  mul_inv := abAdd_neg m

public theorem abelianGroupZ4_isAbelian (m : Nat) : IsAbelian (abelianGroupZ4 m) :=
  abAdd_comm m

/-- Direct concrete instantiation: for EVERY odd `m ≥ 3`, there exists NO bijection between
`G(m)` and `(ℤ/mℤ)^4` preserving right 3-term arithmetic progressions — even though for every
prime `p ≥ 5` both groups have identical order `p^4` and identical element-order spectrum
`{1: 1, p: p^4 - 1}`! -/
public theorem no_right3AP_bijection_Gm_to_Z4
    (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (Φ Ψ : Elem m → Elem m)
    (hleft : ∀ x, Ψ (Φ x) = x) (hright : ∀ y, Φ (Ψ y) = y)
    (hpres : ∀ x y z : Elem m,
      IsRight3AP m x y z ↔ IsRight3AP_Grp (abelianGroupZ4 m) (Φ x) (Φ y) (Φ z)) :
    False :=
  no_right3AP_bijection_to_abelian m hm hodd (abelianGroupZ4 m)
    (abelianGroupZ4_isAbelian m) Φ Ψ hleft hright hpres

/-- Positive contrast check: in `(ℤ/mℤ)^4` for any odd `m`, right 3-AP midpoints ARE unique,
and therefore left self-distributivity holds universally! -/
public theorem abelianZ4_mid_unique (m : Nat) (hodd : m % 2 = 1)
    (a b1 b2 c : Elem m)
    (h1 : IsRight3AP_Grp (abelianGroupZ4 m) a b1 c)
    (h2 : IsRight3AP_Grp (abelianGroupZ4 m) a b2 c) :
    b1 = b2 := by
  have e1 := (isRight3AP_grp_iff (abelianGroupZ4 m) a b1 c).mp h1
  have e2 := (isRight3AP_grp_iff (abelianGroupZ4 m) a b2 c).mp h2
  have heq : abAdd m (abAdd m b1 (abNeg m a)) b1 = abAdd m (abAdd m b2 (abNeg m a)) b2 :=
    e1.trans e2.symm
  -- Add `a` to both sides: `b1 + b1 = b2 + b2`!
  have h2b : abAdd m b1 b1 = abAdd m b2 b2 := by
    have h := congrArg (abAdd m a) heq
    have simp_side : ∀ b : Elem m, abAdd m a (abAdd m (abAdd m b (abNeg m a)) b) = abAdd m b b := by
      intro b
      rw [← abAdd_assoc, abAdd_comm m a (abAdd m b (abNeg m a)),
          abAdd_assoc m b (abNeg m a) a, abNeg_add, abAdd_zero]
    rw [simp_side b1, simp_side b2] at h
    exact h
  apply Elem.ext
  · have h := congrArg Elem.a h2b
    change (b1.a + b1.a) % (m : Int) = (b2.a + b2.a) % (m : Int) at h
    have hd := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (b1.a - b2.a) = (b1.a + b1.a) - (b2.a + b2.a) := by omega
      rw [this]; exact dvd_sub_of_emod_eq h)
    rw [← b1.ha, ← b2.ha]; exact emod_eq_of_dvd hd
  · have h := congrArg Elem.b h2b
    change (b1.b + b1.b) % (m : Int) = (b2.b + b2.b) % (m : Int) at h
    have hd := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (b1.b - b2.b) = (b1.b + b1.b) - (b2.b + b2.b) := by omega
      rw [this]; exact dvd_sub_of_emod_eq h)
    rw [← b1.hb, ← b2.hb]; exact emod_eq_of_dvd hd
  · have h := congrArg Elem.c h2b
    change (b1.c + b1.c) % (m : Int) = (b2.c + b2.c) % (m : Int) at h
    have hd := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (b1.c - b2.c) = (b1.c + b1.c) - (b2.c + b2.c) := by omega
      rw [this]; exact dvd_sub_of_emod_eq h)
    rw [← b1.hc, ← b2.hc]; exact emod_eq_of_dvd hd
  · have h := congrArg Elem.t h2b
    change (b1.t + b1.t) % (m : Int) = (b2.t + b2.t) % (m : Int) at h
    have hd := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (b1.t - b2.t) = (b1.t + b1.t) - (b2.t + b2.t) := by omega
      rw [this]; exact dvd_sub_of_emod_eq h)
    rw [← b1.ht, ← b2.ht]; exact emod_eq_of_dvd hd

/-- Positive contrast theorem: in `(ℤ/mℤ)^4` (odd `m`), left self-distributivity holds! -/
public theorem abelianZ4_left_self_distrib (m : Nat) (hodd : m % 2 = 1)
    {e x y u v w p q : Elem m}
    (hu : IsRight3AP_Grp (abelianGroupZ4 m) e u x)
    (hv : IsRight3AP_Grp (abelianGroupZ4 m) e v y)
    (hw : IsRight3AP_Grp (abelianGroupZ4 m) x w y)
    (hp : IsRight3AP_Grp (abelianGroupZ4 m) e p w)
    (hq : IsRight3AP_Grp (abelianGroupZ4 m) u q v) :
    p = q :=
  class2_left_self_distrib (abelianGroupZ4 m)
    (isClass2_of_isAbelian _ (abelianGroupZ4_isAbelian m))
    (abelianZ4_mid_unique m hodd) hu hv hw hp hq

end Step3Baer
