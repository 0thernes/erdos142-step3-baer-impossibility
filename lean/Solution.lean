-- SPDX-License-Identifier: Apache-2.0
module

public import Step3Baer

/-!
# Palomar Solution: Sharp Nilpotency-Class-3 Boundary of the Baer Correspondence

Discharges every theorem in `lean/Challenge.lean` cleanly with zero `sorry`, zero `native_decide`,
zero Mathlib, and axioms strictly within `[propext, Quot.sound]` (zero `Classical.choice`).
-/

set_option autoImplicit false

namespace Step3Baer.Challenge

public theorem exact_128_obstruction_target
    (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (128 * ((mid m (mid m (one m) (xGen m)) (mid m (one m) (yGen m))).a -
            (mid m (one m) (mid m (xGen m) (yGen m))).a)) % (m : Int) = 1 :=
  Step3Baer.exact_128_obstruction m hm hodd

public theorem no_right3AP_bijection_to_class2_target
    (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {H : Type} (G : GroupStruct H) (hc2 : IsClass2 G)
    (Φ : Elem m → H) (Ψ : H → Elem m)
    (hleft : ∀ x, Ψ (Φ x) = x) (hright : ∀ y, Φ (Ψ y) = y)
    (hpres : ∀ x y z : Elem m, IsRight3AP m x y z ↔ IsRight3AP_Grp G (Φ x) (Φ y) (Φ z)) :
    False :=
  Step3Baer.no_right3AP_bijection_to_class2 m hm hodd G hc2 Φ Ψ hleft hright hpres

public theorem step3_baer_sharp_boundary_target
    (m : Nat) (hm : 5 ≤ m) (hodd : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    (∀ g : Elem m, gpow m g m = one m) ∧
    (comm m (comm m (xGen m) (yGen m)) (xGen m) ≠ one m) ∧
    (∀ x y z w : Elem m, comm m (comm m (comm m x y) z) w = one m) ∧
    ((128 * ((mid m (mid m (one m) (xGen m)) (mid m (one m) (yGen m))).a -
             (mid m (one m) (mid m (xGen m) (yGen m))).a)) % (m : Int) = 1) :=
  Step3Baer.step3_baer_sharp_boundary m hm hodd h3

public theorem ut4f2_caps_target :
    UT4F2.witness3.length = 20 ∧ UT4F2.witness3.Nodup ∧ UT4F2.isValid3APFree UT4F2.witness3 = true ∧
    UT4F2.witness4.length = 34 ∧ UT4F2.witness4.Nodup ∧ UT4F2.isValid4APFree UT4F2.witness4 = true :=
  ⟨UT4F2.ut4_alpha3_ge_20.1, UT4F2.ut4_alpha3_ge_20.2.1, UT4F2.ut4_alpha3_ge_20.2.2,
   UT4F2.ut4_alpha4_ge_34.1, UT4F2.ut4_alpha4_ge_34.2.1, UT4F2.ut4_alpha4_ge_34.2.2⟩

end Step3Baer.Challenge
