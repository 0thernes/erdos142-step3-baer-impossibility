-- SPDX-License-Identifier: Apache-2.0
module

public import Step3Baer.Group

/-!
# Sharp Boundary of the Baer Correspondence at Nilpotency Class 3

Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 proof of the Universal Step-3 Baer
Impossibility Theorem for every odd integer `m ≥ 3` (and exact exponent `m` for every
`m ≥ 5` with `gcd(m, 6) = 1`, in particular every prime `p ≥ 5`):

1. `sqRoot_sq` and `sqRoot_unique`: every element `g ∈ G(m)` has a unique square root
   `sqRoot m g` for every odd `m ≥ 3`.
2. `isRight3AP_iff_mid`: `(x, y, z)` is a right 3-term arithmetic progression in `G(m)`
   (`∃ g, y = x * g ∧ z = y * g`) if and only if `y = mid m x z`.
3. `exact_128_obstruction`: for the canonical triple `e = (0,0,0,0)`, `x = (0,0,0,1)`,
   `y = (0,0,1,0)`, the left self-distributivity defect satisfies the exact universal law
   `128 * (mid (mid e x) (mid e y) .a - mid e (mid x y) .a) ≡ 1 (mod m)`
   for EVERY odd `m ≥ 3`! Hence `mid (mid e x) (mid e y) ≠ mid e (mid x y)`.
4. `no_right3AP_bijection_to_abelian`: for EVERY odd `m ≥ 3` and EVERY abelian group `A`
   (of ANY order, finite or infinite, odd or even!), there exists NO bijection `Φ : G(m) → A`
   preserving right 3-term arithmetic progressions!
5. `no_right3AP_bijection_to_odd_class2`: the same impossibility holds against EVERY
   odd-order class-2 nilpotent group (or any group whose 3-AP midpoint operation is
   left self-distributive, including every Baer-equivalent group).
-/

set_option autoImplicit false

namespace Step3Baer

/-- Integer half `h = (m + 1) / 2` modulo odd `m`, satisfying `2 * h = m + 1`. -/
@[expose] public def halfI (m : Nat) : Int :=
  ((m + 1) / 2 : Nat)

/-- Powers of `halfI m` (`hPow m k = (halfI m)^k`), kept opaque to linear arithmetic. -/
@[expose] public def hPow (m : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => hPow m k * halfI m

private theorem hPow_mul (m : Nat) (a : Nat) :
    ∀ b : Nat, hPow m a * hPow m b = hPow m (a + b)
  | 0 => by simp [hPow]
  | b + 1 => by
      show hPow m a * (hPow m b * halfI m) = hPow m (a + b) * halfI m
      rw [← Int.mul_assoc, hPow_mul m a b]

private theorem halfI_eq_hPow1 (m : Nat) : halfI m = hPow m 1 := by
  simp [hPow]

private theorem halfI_mul_hPow (m : Nat) (k : Nat) :
    halfI m * hPow m k = hPow m (k + 1) := by
  rw [Int.mul_comm]; rfl

public theorem two_mul_halfI (m : Nat) (hodd : m % 2 = 1) :
    2 * halfI m = (m : Int) + 1 := by
  unfold halfI
  omega

/-- Closed-form unique square root in `G(m)` for odd `m`:
`(h a - h^3 t b + h^4 t c, h b - h^3 t c, h c, h t) mod m`. -/
@[expose] public def sqRoot (m : Nat) (g : Elem m) : Elem m :=
  let h := halfI m
  let h2 := h * h
  let h3 := h2 * h
  let h4 := h3 * h
  mkElem m
    (h * g.a - h3 * g.t * g.b + h4 * g.t * g.c)
    (h * g.b - h3 * g.t * g.c)
    (h * g.c)
    (h * g.t)

/-- Helper: `m ∣ (2 * h - 1)` when `m` is odd. -/
private theorem dvd_two_half_sub_one (m : Nat) (hodd : m % 2 = 1) :
    (m : Int) ∣ (2 * halfI m - 1) := by
  refine ⟨1, ?_⟩
  have := two_mul_halfI m hodd
  omega

/-- `sqRoot m g` squares to `g` for EVERY `g ∈ G(m)` and EVERY odd `m ≥ 1`. -/
public theorem sqRoot_sq (m : Nat) (hodd : m % 2 = 1) (g : Elem m) :
    mul m (sqRoot m g) (sqRoot m g) = g := by
  let h := halfI m
  let h2 := h * h
  let h3 := h2 * h
  let h4 := h3 * h
  have h2h : 2 * h = (m : Int) + 1 := two_mul_halfI m hodd
  let A := h * g.a - h3 * g.t * g.b + h4 * g.t * g.c
  let B := h * g.b - h3 * g.t * g.c
  let C := h * g.c
  let T := h * g.t
  have hrefl : ∀ u : Int, (m : Int) ∣ (u - u) := fun u => ⟨0, by omega⟩
  apply Elem.ext
  · -- Coordinate a: multiply difference by 2 and cancel odd m!
    rw [← g.ha]
    change (A % (m : Int) + A % (m : Int) + T % (m : Int) * (B % (m : Int)) +
      triI (T % (m : Int)) * (C % (m : Int))) % (m : Int) = g.a % (m : Int)
    apply emod_eq_of_dvd
    have hred : (m : Int) ∣ (
      (A % (m : Int) + A % (m : Int) + T % (m : Int) * (B % (m : Int)) +
        triI (T % (m : Int)) * (C % (m : Int))) -
      (A + A + T * B + triI T * C)) :=
      dvd_add_congr
        (dvd_add_congr (dvd_add_congr (dvd_mod_sub m A) (dvd_mod_sub m A))
          (dvd_mul_congr (dvd_mod_sub m T) (dvd_mod_sub m B)))
        (dvd_mul_congr (dvd_triI_mod m hodd T) (dvd_mod_sub m C))
    have hcore : (m : Int) ∣ ((A + A + T * B + triI T * C) - g.a) := by
      apply dvd_of_dvd_two_mul m hodd
      have htri := two_mul_triI T
      have hmul2 : 2 * ((A + A + T * B + triI T * C) - g.a) =
          4 * A + 2 * (T * B) + T * (T - 1) * C - 2 * g.a := by
        have htc : 2 * (triI T * C) = T * (T - 1) * C := by
          rw [← Int.mul_assoc, htri]
        omega
      rw [hmul2]
      -- Expand 4*A + 2*T*B + T*(T-1)*C - 2*g.a using 2*h = m + 1!
      have hd1 : (m : Int) ∣ (4 * h * g.a - 2 * g.a) := by
        refine ⟨2 * g.a, ?_⟩
        have e1 : 4 * h * g.a = 2 * ((2 * h) * g.a) := by ac_rfl
        have e2 : (m : Int) * (2 * g.a) = 2 * ((m : Int) * g.a) := by ac_rfl
        rw [e1, h2h, Int.add_mul, Int.one_mul, e2]; omega
      have hd2 : (m : Int) ∣ (-4 * h3 * g.t * g.b + 2 * (h * g.t * (h * g.b))) := by
        -- 2*h^2*t*b - 4*h^3*t*b = 2*h^2*t*b * (1 - 2*h) = -m * (2*h^2*t*b)
        refine ⟨-(2 * h2 * g.t * g.b), ?_⟩
        have p1 : -4 * h3 * g.t * g.b = -(2 * h2 * g.t * g.b * (2 * h)) := by
          have : 4 * h3 * g.t * g.b = 2 * h2 * g.t * g.b * (2 * h) := by
            change 4 * (h2 * h) * g.t * g.b = 2 * h2 * g.t * g.b * (2 * h)
            have : (4 : Int) = 2 * 2 := rfl
            rw [this]; ac_rfl
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, this]
        have p2 : 2 * (h * g.t * (h * g.b)) = 2 * h2 * g.t * g.b := by
          change 2 * (h * g.t * (h * g.b)) = 2 * (h * h) * g.t * g.b; ac_rfl
        rw [p1, p2, h2h, Int.mul_add, Int.mul_one, Int.mul_neg]
        have : 2 * h2 * g.t * g.b * (m : Int) = (m : Int) * (2 * h2 * g.t * g.b) := Int.mul_comm _ _
        omega
      have hd3 : (m : Int) ∣ (4 * h4 * g.t * g.c - 2 * (h * g.t * (h3 * g.t * g.c)) +
          h * g.t * (h * g.t - 1) * (h * g.c)) := by
        -- Split into t*c term and t^2*c term!
        -- t*c term: 4*h4*t*c - h2*t*c = h2*t*c * (4*h^2 - 1) = h2*t*c * (2h - 1)*(2h + 1) = m * (h2*t*c*(2h+1))
        -- t^2*c term: h3*t^2*c - 2*h4*t^2*c = h3*t^2*c * (1 - 2*h) = -m * (h3*t^2*c)
        refine ⟨h2 * g.t * g.c * (2 * h + 1) - h3 * g.t * g.t * g.c, ?_⟩
        have e_tc : h2 * g.t * g.c * ((2 * h - 1) * (2 * h + 1)) = 4 * h4 * g.t * g.c - h2 * g.t * g.c := by
          have diff_sq : (2 * h - 1) * (2 * h + 1) = 4 * h2 - 1 := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
            have : (2 * h) * (2 * h) = 4 * h2 := by
              change (2 * h) * (2 * h) = (2 * 2) * (h * h); ac_rfl
            omega
          rw [diff_sq, Int.mul_sub, Int.mul_one]
          have : h2 * g.t * g.c * (4 * h2) = 4 * h4 * g.t * g.c := by
            change h2 * g.t * g.c * (4 * h2) = 4 * ((h2 * h) * h) * g.t * g.c
            have : h2 * h2 = (h2 * h) * h := by change h2 * (h * h) = (h2 * h) * h; ac_rfl
            have : h2 * g.t * g.c * (4 * h2) = 4 * (h2 * h2) * g.t * g.c := by ac_rfl
            rw [this, ‹h2 * h2 = (h2 * h) * h›]
          rw [this]
        have e_t2c : h3 * g.t * g.t * g.c * (1 - 2 * h) =
            h * g.t * (h * g.t) * (h * g.c) - 2 * (h * g.t * (h3 * g.t * g.c)) := by
          rw [Int.mul_sub, Int.mul_one]
          have p1 : h * g.t * (h * g.t) * (h * g.c) = h3 * g.t * g.t * g.c := by
            change h * g.t * (h * g.t) * (h * g.c) = ((h * h) * h) * g.t * g.t * g.c; ac_rfl
          have p2 : 2 * (h * g.t * (h3 * g.t * g.c)) = h3 * g.t * g.t * g.c * (2 * h) := by ac_rfl
          rw [p1, p2]
        have e_exp : h * g.t * (h * g.t - 1) * (h * g.c) =
            h * g.t * (h * g.t) * (h * g.c) - h2 * g.t * g.c := by
          rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
          have : h * g.t * (h * g.c) = h2 * g.t * g.c := by
            change h * g.t * (h * g.c) = (h * h) * g.t * g.c; ac_rfl
          rw [this]
        have hm1 : 2 * h - 1 = (m : Int) := by omega
        have hm2 : 1 - 2 * h = -(m : Int) := by omega
        rw [hm1] at e_tc
        rw [hm2] at e_t2c
        have q1 : h2 * g.t * g.c * ((m : Int) * (2 * h + 1)) =
            (m : Int) * (h2 * g.t * g.c * (2 * h + 1)) := by ac_rfl
        have q2 : h3 * g.t * g.t * g.c * -(m : Int) =
            -((m : Int) * (h3 * g.t * g.t * g.c)) := by
          rw [Int.mul_neg, Int.mul_comm _ (m : Int)]
        rw [e_exp, Int.mul_sub]
        omega
      -- Combine hd1, hd2, hd3!
      have hA4 : 4 * A = 4 * h * g.a + (-4 * h3 * g.t * g.b) + 4 * h4 * g.t * g.c := by
        change 4 * (h * g.a - h3 * g.t * g.b + h4 * g.t * g.c) = _
        rw [Int.mul_add, Int.mul_sub]
        have e1 : 4 * (h * g.a) = 4 * h * g.a := (Int.mul_assoc _ _ _).symm
        have e2 : 4 * (h3 * g.t * g.b) = 4 * h3 * g.t * g.b := by ac_rfl
        have e3 : 4 * (h4 * g.t * g.c) = 4 * h4 * g.t * g.c := by ac_rfl
        have e4 : -4 * h3 * g.t * g.b = -(4 * h3 * g.t * g.b) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
        omega
      have hTB : 2 * (T * B) = 2 * (h * g.t * (h * g.b)) - 2 * (h * g.t * (h3 * g.t * g.c)) := by
        change 2 * (h * g.t * (h * g.b - h3 * g.t * g.c)) = _
        rw [Int.mul_sub, Int.mul_sub]
      obtain ⟨q1, hq1⟩ := hd1
      obtain ⟨q2, hq2⟩ := hd2
      obtain ⟨q3, hq3⟩ := hd3
      refine ⟨q1 + q2 + q3, ?_⟩
      rw [hA4, hTB, Int.mul_add, Int.mul_add]
      change (4 * h * g.a + -4 * h3 * g.t * g.b + 4 * h4 * g.t * g.c) +
        (2 * (h * g.t * (h * g.b)) - 2 * (h * g.t * (h3 * g.t * g.c))) +
        h * g.t * (h * g.t - 1) * (h * g.c) - 2 * g.a =
        (m : Int) * q1 + (m : Int) * q2 + (m : Int) * q3
      omega
    obtain ⟨q1, hq1⟩ := hred
    obtain ⟨q2, hq2⟩ := hcore
    refine ⟨q1 + q2, ?_⟩
    rw [Int.mul_add]; omega
  · -- Coordinate b
    rw [← g.hb]
    change (B % (m : Int) + B % (m : Int) + T % (m : Int) * (C % (m : Int))) % (m : Int) =
      g.b % (m : Int)
    apply emod_eq_of_dvd
    have hred := dvd_add_congr (dvd_add_congr (dvd_mod_sub m B) (dvd_mod_sub m B))
      (dvd_mul_congr (dvd_mod_sub m T) (dvd_mod_sub m C))
    have hcore : (m : Int) ∣ ((B + B + T * C) - g.b) := by
      -- B + B + T * C - g.b = (2h - 1)*g.b + h^2*g.t*g.c*(1 - 2h) = m*(g.b - h^2*g.t*g.c)
      refine ⟨g.b - h2 * g.t * g.c, ?_⟩
      have e1 : B + B = (2 * h) * g.b - (2 * h) * (h2 * g.t * g.c) := by
        change (h * g.b - h3 * g.t * g.c) + (h * g.b - h3 * g.t * g.c) = _
        have p1 : (2 * h) * g.b = h * g.b + h * g.b := by
          rw [show (2 : Int) * h = h + h by omega, Int.add_mul]
        have p2 : (2 * h) * (h2 * g.t * g.c) = h3 * g.t * g.c + h3 * g.t * g.c := by
          have : h * (h2 * g.t * g.c) = h3 * g.t * g.c := by
            change h * (h2 * g.t * g.c) = (h2 * h) * g.t * g.c; ac_rfl
          rw [show (2 : Int) * h = h + h by omega, Int.add_mul, this]
        omega
      have e2 : T * C = h2 * g.t * g.c := by
        change (h * g.t) * (h * g.c) = (h * h) * g.t * g.c; ac_rfl
      rw [e1, e2, h2h, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul, Int.mul_sub]
      omega
    obtain ⟨q1, hq1⟩ := hred
    obtain ⟨q2, hq2⟩ := hcore
    refine ⟨q1 + q2, ?_⟩
    rw [Int.mul_add]; omega
  · -- Coordinate c
    rw [← g.hc]
    change (C % (m : Int) + C % (m : Int)) % (m : Int) = g.c % (m : Int)
    apply emod_eq_of_dvd
    have hred := dvd_add_congr (dvd_mod_sub m C) (dvd_mod_sub m C)
    have hcore : (m : Int) ∣ ((C + C) - g.c) := by
      refine ⟨g.c, ?_⟩
      have : C + C = (2 * h) * g.c := by
        change h * g.c + h * g.c = (2 * h) * g.c
        rw [show (2 : Int) * h = h + h by omega, Int.add_mul]
      rw [this, h2h, Int.add_mul, Int.one_mul]; omega
    obtain ⟨q1, hq1⟩ := hred; obtain ⟨q2, hq2⟩ := hcore
    refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega
  · -- Coordinate t
    rw [← g.ht]
    change (T % (m : Int) + T % (m : Int)) % (m : Int) = g.t % (m : Int)
    apply emod_eq_of_dvd
    have hred := dvd_add_congr (dvd_mod_sub m T) (dvd_mod_sub m T)
    have hcore : (m : Int) ∣ ((T + T) - g.t) := by
      refine ⟨g.t, ?_⟩
      have : T + T = (2 * h) * g.t := by
        change h * g.t + h * g.t = (2 * h) * g.t
        rw [show (2 : Int) * h = h + h by omega, Int.add_mul]
      rw [this, h2h, Int.add_mul, Int.one_mul]; omega
    obtain ⟨q1, hq1⟩ := hred; obtain ⟨q2, hq2⟩ := hcore
    refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega

/-- Uniqueness of square roots in `G(m)` for every odd `m`: `u^2 = v^2 → u = v`. -/
public theorem sq_inj (m : Nat) (hodd : m % 2 = 1) {u v : Elem m}
    (hsq : mul m u u = mul m v v) : u = v := by
  have ht : u.t = v.t := by
    have h := congrArg Elem.t hsq
    change (u.t + u.t) % (m : Int) = (v.t + v.t) % (m : Int) at h
    have hd := dvd_sub_of_emod_eq h
    have hd2 : (m : Int) ∣ (u.t - v.t) := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (u.t - v.t) = (u.t + u.t) - (v.t + v.t) := by omega
      rw [this]; exact hd)
    rw [← u.ht, ← v.ht]
    exact emod_eq_of_dvd hd2
  have hc : u.c = v.c := by
    have h := congrArg Elem.c hsq
    change (u.c + u.c) % (m : Int) = (v.c + v.c) % (m : Int) at h
    have hd := dvd_sub_of_emod_eq h
    have hd2 : (m : Int) ∣ (u.c - v.c) := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (u.c - v.c) = (u.c + u.c) - (v.c + v.c) := by omega
      rw [this]; exact hd)
    rw [← u.hc, ← v.hc]
    exact emod_eq_of_dvd hd2
  have hb : u.b = v.b := by
    have h := congrArg Elem.b hsq
    change (u.b + u.b + u.t * u.c) % (m : Int) = (v.b + v.b + v.t * v.c) % (m : Int) at h
    rw [ht, hc] at h
    have hd := dvd_sub_of_emod_eq h
    have hd2 : (m : Int) ∣ (u.b - v.b) := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (u.b - v.b) = (u.b + u.b + v.t * v.c) - (v.b + v.b + v.t * v.c) := by omega
      rw [this]; exact hd)
    rw [← u.hb, ← v.hb]
    exact emod_eq_of_dvd hd2
  have ha : u.a = v.a := by
    have h := congrArg Elem.a hsq
    change (u.a + u.a + u.t * u.b + triI u.t * u.c) % (m : Int) =
      (v.a + v.a + v.t * v.b + triI v.t * v.c) % (m : Int) at h
    rw [ht, hc, hb] at h
    have hd := dvd_sub_of_emod_eq h
    have hd2 : (m : Int) ∣ (u.a - v.a) := dvd_of_dvd_two_mul m hodd (by
      have : 2 * (u.a - v.a) = (u.a + u.a + v.t * v.b + triI v.t * v.c) -
        (v.a + v.a + v.t * v.b + triI v.t * v.c) := by omega
      rw [this]; exact hd)
    rw [← u.ha, ← v.ha]
    exact emod_eq_of_dvd hd2
  exact Elem.ext ha hb hc ht

/-- Unique right 3-AP midpoint in `G(m)`: `mid m x z = x * sqRoot (x⁻¹ * z)`. -/
@[expose] public def mid (m : Nat) (x z : Elem m) : Elem m :=
  mul m x (sqRoot m (mul m (inv m x) z))

/-- Right 3-term arithmetic progression predicate `(x, y, z)` in `G(m)` (allowing step `g = 1`). -/
@[expose] public def IsRight3AP (m : Nat) (x y z : Elem m) : Prop :=
  ∃ g : Elem m, y = mul m x g ∧ z = mul m y g

/-- Exact characterization: `(x, y, z)` is a right 3-AP in `G(m)` iff `y = mid m x z`. -/
public theorem isRight3AP_iff_mid (m : Nat) (hodd : m % 2 = 1) (x y z : Elem m) :
    IsRight3AP m x y z ↔ y = mid m x z := by
  constructor
  · rintro ⟨g, hy, hz⟩
    have hsq : mul m g g = mul m (inv m x) z := by
      rw [hz, hy, mul_assoc m hodd x g g,
          ← mul_assoc m hodd (inv m x) x (mul m g g),
          mul_left_inv m hodd x, one_mul m]
    have hg : g = sqRoot m (mul m (inv m x) z) := by
      apply sq_inj m hodd
      rw [hsq, sqRoot_sq m hodd]
    rw [hy, hg]; rfl
  · intro hy
    refine ⟨sqRoot m (mul m (inv m x) z), hy, ?_⟩
    rw [hy, mid, mul_assoc m hodd, sqRoot_sq m hodd,
        ← mul_assoc m hodd, mul_right_inv m x, one_mul m]

/-- Clean coordinate criterion for a product in `G(m)` (`m` odd), eliminating `% m` and `triI`. -/
private theorem mul_mkElem_eq (m : Nat) (hodd : m % 2 = 1)
    {a1 b1 c1 t1 a2 b2 c2 t2 a3 b3 c3 t3 : Int}
    (ha : (m : Int) ∣ (2 * (a1 + a2 + t1 * b2 - a3) + t1 * (t1 - 1) * c2))
    (hb : (m : Int) ∣ (b1 + b2 + t1 * c2 - b3))
    (hc : (m : Int) ∣ (c1 + c2 - c3))
    (ht : (m : Int) ∣ (t1 + t2 - t3)) :
    mul m (mkElem m a1 b1 c1 t1) (mkElem m a2 b2 c2 t2) = mkElem m a3 b3 c3 t3 := by
  apply Elem.ext
  · change (a1 % (m : Int) + a2 % (m : Int) + t1 % (m : Int) * (b2 % (m : Int)) +
        triI (t1 % (m : Int)) * (c2 % (m : Int))) % (m : Int) = a3 % (m : Int)
    apply emod_eq_of_dvd
    have hred : (m : Int) ∣ (
      (a1 % (m : Int) + a2 % (m : Int) + t1 % (m : Int) * (b2 % (m : Int)) +
        triI (t1 % (m : Int)) * (c2 % (m : Int))) -
      (a1 + a2 + t1 * b2 + triI t1 * c2)) :=
      dvd_add_congr
        (dvd_add_congr (dvd_add_congr (dvd_mod_sub m a1) (dvd_mod_sub m a2))
          (dvd_mul_congr (dvd_mod_sub m t1) (dvd_mod_sub m b2)))
        (dvd_mul_congr (dvd_triI_mod m hodd t1) (dvd_mod_sub m c2))
    have hcore : (m : Int) ∣ ((a1 + a2 + t1 * b2 + triI t1 * c2) - a3) := by
      apply dvd_of_dvd_two_mul m hodd
      have htc : 2 * (triI t1 * c2) = t1 * (t1 - 1) * c2 := by
        rw [← Int.mul_assoc, two_mul_triI]
      have heq : 2 * ((a1 + a2 + t1 * b2 + triI t1 * c2) - a3) =
          2 * (a1 + a2 + t1 * b2 - a3) + t1 * (t1 - 1) * c2 := by omega
      rw [heq]; exact ha
    obtain ⟨q1, hq1⟩ := hred
    obtain ⟨q2, hq2⟩ := hcore
    refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega
  · change (b1 % (m : Int) + b2 % (m : Int) + t1 % (m : Int) * (c2 % (m : Int))) % (m : Int) =
      b3 % (m : Int)
    apply emod_eq_of_dvd
    have hred := dvd_add_congr (dvd_add_congr (dvd_mod_sub m b1) (dvd_mod_sub m b2))
      (dvd_mul_congr (dvd_mod_sub m t1) (dvd_mod_sub m c2))
    obtain ⟨q1, hq1⟩ := hred
    obtain ⟨q2, hq2⟩ := hb
    refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega
  · change (c1 % (m : Int) + c2 % (m : Int)) % (m : Int) = c3 % (m : Int)
    apply emod_eq_of_dvd
    have hred := dvd_add_congr (dvd_mod_sub m c1) (dvd_mod_sub m c2)
    obtain ⟨q1, hq1⟩ := hred
    obtain ⟨q2, hq2⟩ := hc
    refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega
  · change (t1 % (m : Int) + t2 % (m : Int)) % (m : Int) = t3 % (m : Int)
    apply emod_eq_of_dvd
    have hred := dvd_add_congr (dvd_mod_sub m t1) (dvd_mod_sub m t2)
    obtain ⟨q1, hq1⟩ := hred
    obtain ⟨q2, hq2⟩ := ht
    refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega

/-- Explicit canonical midpoint witnesses in `G(m)` for odd `m`, written in terms of `hPow m k = h^k`. -/
@[expose] public def midU (m : Nat) : Elem m :=
  mkElem m 0 0 0 (hPow m 1)

@[expose] public def midV (m : Nat) : Elem m :=
  mkElem m 0 0 (hPow m 1) 0

@[expose] public def midGW (m : Nat) : Elem m :=
  mkElem m (5 * hPow m 4) (-(3 * hPow m 3)) (hPow m 1) (-hPow m 1)

@[expose] public def midW (m : Nat) : Elem m :=
  mkElem m (-hPow m 4) (hPow m 3) (hPow m 1) (hPow m 1)

@[expose] public def midP (m : Nat) : Elem m :=
  mkElem m (-(3 * hPow m 7)) (hPow m 5) (hPow m 2) (hPow m 2)

@[expose] public def midGQ (m : Nat) : Elem m :=
  mkElem m (hPow m 4) (-(3 * hPow m 5)) (hPow m 2) (-hPow m 2)

@[expose] public def midQ (m : Nat) : Elem m :=
  mkElem m (-hPow m 6) (hPow m 5) (hPow m 2) (hPow m 2)

private theorem two_h_mul_hPow (m : Nat) (k : Nat) :
    2 * halfI m * hPow m k = 2 * hPow m (k + 1) := by
  rw [Int.mul_assoc, halfI_mul_hPow]

/-- Helper: `mid m (one m) (xGen m) = midU m`. -/
public theorem mid_e_x_eq (m : Nat) (hodd : m % 2 = 1) :
    mid m (one m) (xGen m) = midU m := by
  symm
  rw [← isRight3AP_iff_mid m hodd]
  refine ⟨midU m, (one_mul m (midU m)).symm, ?_⟩
  have h2h : 2 * halfI m = (m : Int) + 1 := two_mul_halfI m hodd
  have h1 : hPow m 1 = halfI m := (halfI_eq_hPow1 m).symm
  symm
  apply mul_mkElem_eq m hodd
  · exact ⟨0, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by rw [h1]; omega⟩

/-- Helper: `mid m (one m) (yGen m) = midV m`. -/
public theorem mid_e_y_eq (m : Nat) (hodd : m % 2 = 1) :
    mid m (one m) (yGen m) = midV m := by
  symm
  rw [← isRight3AP_iff_mid m hodd]
  refine ⟨midV m, (one_mul m (midV m)).symm, ?_⟩
  have h2h : 2 * halfI m = (m : Int) + 1 := two_mul_halfI m hodd
  have h1 : hPow m 1 = halfI m := (halfI_eq_hPow1 m).symm
  symm
  apply mul_mkElem_eq m hodd
  · exact ⟨0, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by rw [h1]; omega⟩
  · exact ⟨0, by omega⟩

/-- Helper: `mid m (xGen m) (yGen m) = midW m`. -/
public theorem mid_x_y_eq (m : Nat) (hodd : m % 2 = 1) :
    mid m (xGen m) (yGen m) = midW m := by
  have hM : (m : Int) = 2 * halfI m - 1 := by
    have := two_mul_halfI m hodd; omega
  have h1 : hPow m 1 = halfI m := (halfI_eq_hPow1 m).symm
  symm
  rw [← isRight3AP_iff_mid m hodd]
  refine ⟨midGW m, ?_, ?_⟩
  · -- xGen * midGW = midW
    symm
    apply mul_mkElem_eq m hodd
    · refine ⟨6 * hPow m 3, ?_⟩
      rw [hM, Int.sub_mul, Int.one_mul,
          show 2 * halfI m * (6 * hPow m 3) = 6 * (2 * halfI m * hPow m 3) by ac_rfl,
          two_h_mul_hPow]
      dsimp only [Nat.reduceAdd]; omega
    · refine ⟨-(2 * hPow m 2 + hPow m 1), ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, Int.mul_add,
          show 2 * halfI m * (2 * hPow m 2) = 2 * (2 * halfI m * hPow m 2) by ac_rfl,
          two_h_mul_hPow, two_h_mul_hPow]
      dsimp only [Nat.reduceAdd]; omega
    · exact ⟨0, by omega⟩
    · refine ⟨-1, ?_⟩; rw [h1, hM]; omega
  · -- midW * midGW = yGen
    symm
    apply mul_mkElem_eq m hodd
    · refine ⟨hPow m 3 + hPow m 2, ?_⟩
      rw [hM, Int.sub_mul, Int.one_mul, Int.mul_add, two_h_mul_hPow, two_h_mul_hPow]
      have p1 : hPow m 1 * -(3 * hPow m 3) = -(3 * hPow m 4) := by
        rw [Int.mul_neg, show hPow m 1 * (3 * hPow m 3) = 3 * (hPow m 1 * hPow m 3) by ac_rfl,
            hPow_mul]
      have p2 : hPow m 1 * (hPow m 1 - 1) * hPow m 1 = hPow m 3 - hPow m 2 := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, hPow_mul, hPow_mul]
      rw [p1, p2]; dsimp only [Nat.reduceAdd]; omega
    · refine ⟨-hPow m 2, ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, two_h_mul_hPow, hPow_mul]
      dsimp only [Nat.reduceAdd]; omega
    · refine ⟨1, ?_⟩; rw [h1, hM]; omega
    · exact ⟨0, by omega⟩

/-- Helper: `mid m (one m) (midW m) = midP m`. -/
public theorem mid_e_w_eq (m : Nat) (hodd : m % 2 = 1) :
    mid m (one m) (midW m) = midP m := by
  have hM : (m : Int) = 2 * halfI m - 1 := by
    have := two_mul_halfI m hodd; omega
  symm
  rw [← isRight3AP_iff_mid m hodd]
  refine ⟨midP m, (one_mul m (midP m)).symm, ?_⟩
  symm
  apply mul_mkElem_eq m hodd
  · refine ⟨-(5 * hPow m 6 + 2 * hPow m 5 + hPow m 4), ?_⟩
    rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add,
        show 2 * halfI m * (5 * hPow m 6) = 5 * (2 * halfI m * hPow m 6) by ac_rfl,
        show 2 * halfI m * (2 * hPow m 5) = 2 * (2 * halfI m * hPow m 5) by ac_rfl,
        two_h_mul_hPow, two_h_mul_hPow, two_h_mul_hPow]
    have p1 : hPow m 2 * hPow m 5 = hPow m 7 := hPow_mul m 2 5
    have p2 : hPow m 2 * (hPow m 2 - 1) * hPow m 2 = hPow m 6 - hPow m 4 := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul, hPow_mul, hPow_mul]
    rw [p1, p2]; dsimp only [Nat.reduceAdd]; omega
  · refine ⟨hPow m 4 + hPow m 3, ?_⟩
    rw [hM, Int.sub_mul, Int.one_mul, Int.mul_add,
        two_h_mul_hPow, two_h_mul_hPow, hPow_mul]
    dsimp only [Nat.reduceAdd]; omega
  · refine ⟨hPow m 1, ?_⟩
    rw [hM, Int.sub_mul, Int.one_mul, two_h_mul_hPow]; dsimp only [Nat.reduceAdd]; omega
  · refine ⟨hPow m 1, ?_⟩
    rw [hM, Int.sub_mul, Int.one_mul, two_h_mul_hPow]; dsimp only [Nat.reduceAdd]; omega

/-- Helper: `mid m (midU m) (midV m) = midQ m`. -/
public theorem mid_u_v_eq (m : Nat) (hodd : m % 2 = 1) :
    mid m (midU m) (midV m) = midQ m := by
  have hM : (m : Int) = 2 * halfI m - 1 := by
    have := two_mul_halfI m hodd; omega
  symm
  rw [← isRight3AP_iff_mid m hodd]
  refine ⟨midGQ m, ?_, ?_⟩
  · -- midU * midGQ = midQ
    symm
    apply mul_mkElem_eq m hodd
    · refine ⟨-(2 * hPow m 5 + hPow m 4 - hPow m 3), ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul,
          Int.mul_sub (2 * halfI m), Int.mul_add (2 * halfI m),
          show 2 * halfI m * (2 * hPow m 5) = 2 * (2 * halfI m * hPow m 5) by ac_rfl,
          two_h_mul_hPow, two_h_mul_hPow, two_h_mul_hPow]
      have p1 : hPow m 1 * -(3 * hPow m 5) = -(3 * hPow m 6) := by
        rw [Int.mul_neg, show hPow m 1 * (3 * hPow m 5) = 3 * (hPow m 1 * hPow m 5) by ac_rfl,
            hPow_mul]
      have p2 : hPow m 1 * (hPow m 1 - 1) * hPow m 2 = hPow m 4 - hPow m 3 := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, hPow_mul, hPow_mul, hPow_mul]
      rw [p1, p2]; dsimp only [Nat.reduceAdd]; omega
    · refine ⟨-(2 * hPow m 4 + hPow m 3), ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, Int.mul_add,
          show 2 * halfI m * (2 * hPow m 4) = 2 * (2 * halfI m * hPow m 4) by ac_rfl,
          two_h_mul_hPow, two_h_mul_hPow, hPow_mul]
      dsimp only [Nat.reduceAdd]; omega
    · exact ⟨0, by omega⟩
    · refine ⟨-hPow m 1, ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, two_h_mul_hPow]
      dsimp only [Nat.reduceAdd]; omega
  · -- midQ * midGQ = midV
    symm
    apply mul_mkElem_eq m hodd
    · refine ⟨-(3 * hPow m 6 + 2 * hPow m 5 + hPow m 4), ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add,
          show 2 * halfI m * (3 * hPow m 6) = 3 * (2 * halfI m * hPow m 6) by ac_rfl,
          show 2 * halfI m * (2 * hPow m 5) = 2 * (2 * halfI m * hPow m 5) by ac_rfl,
          two_h_mul_hPow, two_h_mul_hPow, two_h_mul_hPow]
      have p1 : hPow m 2 * -(3 * hPow m 5) = -(3 * hPow m 7) := by
        rw [Int.mul_neg, show hPow m 2 * (3 * hPow m 5) = 3 * (hPow m 2 * hPow m 5) by ac_rfl,
            hPow_mul]
      have p2 : hPow m 2 * (hPow m 2 - 1) * hPow m 2 = hPow m 6 - hPow m 4 := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, hPow_mul, hPow_mul]
      rw [p1, p2]; dsimp only [Nat.reduceAdd]; omega
    · refine ⟨-hPow m 4, ?_⟩
      rw [Int.mul_neg (m : Int), hM, Int.sub_mul, Int.one_mul, two_h_mul_hPow, hPow_mul]
      dsimp only [Nat.reduceAdd]; omega
    · refine ⟨hPow m 1, ?_⟩
      rw [hM, Int.sub_mul, Int.one_mul, two_h_mul_hPow]; dsimp only [Nat.reduceAdd]; omega
    · exact ⟨0, by omega⟩

/-- **Exact Universal `1/128` Left Self-Distributivity Obstruction.**
For EVERY odd integer `m ≥ 3`, letting `e = (0,0,0,0)`, `x = (0,0,0,1)`, `y = (0,0,1,0)`,
the two iterated midpoints `q = mid(mid(e, x), mid(e, y))` and `p = mid(e, mid(x, y))`
satisfy the exact universal dyadic congruence `128 * (q.a - p.a) ≡ 1 (mod m)`. -/
public theorem exact_128_obstruction (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (128 * ((mid m (mid m (one m) (xGen m)) (mid m (one m) (yGen m))).a -
            (mid m (one m) (mid m (xGen m) (yGen m))).a)) % (m : Int) = 1 := by
  rw [mid_e_x_eq m hodd, mid_e_y_eq m hodd, mid_x_y_eq m hodd,
      mid_e_w_eq m hodd, mid_u_v_eq m hodd]
  have hM : (m : Int) = 2 * halfI m - 1 := by
    have := two_mul_halfI m hodd; omega
  have h1 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [← h1]
  apply emod_eq_of_dvd
  change (m : Int) ∣ (128 * ((-hPow m 6) % (m : Int) - (-(3 * hPow m 7)) % (m : Int)) - 1)
  have hred : (m : Int) ∣ (128 * ((-hPow m 6) % (m : Int) - (-(3 * hPow m 7)) % (m : Int)) -
      128 * ((-hPow m 6) - (-(3 * hPow m 7)))) := by
    have hsub : (m : Int) ∣ (((-hPow m 6) % (m : Int) - (-(3 * hPow m 7)) % (m : Int)) -
        ((-hPow m 6) - (-(3 * hPow m 7)))) := by
      obtain ⟨q1, hq1⟩ := dvd_mod_sub m (-hPow m 6)
      obtain ⟨q2, hq2⟩ := dvd_mod_sub m (-(3 * hPow m 7))
      refine ⟨q1 - q2, ?_⟩; rw [Int.mul_sub]; omega
    obtain ⟨q, hq⟩ := hsub
    refine ⟨128 * q, ?_⟩
    have : (m : Int) * (128 * q) = 128 * ((m : Int) * q) := by ac_rfl
    rw [this, ← hq]
    exact (Int.mul_sub 128 _ _).symm
  have hcore : (m : Int) ∣ (128 * ((-hPow m 6) - (-(3 * hPow m 7))) - 1) := by
    refine ⟨192 * hPow m 6 + 32 * hPow m 5 + 16 * hPow m 4 + 8 * hPow m 3 +
            4 * hPow m 2 + 2 * hPow m 1 + 1, ?_⟩
    have h1' : hPow m 1 = halfI m := (halfI_eq_hPow1 m).symm
    rw [hM, Int.sub_mul, Int.one_mul,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_one,
        show 2 * halfI m * (192 * hPow m 6) = 192 * (2 * halfI m * hPow m 6) by ac_rfl,
        show 2 * halfI m * (32 * hPow m 5) = 32 * (2 * halfI m * hPow m 5) by ac_rfl,
        show 2 * halfI m * (16 * hPow m 4) = 16 * (2 * halfI m * hPow m 4) by ac_rfl,
        show 2 * halfI m * (8 * hPow m 3) = 8 * (2 * halfI m * hPow m 3) by ac_rfl,
        show 2 * halfI m * (4 * hPow m 2) = 4 * (2 * halfI m * hPow m 2) by ac_rfl,
        show 2 * halfI m * (2 * hPow m 1) = 2 * (2 * halfI m * hPow m 1) by ac_rfl,
        two_h_mul_hPow, two_h_mul_hPow, two_h_mul_hPow,
        two_h_mul_hPow, two_h_mul_hPow, two_h_mul_hPow, ← h1']
    dsimp only [Nat.reduceAdd]; omega
  obtain ⟨q1, hq1⟩ := hred
  obtain ⟨q2, hq2⟩ := hcore
  refine ⟨q1 + q2, ?_⟩; rw [Int.mul_add]; omega

/-- Left self-distributivity fails in `G(m)` for EVERY odd `m ≥ 3`. -/
public theorem mid_not_left_self_distrib (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    mid m (mid m (one m) (xGen m)) (mid m (one m) (yGen m)) ≠
    mid m (one m) (mid m (xGen m) (yGen m)) := by
  intro heq
  have h128 := exact_128_obstruction m hm hodd
  rw [heq] at h128
  have h0 : (128 * ((mid m (one m) (mid m (xGen m) (yGen m))).a -
      (mid m (one m) (mid m (xGen m) (yGen m))).a)) % (m : Int) = 0 := by
    have : (mid m (one m) (mid m (xGen m) (yGen m))).a -
        (mid m (one m) (mid m (xGen m) (yGen m))).a = 0 := by omega
    rw [this]; simp
  omega

/-! ## Universal Abstract Group & Nilpotency-Class-≤-2 Framework -/

/-- Minimal zero-Mathlib structure of an arbitrary group `H` (finite or infinite, odd or even). -/
public structure GroupStruct (H : Type) where
  mul : H → H → H
  one : H
  inv : H → H
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one

/-- Right 3-term arithmetic progression `(x, y, z)` in an arbitrary group `H`. -/
@[expose] public def IsRight3AP_Grp {H : Type} (G : GroupStruct H) (x y z : H) : Prop :=
  ∃ g : H, y = G.mul x g ∧ z = G.mul y g

/-- Exact midpoint equation in ANY group `H`: `(x, y, z)` is a right 3-AP iff `y * x⁻¹ * y = z`. -/
public theorem isRight3AP_grp_iff {H : Type} (G : GroupStruct H) (x y z : H) :
    IsRight3AP_Grp G x y z ↔ G.mul (G.mul y (G.inv x)) y = z := by
  constructor
  · rintro ⟨g, hy, hz⟩
    rw [hz, hy, G.mul_assoc (G.mul x g) (G.inv x) (G.mul x g),
        ← G.mul_assoc (G.inv x) x g, G.inv_mul, G.one_mul]
  · intro heq
    refine ⟨G.mul (G.inv x) y, ?_, ?_⟩
    · rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    · rw [← G.mul_assoc, heq]

/-- Group commutator `[x, y] = x⁻¹ y⁻¹ x y` in `H`. -/
@[expose] public def grpComm {H : Type} (G : GroupStruct H) (x y : H) : H :=
  G.mul (G.mul (G.mul (G.inv x) (G.inv y)) x) y

/-- Nilpotency class `≤ 2`: every commutator `[x, y]` is central in `H`. -/
@[expose] public def IsClass2 {H : Type} (G : GroupStruct H) : Prop :=
  ∀ x y z : H, G.mul (grpComm G x y) z = G.mul z (grpComm G x y)

/-- Abelian group: `x * y = y * x` for all `x, y ∈ H`. -/
@[expose] public def IsAbelian {H : Type} (G : GroupStruct H) : Prop :=
  ∀ x y : H, G.mul x y = G.mul y x

/-- Every abelian group has nilpotency class `≤ 2`. -/
public theorem isClass2_of_isAbelian {H : Type} (G : GroupStruct H) (hab : IsAbelian G) :
    IsClass2 G := by
  intro x y z
  exact hab (grpComm G x y) z

/-- Helper: inverse of a product `(a * b)⁻¹ = b⁻¹ * a⁻¹`. -/
private theorem grp_mul_inv_rev {H : Type} (G : GroupStruct H) (a b : H) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.inv (G.mul a b)) (G.mul a b) = G.one := G.inv_mul _
  have h3 : G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) =
      G.inv (G.mul a b) := by
    have h4 : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
      rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a), G.mul_inv, G.one_mul, G.mul_inv]
    rw [h4, G.mul_one]
  rw [← G.mul_assoc, h1, G.one_mul] at h3
  exact h3.symm

/-- Helper: double inverse `(a⁻¹)⁻¹ = a`. -/
private theorem grp_inv_inv {H : Type} (G : GroupStruct H) (a : H) :
    G.inv (G.inv a) = a := by
  have h : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.inv (G.inv a) := by
    rw [G.inv_mul, G.mul_one]
  rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h
  exact h.symm

/-- **The Four-Line Universal Class-2 Midpoint Identity:**
In EVERY group `H` of nilpotency class `≤ 2` (of ANY order, finite or infinite, odd or even!),
for ALL `q, u ∈ H`:
`(q * u⁻¹ * q)² = q² * (u²)⁻¹ * q²`. -/
public theorem class2_mid_sq_law {H : Type} (G : GroupStruct H) (hc2 : IsClass2 G) (q u : H) :
    G.mul (G.mul (G.mul q (G.inv u)) q) (G.mul (G.mul q (G.inv u)) q) =
    G.mul (G.mul (G.mul q q) (G.inv (G.mul u u))) (G.mul q q) := by
  let ui := G.inv u
  let d := grpComm G ui q
  have hq_ui_d : G.mul (G.mul q ui) d = G.mul ui q := by
    show G.mul (G.mul q ui) (G.mul (G.mul (G.mul (G.inv ui) (G.inv q)) ui) q) = G.mul ui q
    have hiu : G.inv ui = u := grp_inv_inv G u
    rw [hiu]
    rw [← G.mul_assoc (G.mul q ui) (G.mul (G.mul u (G.inv q)) ui) q,
        ← G.mul_assoc (G.mul q ui) (G.mul u (G.inv q)) ui,
        G.mul_assoc q ui (G.mul u (G.inv q)),
        ← G.mul_assoc ui u (G.inv q),
        G.inv_mul, G.one_mul, G.mul_inv, G.one_mul]
  have hd_cent : ∀ z, G.mul d z = G.mul z d := hc2 ui q
  have hinv_uu : G.inv (G.mul u u) = G.mul ui ui := grp_mul_inv_rev G u u
  have hqui : G.mul q ui = G.mul (G.mul ui q) (G.inv d) := by
    rw [← hq_ui_d, G.mul_assoc, G.mul_inv, G.mul_one]
  have hlhs : G.mul (G.mul (G.mul q ui) q) (G.mul (G.mul q ui) q) =
      G.mul (G.mul (G.mul q (G.mul ui q)) (G.mul q ui)) q := by
    rw [← G.mul_assoc (G.mul (G.mul q ui) q) (G.mul q ui) q,
        G.mul_assoc q ui q]
  rw [hlhs, hinv_uu]
  have hmid : G.mul (G.mul (G.mul q (G.mul (G.mul q ui) d)) (G.mul (G.mul ui q) (G.inv d))) q =
      G.mul (G.mul (G.mul q q) (G.mul ui ui)) (G.mul q q) := by
    have h1 : G.mul q (G.mul (G.mul q ui) d) = G.mul (G.mul (G.mul q q) ui) d := by
      rw [← G.mul_assoc, ← G.mul_assoc]
    rw [h1, G.mul_assoc (G.mul (G.mul q q) ui) d (G.mul (G.mul ui q) (G.inv d)),
        ← G.mul_assoc d (G.mul ui q) (G.inv d),
        hd_cent (G.mul ui q),
        G.mul_assoc (G.mul ui q) d (G.inv d),
        G.mul_inv, G.mul_one,
        G.mul_assoc (G.mul (G.mul q q) ui) (G.mul ui q) q,
        G.mul_assoc ui q q,
        ← G.mul_assoc (G.mul (G.mul q q) ui) ui (G.mul q q),
        G.mul_assoc (G.mul q q) ui ui]
  rw [← hqui] at hmid
  rw [hq_ui_d] at hmid
  exact hmid

/-- Left translation in ANY group preserves `IsRight3AP_Grp`. -/
private theorem isRight3AP_grp_left_mul {H : Type} (G : GroupStruct H) (c x y z : H) :
    IsRight3AP_Grp G x y z → IsRight3AP_Grp G (G.mul c x) (G.mul c y) (G.mul c z) := by
  rintro ⟨g, hy, hz⟩
  exact ⟨g, by rw [hy, G.mul_assoc], by rw [hz, G.mul_assoc]⟩

/-- **Positive Contrast Theorem (Class-≤-2 Midpoint Self-Distributivity):**
In ANY group `H` of nilpotency class `≤ 2` whose right 3-AP midpoints are unique,
right 3-AP midpoints ALWAYS satisfy left self-distributivity: for ANY `e, x, y, u, v, w, p, q ∈ H`,
if `(e, u, x)`, `(e, v, y)`, `(x, w, y)`, `(e, p, w)`, and `(u, q, v)` are all right 3-APs,
then `p = q`. -/
public theorem class2_left_self_distrib {H : Type} (G : GroupStruct H) (hc2 : IsClass2 G)
    (huniq : ∀ a b1 b2 c : H, IsRight3AP_Grp G a b1 c → IsRight3AP_Grp G a b2 c → b1 = b2)
    {e x y u v w p q : H}
    (hu : IsRight3AP_Grp G e u x)
    (hv : IsRight3AP_Grp G e v y)
    (hw : IsRight3AP_Grp G x w y)
    (hp : IsRight3AP_Grp G e p w)
    (hq : IsRight3AP_Grp G u q v) :
    p = q := by
  let ei := G.inv e
  let x' := G.mul ei x
  let y' := G.mul ei y
  let u' := G.mul ei u
  let v' := G.mul ei v
  let w' := G.mul ei w
  let p' := G.mul ei p
  let q' := G.mul ei q
  have he' : G.mul ei e = G.one := G.inv_mul e
  have hu' : IsRight3AP_Grp G G.one u' x' := he' ▸ isRight3AP_grp_left_mul G ei e u x hu
  have hv' : IsRight3AP_Grp G G.one v' y' := he' ▸ isRight3AP_grp_left_mul G ei e v y hv
  have hw' : IsRight3AP_Grp G x' w' y' := isRight3AP_grp_left_mul G ei x w y hw
  have hp' : IsRight3AP_Grp G G.one p' w' := he' ▸ isRight3AP_grp_left_mul G ei e p w hp
  have hq' : IsRight3AP_Grp G u' q' v' := isRight3AP_grp_left_mul G ei u q v hq
  have hinv1 : G.inv G.one = G.one := by
    have h := G.mul_inv G.one; rw [G.one_mul] at h; exact h
  have eu : G.mul u' u' = x' := by
    have h := (isRight3AP_grp_iff G G.one u' x').mp hu'
    rw [hinv1, G.mul_one] at h; exact h
  have ev : G.mul v' v' = y' := by
    have h := (isRight3AP_grp_iff G G.one v' y').mp hv'
    rw [hinv1, G.mul_one] at h; exact h
  have eqv : G.mul (G.mul q' (G.inv u')) q' = v' :=
    (isRight3AP_grp_iff G u' q' v').mp hq'
  have hlaw := class2_mid_sq_law G hc2 q' u'
  rw [eqv, ev, eu] at hlaw
  have hq2_ap : IsRight3AP_Grp G x' (G.mul q' q') y' :=
    (isRight3AP_grp_iff G x' (G.mul q' q') y').mpr hlaw.symm
  have hq2_eq_w' : G.mul q' q' = w' := huniq x' (G.mul q' q') w' y' hq2_ap hw'
  have hq'_ap : IsRight3AP_Grp G G.one q' w' := by
    rw [isRight3AP_grp_iff, hinv1, G.mul_one]; exact hq2_eq_w'
  have hpq' : p' = q' := huniq G.one p' q' w' hp' hq'_ap
  have hres := congrArg (G.mul e) hpq'
  dsimp only [p', q'] at hres
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_inv, G.one_mul, G.one_mul] at hres
  exact hres

/-- **MAIN THEOREM (Universal Step-3 Baer Impossibility Against ALL Class-≤-2 Groups):**
For EVERY odd integer `m ≥ 3` and EVERY group `H` of nilpotency class `≤ 2` (finite OR infinite,
odd OR even order — including ALL abelian groups AND ALL Heisenberg / class-2 nilpotent groups!),
there exists NO bijection `Φ : Elem m → H` preserving right 3-term arithmetic progressions! -/
public theorem no_right3AP_bijection_to_class2
    (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {H : Type} (G : GroupStruct H) (hc2 : IsClass2 G)
    (Φ : Elem m → H) (Ψ : H → Elem m)
    (hleft : ∀ x, Ψ (Φ x) = x) (hright : ∀ y, Φ (Ψ y) = y)
    (hpres : ∀ x y z : Elem m, IsRight3AP m x y z ↔ IsRight3AP_Grp G (Φ x) (Φ y) (Φ z)) :
    False := by
  have huniq : ∀ a b1 b2 c : H, IsRight3AP_Grp G a b1 c → IsRight3AP_Grp G a b2 c → b1 = b2 := by
    intro a b1 b2 c h1 h2
    have h1' : IsRight3AP m (Ψ a) (Ψ b1) (Ψ c) := by
      rw [hpres, hright, hright, hright]; exact h1
    have h2' : IsRight3AP m (Ψ a) (Ψ b2) (Ψ c) := by
      rw [hpres, hright, hright, hright]; exact h2
    have e1 := (isRight3AP_iff_mid m hodd _ _ _).mp h1'
    have e2 := (isRight3AP_iff_mid m hodd _ _ _).mp h2'
    have hψ : Ψ b1 = Ψ b2 := e1.trans e2.symm
    have := congrArg Φ hψ
    rw [hright, hright] at this
    exact this
  let e := one m
  let x := xGen m
  let y := yGen m
  let u := mid m e x
  let v := mid m e y
  let w := mid m x y
  let p := mid m e w
  let q := mid m u v
  have hu : IsRight3AP_Grp G (Φ e) (Φ u) (Φ x) :=
    (hpres e u x).mp ((isRight3AP_iff_mid m hodd e u x).mpr rfl)
  have hv : IsRight3AP_Grp G (Φ e) (Φ v) (Φ y) :=
    (hpres e v y).mp ((isRight3AP_iff_mid m hodd e v y).mpr rfl)
  have hw : IsRight3AP_Grp G (Φ x) (Φ w) (Φ y) :=
    (hpres x w y).mp ((isRight3AP_iff_mid m hodd x w y).mpr rfl)
  have hp : IsRight3AP_Grp G (Φ e) (Φ p) (Φ w) :=
    (hpres e p w).mp ((isRight3AP_iff_mid m hodd e p w).mpr rfl)
  have hq : IsRight3AP_Grp G (Φ u) (Φ q) (Φ v) :=
    (hpres u q v).mp ((isRight3AP_iff_mid m hodd u q v).mpr rfl)
  have hΦpq : Φ p = Φ q := class2_left_self_distrib G hc2 huniq hu hv hw hp hq
  have hpq : p = q := by
    have := congrArg Ψ hΦpq
    rw [hleft, hleft] at this
    exact this
  exact mid_not_left_self_distrib m hm hodd hpq.symm

/-- **COROLLARY (Universal Step-3 Baer Impossibility Against ALL Abelian Groups):**
For EVERY odd `m ≥ 3` and EVERY abelian group `A` (including `(ℤ/mℤ)^4`, `(ℤ/pℤ)^4`, or any
abelian group of any order), NO bijection `Φ : Elem m → A` preserves right 3-APs! -/
public theorem no_right3AP_bijection_to_abelian
    (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {A : Type} (G : GroupStruct A) (hab : IsAbelian G)
    (Φ : Elem m → A) (Ψ : A → Elem m)
    (hleft : ∀ x, Ψ (Φ x) = x) (hright : ∀ y, Φ (Ψ y) = y)
    (hpres : ∀ x y z : Elem m, IsRight3AP m x y z ↔ IsRight3AP_Grp G (Φ x) (Φ y) (Φ z)) :
    False :=
  no_right3AP_bijection_to_class2 m hm hodd G (isClass2_of_isAbelian G hab) Φ Ψ hleft hright hpres

/-! ## Non-Vacuity & Structural Synthesis Witnesses -/

/-- Combined structural theorem for every odd `m ≥ 5` coprime to `6` (e.g., every prime `p ≥ 5`):
`G(m)` simultaneously has:
1. Exact exponent `m` (`g^m = 1` for all `g`, matching `(ℤ/mℤ)^4` element-order-wise when `m` is prime),
2. Exact nilpotency class `3` (strictly > 2 and ≤ 3),
3. Universal `1/128` left self-distributivity defect, and
4. Complete impossibility of any right-3-AP-preserving bijection to ANY class-≤-2 (or abelian) group. -/
public theorem step3_baer_sharp_boundary
    (m : Nat) (hm : 5 ≤ m) (hodd : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    (∀ g : Elem m, gpow m g m = one m) ∧
    (comm m (comm m (xGen m) (yGen m)) (xGen m) ≠ one m) ∧
    (∀ x y z w : Elem m, comm m (comm m (comm m x y) z) w = one m) ∧
    ((128 * ((mid m (mid m (one m) (xGen m)) (mid m (one m) (yGen m))).a -
             (mid m (one m) (mid m (xGen m) (yGen m))).a)) % (m : Int) = 1) :=
  ⟨gpow_exp m hodd h3,
   nilpotency_class_gt_2 m (by omega) hodd,
   nilpotency_class_le_3 m hodd,
   exact_128_obstruction m (by omega) hodd⟩

/-- Concrete non-vacuity instantiation at the smallest prime `p = 5` (`|G(5)| = 625`, exponent `5`,
matching `(ℤ/5ℤ)^4` in both order and element-order spectrum!). -/
public theorem nonvacuity_p5 :
    (∀ g : Elem 5, gpow 5 g 5 = one 5) ∧
    (comm 5 (comm 5 (xGen 5) (yGen 5)) (xGen 5) ≠ one 5) ∧
    (∀ x y z w : Elem 5, comm 5 (comm 5 (comm 5 x y) z) w = one 5) ∧
    ((128 * ((mid 5 (mid 5 (one 5) (xGen 5)) (mid 5 (one 5) (yGen 5))).a -
             (mid 5 (one 5) (mid 5 (xGen 5) (yGen 5))).a)) % 5 = 1) :=
  step3_baer_sharp_boundary 5 (by decide) (by decide) (by decide)

/-- Concrete non-vacuity instantiation at `p = 7` (`|G(7)| = 2401`, exponent `7`). -/
public theorem nonvacuity_p7 :
    (∀ g : Elem 7, gpow 7 g 7 = one 7) ∧
    (comm 7 (comm 7 (xGen 7) (yGen 7)) (xGen 7) ≠ one 7) ∧
    (∀ x y z w : Elem 7, comm 7 (comm 7 (comm 7 x y) z) w = one 7) ∧
    ((128 * ((mid 7 (mid 7 (one 7) (xGen 7)) (mid 7 (one 7) (yGen 7))).a -
             (mid 7 (one 7) (mid 7 (xGen 7) (yGen 7))).a)) % 7 = 1) :=
  step3_baer_sharp_boundary 7 (by decide) (by decide) (by decide)

end Step3Baer
