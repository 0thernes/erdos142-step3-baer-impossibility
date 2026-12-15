# Statement Fidelity Audit — `Step3Baer`

This audit confirms that every Lean 4 theorem statement in `Step3Baer` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `Elem m` stores canonical representatives modulo `m` (`0 <= coord < m`, `m >= 3`, `m % 2 = 1`), matching `(Z/mZ)^4` with zero division-by-zero or wraparound loopholes.
- `IsRight3AP m x y z` (`exists g, y = mul m x g /\ z = mul m y g`) and `IsRight3AP_Grp G x y z` quantify over an arbitrary `GroupStruct H` satisfying full group axioms and `IsClass2 G` (`[[a,b],c] = 1` for all `a,b,c : H`), ruling out both finite and infinite, odd- and even-order class <= 2 groups.
- Adversarial non-vacuity is explicitly certified: `nonvacuity_p5` and `nonvacuity_p7` exhibit concrete primes `p = 5, 7`, while `abelianZ4_left_self_distrib` confirms that `(Z/mZ)^4` DOES satisfy left self-distributivity under the exact same midpoint definition.
- UT_4(F_2) caps `witness3` (20 elements) and `witness4` (34 elements) check `Nodup`, bounds `< 64`, and universal absence of distinct-element right 3-APs / 4-APs over the verified multiplication table.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Step3Baer.Challenge.exact_128_obstruction_target`
- `Step3Baer.Challenge.no_right3AP_bijection_to_class2_target`
- `Step3Baer.Challenge.step3_baer_sharp_boundary_target`
- `Step3Baer.Challenge.ut4f2_caps_target`
