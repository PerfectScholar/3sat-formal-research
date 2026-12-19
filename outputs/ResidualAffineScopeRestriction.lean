import ResidualAffineScopes

/-! Carry certified equations through a branch by substitution. -/
namespace CanonicalResidual.AffineScopes

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (assumptions certifies fixEquation)

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict, List.filter_append, List.map_append]

private theorem restrict_prepend_other (f : CNF Nat) {v w : Nat} (different : v ≠ w)
    (p b : Bool) : (prepend v p f).restrict w b = prepend v p (f.restrict w b) := by
  simp [CNF.restrict, prepend, List.filter_map, List.map_map, Function.comp_def,
    different, Ne.symm different]

private theorem restrict_prepend_true (f : CNF Nat) (v : Nat) (b : Bool) :
    (prepend v b f).restrict v b = [] := by
  simp [CNF.restrict, prepend, List.filter_map, Function.comp_def]

private theorem restrict_prepend_false (f : CNF Nat) (v : Nat) (b : Bool) :
    (prepend v (!b) f).restrict v b = f.restrict v b := by
  cases b <;> simp [CNF.restrict, prepend, List.filter_map, List.map_map, Function.comp_def]

private theorem coefficient_cons (xs : List Nat) (x v : Nat) :
    XORSAT.coefficient (x :: xs) v = decide (x = v) + XORSAT.coefficient xs v := rfl

private theorem coefficient_skip (t : Bool) : false+t = t := by cases t <;> rfl

private theorem charge_flip (r t : Bool) (b : Bool) : (!r) + t*b = !(r + t*b) := by
  cases r <;> cases t <;> cases b <;> rfl

private theorem assign_true_charge (r t : Bool) : r + (true+t)*true = (!r) + t*true := by
  cases r <;> cases t <;> rfl

private theorem assign_false_charge (r t : Bool) : r + t*false = r := by
  cases r <;> cases t <;> rfl

theorem clauses_restrict (vs : List Nat) (rhs : Bool) (v : Nat) (b : Bool) :
    (clauses vs rhs).restrict v b =
      clauses (fixEquation v b ⟨vs,rhs⟩).vars (fixEquation v b ⟨vs,rhs⟩).rhs := by
  change (clauses vs rhs).restrict v b =
    clauses (vs.filter (· ≠ v)) (rhs + XORSAT.coefficient vs v * b)
  induction vs generalizing rhs with
  | nil => cases b <;> cases rhs <;> rfl
  | cons x xs ih =>
    simp only [clauses, restrict_append, List.filter_cons, coefficient_cons]
    by_cases same : x = v
    · subst x
      have drop : decide (v ≠ v) = false := by simp
      cases b
      · rw [show true = !false from rfl, restrict_prepend_false, restrict_prepend_true]
        simpa only [drop, Bool.not_false, Bool.false_eq_true, ite_false,
          List.append_nil, assign_false_charge] using ih rhs
      · rw [restrict_prepend_true, show false = !true from rfl, restrict_prepend_false]
        simpa only [drop, decide_true, Bool.false_eq_true, ite_false,
          List.nil_append, assign_true_charge] using ih (!rhs)
    · rw [restrict_prepend_other _ same, restrict_prepend_other _ same, ih rhs, ih (!rhs)]
      have keep : decide (x ≠ v) = true := decide_eq_true same
      have skip : decide (x = v) = false := by simp [same]
      simp only [keep, skip, ite_true, coefficient_skip, clauses, charge_flip]

private theorem assumptions_restrict (r : Clause Nat) (v : Nat) (b : Bool) (miss : (v,b) ∉ r) :
    (assumptions r).restrict v b = assumptions (r.filter (· ≠ (v,!b))) := by
  induction r with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨w,p⟩ := l
    have tail : (v,b) ∉ rest := fun h => miss (List.mem_cons_of_mem _ h)
    have head : (v,b) ≠ (w,p) := fun h => miss (h ▸ List.mem_cons_self)
    have split : assumptions ((w,p) :: rest) = [[(w,!p)]] ++ assumptions rest := rfl
    rw [split, restrict_append, ih tail]
    by_cases different : w ≠ v
    · simp [CNF.restrict, assumptions, different, Ne.symm different]
    · have eq : w = v := Classical.not_not.mp different
      subst w
      cases b <;> cases p <;> simp_all [CNF.restrict, assumptions]

theorem checked_restrict {f : CNF Nat} {e : AffineEquation Nat} (pass : checked f e = true)
    (v : Nat) (b : Bool) : checked (f.restrict v b) (fixEquation v b e) = true := by
  obtain ⟨small, all⟩ := checked_iff.mp pass
  apply checked_iff.mpr ⟨(List.length_filter_le _ _).trans small,?_⟩
  intro r hr
  obtain ⟨q,hq,miss,rfl⟩ := CNF.mem_restrict.mp (clauses_restrict e.vars e.rhs v b ▸ hr)
  have trace := (Probe.scan_trace 2 _ (all q hq)).restrict v b
  rw [restrict_append, assumptions_restrict q v b miss] at trace
  exact Probe.trace_scan 2 _ trace

theorem carried_refutes {f : CNF Nat} {es : XORSAT.System}
    (certified : ∀ e ∈ es, checked f e = true) (no : ¬ XORSAT.Satisfiable es)
    (v : Nat) (b : Bool) :
    (∀ q ∈ es.map (fixEquation v b), checked (f.restrict v b) q = true) ∧
      XORSAT.solve (es.map (fixEquation v b)) = false := by
  constructor
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact checked_restrict (certified e he) v b
  · apply Bool.eq_false_iff.mpr
    intro success
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp success
    exact no ⟨Function.update a v b,fun e he =>
      (AffineCertificate.fix_holds v b e a).mp (model _ (List.mem_map_of_mem he))⟩

open Cslib Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encEq := encAffineEquation encNat
private abbrev encLit := BatchBinary.encLit

private theorem coefficient_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => XORSAT.coefficient p.1 p.2)
      (encPair encNames encNat) encBool := by
  have bits : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map fun v => decide (v = p.2))
      (encPair encNames encNat) encBits := by fun_prop
  exact XORSAT.computableInPolyTime_sum.comp bits

set_option maxHeartbeats 2000000 in
theorem fix_poly : ComputableInPolyTime
    (fun p : Literal Nat × AffineEquation Nat => fixEquation p.1.1 p.1.2 p.2)
    (encPair encLit encEq) encEq := by
  let encIn := encPair encLit encEq
  let lit := fst encLit encEq
  let e := snd encLit encEq
  let names := encAffineEquation_vars_polyTime encNat e
  let rhs := encAffineEquation_rhs_polyTime encNat e
  let pair := fst encIn encNat
  let item := snd encIn encNat
  have check : ComputableInPolyTime (fun p : (Literal Nat × AffineEquation Nat) × Nat =>
      decide (p.2 ≠ p.1.1.1)) (encPair encIn encNat) encBool :=
    (bool_not.comp (decide_eq' item pair.fst'.fst')).of_enc_eq
      (fun p => by by_cases h : p.2 = p.1.1.1 <;> simp [h])
  have remaining := filterWithInput (test := fun (p : Literal Nat × AffineEquation Nat) x =>
    decide (x ≠ p.1.1)) names check
  have coefficient := coefficient_poly.comp (names.prod lit.fst')
  have updated := bool_xor.comp (rhs.prod (bool_and' coefficient lit.snd'))
  exact encAffineEquation_mk_polyTime encNat remaining updated

set_option maxHeartbeats 2000000 in
theorem carry_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Literal Nat => p.1.map (fixEquation p.2.1 p.2.2))
    (encPair XORSAT.encoding encLit) XORSAT.encoding := by
  let encIn := encPair XORSAT.encoding encLit
  let tuple := fst encIn encEq
  have step : ComputableInPolyTime (fun p : (XORSAT.System × Literal Nat) × AffineEquation Nat =>
      fixEquation p.1.2.1 p.1.2.2 p.2) (encPair encIn encEq) encEq :=
    fix_poly.comp (tuple.snd'.prod (snd encIn encEq))
  exact mapWithInput (f := fun (p : XORSAT.System × Literal Nat) e => fixEquation p.2.1 p.2.2 e)
    (fst XORSAT.encoding encLit) step

end CanonicalResidual.AffineScopes

#print axioms CanonicalResidual.AffineScopes.checked_restrict
#print axioms CanonicalResidual.AffineScopes.carried_refutes
#print axioms CanonicalResidual.AffineScopes.carry_poly
