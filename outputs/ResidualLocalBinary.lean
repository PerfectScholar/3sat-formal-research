import BinaryCoreBarrier
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Exactly when a single ternary row can be shortened relative to a binary context. -/
namespace CanonicalResidual.LocalBinary

open BoundaryStates Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev Lit := Literal Nat
private abbrev flip (l : Lit) : Lit := Std.Sat.Literal.negate l

def probe (base : CNF Nat) (a b c : Lit) : Bool :=
  TwoSAT.solve (base ++ [[flip a],[flip b],[c]])

def shorten (base : CNF Nat) (a b c : Lit) : Option (Clause Nat) :=
  if probe base a b c then
    if probe base a c b then
      if probe base b c a then none else some [b,c]
    else some [a,c]
  else some [a,b]

def Binary (base : CNF Nat) : Prop := ∀ r ∈ base, r.length ≤ 2

theorem probe_iff {base : CNF Nat} (width : Binary base) (a b c : Lit) :
    probe base a b c = true ↔
      ∃ x : Nat → Bool, base.eval x = true ∧
        Literal.eval x a = false ∧ Literal.eval x b = false ∧ Literal.eval x c = true := by
  unfold probe
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have narrow : Binary (base ++ [[flip a],[flip b],[c]]) := by
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact width r old
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
      rcases new with rfl | rfl | rfl <;> simp
  have evaluation (x : Nat → Bool) :
      (base ++ [[flip a],[flip b],[c]] : CNF Nat).eval x = true ↔
        base.eval x = true ∧ Literal.eval x a = false ∧ Literal.eval x b = false ∧ Literal.eval x c = true := by
    simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Bool.and_eq_true]
  constructor
  · rintro ⟨_,x,model⟩
    exact ⟨x,(evaluation x).mp model⟩
  · rintro ⟨x,model⟩
    exact ⟨narrow,x,(evaluation x).mpr model⟩

private theorem pair_sound {base : CNF Nat} (width : Binary base) {a b c : Lit}
    (miss : probe base a b c = false) {x : Nat → Bool} (context : base.eval x = true) :
    Clause.eval x [a,b,c] = Clause.eval x [a,b] := by
  cases av : Literal.eval x a <;> cases bv : Literal.eval x b <;> cases cv : Literal.eval x c <;>
    simp only [Clause.eval_cons,Clause.eval_nil,av,bv,cv,Bool.false_or,Bool.true_or,Bool.or_false]
  have attempted := (probe_iff width a b c).mpr ⟨x,context,av,bv,cv⟩
  simp [miss] at attempted

theorem shorten_spec {base : CNF Nat} (width : Binary base) {a b c : Lit} {r : Clause Nat}
    (selected : shorten base a b c = some r) :
    (r = [a,b] ∨ r = [a,c] ∨ r = [b,c]) ∧
      ∀ x : Nat → Bool, base.eval x = true → Clause.eval x [a,b,c] = r.eval x := by
  unfold shorten at selected
  cases ab : probe base a b c
  · simp only [ab,Bool.false_eq_true,ite_false,Option.some.injEq] at selected
    subst r
    exact ⟨Or.inl rfl,fun _ hx => pair_sound width ab hx⟩
  · cases ac : probe base a c b
    · simp only [ab,ac,ite_true,Bool.false_eq_true,ite_false,Option.some.injEq] at selected
      subst r
      refine ⟨Or.inr (Or.inl rfl),fun x hx => ?_⟩
      simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_comm, Bool.or_left_comm,
          Bool.or_assoc] using (pair_sound width ac hx)
    · cases bc : probe base b c a
      · simp only [ab,ac,bc,ite_true,Bool.false_eq_true,ite_false,Option.some.injEq] at selected
        subst r
        refine ⟨Or.inr (Or.inr rfl),fun x hx => ?_⟩
        simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_comm, Bool.or_left_comm,
            Bool.or_assoc] using (pair_sound width bc hx)
      · simp [ab,ac,bc] at selected

private theorem combined_eval (base : CNF Nat) (a b c : Lit) (x : Nat → Bool) :
    (base ++ [[a,b,c]] : CNF Nat).eval x = true ↔
      base.eval x = true ∧
        (Literal.eval x a = true ∨ Literal.eval x b = true ∨ Literal.eval x c = true) := by
  simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Bool.and_eq_true,Bool.or_eq_true]

private theorem literal_majority (l : Lit) (x y z : Nat → Bool) :
    Literal.eval (fun v => BoundaryStates.majority (x v) (y v) (z v)) l =
      BoundaryStates.majority (Literal.eval x l) (Literal.eval y l) (Literal.eval z l) := by
  rcases l with ⟨v,s⟩
  simp only [Literal.eval]
  cases s <;> cases x v <;> cases y v <;> cases z v <;> simp [BoundaryStates.majority]

theorem no_shortening_not_closed {base : CNF Nat} (width : Binary base) (a b c : Lit)
    (noneFound : shorten base a b c = none) :
    ¬MajorityClosed (fun x => (base ++ [[a,b,c]] : CNF Nat).eval x = true) := by
  have all : probe base a b c = true ∧ probe base a c b = true ∧ probe base b c a = true := by
    cases p : probe base a b c <;> cases q : probe base a c b <;>
      cases r : probe base b c a <;> simp_all [shorten]
  obtain ⟨x,xB,xa,xb,xc⟩ := (probe_iff width a b c).mp all.1
  obtain ⟨y,yB,ya,yc,yb⟩ := (probe_iff width a c b).mp all.2.1
  obtain ⟨z,zB,zb,zc,za⟩ := (probe_iff width b c a).mp all.2.2
  intro closed
  have model := closed x y z ((combined_eval ..).mpr ⟨xB,Or.inr (Or.inr xc)⟩)
    ((combined_eval ..).mpr ⟨yB,Or.inr (Or.inl yb)⟩) ((combined_eval ..).mpr ⟨zB,Or.inl za⟩)
  have fails := (combined_eval ..).mp model |>.2
  simp only [literal_majority,xa,xb,xc,ya,yb,yc,za,zb,zc] at fails
  simp [BoundaryStates.majority] at fails

theorem succeeds_iff_majority {base : CNF Nat} (width : Binary base) (a b c : Lit) :
    (shorten base a b c).isSome = true ↔
      MajorityClosed (fun x => (base ++ [[a,b,c]] : CNF Nat).eval x = true) := by
  cases chosen : shorten base a b c with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    exact no_shortening_not_closed width a b c chosen
  | some r =>
    have spec := shorten_spec width chosen
    have narrow : Binary (base ++ [r]) := by
      intro d used
      rcases List.mem_append.mp used with old | only
      · exact width d old
      · obtain rfl := List.mem_singleton.mp only
        rcases spec.1 with rfl | rfl | rfl <;> simp
    have transfer (x : Nat → Bool) : (base ++ [[a,b,c]] : CNF Nat).eval x =
        (base ++ [r] : CNF Nat).eval x := by
      cases h : base.eval x
      · simp [CNF.eval_append,h]
      · simp only [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,h,Bool.true_and]
        exact spec.2 x h
    simp only [Option.isSome_some,true_iff]
    intro x y z hx hy hz
    rw [transfer]
    exact BinaryCoreSummary.widthTwo_majority _ narrow x y z
      ((transfer x).symm.trans hx) ((transfer y).symm.trans hy) ((transfer z).symm.trans hz)

private abbrev encLit := encPair encNat encBool
private abbrev encRow := encList encLit

abbrev Input := CNF Nat × (Lit × Lit × Lit)
abbrev encInput : Input ↪ List Bool := encPair encCNF (encPair encLit (encPair encLit encLit))

@[fun_prop] private theorem flip_poly : ComputableInPolyTime flip encLit encLit := by
  change ComputableInPolyTime (fun l : Lit => (l.1,!l.2)) encLit encLit
  fun_prop

@[fun_prop] theorem probe_poly :
    ComputableInPolyTime (fun q : Input => probe q.1 q.2.1 q.2.2.1 q.2.2.2) encInput encBool := by
  apply TwoSAT.computableInPolyTime_solve.comp
  change ComputableInPolyTime (fun q : Input =>
    q.1 ++ [[flip q.2.1],[flip q.2.2.1],[q.2.2.2]]) encInput (encList encRow)
  fun_prop

theorem shorten_poly :
    ComputableInPolyTime (fun q : Input => shorten q.1 q.2.1 q.2.2.1 q.2.2.2)
      encInput (encOption encRow) := by
  have alt (combine : Input → Input) (h : ComputableInPolyTime combine encInput encInput) :
      ComputableInPolyTime (fun q => probe (combine q).1 (combine q).2.1
        (combine q).2.2.1 (combine q).2.2.2) encInput encBool := probe_poly.comp h
  have ac := alt (fun q => (q.1,q.2.1,q.2.2.2,q.2.2.1)) (by fun_prop)
  have bc := alt (fun q => (q.1,q.2.2.1,q.2.2.2,q.2.1)) (by fun_prop)
  have left : ComputableInPolyTime (fun q : Input => [q.2.1,q.2.2.1]) encInput encRow := by fun_prop
  have middle : ComputableInPolyTime (fun q : Input => [q.2.1,q.2.2.2]) encInput encRow := by fun_prop
  have right : ComputableInPolyTime (fun q : Input => [q.2.2.1,q.2.2.2]) encInput encRow := by fun_prop
  let asOption := optionSome encRow
  exact probe_poly.ite (ac.ite (bc.ite (const none) (asOption.comp right)) (asOption.comp middle))
    (asOption.comp left)

end CanonicalResidual.LocalBinary

#print axioms CanonicalResidual.LocalBinary.succeeds_iff_majority
#print axioms CanonicalResidual.LocalBinary.shorten_poly
