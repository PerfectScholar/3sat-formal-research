import ResidualLocalBinaryProjectionNative

namespace CanonicalResidual.LocalClauseRepair.BinaryProjection.Tests

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 9500
set_option maxHeartbeats 2100000
attribute [local irreducible] family phaseTables summary summaryWith exactWith exactCheck
  project reducing pick step LocalClauseRepair.accepts LocalClauseRepair.step

def target : Clause Nat := [(0,true),(1,true),(2,true)]

def book (k : Nat) : CNF Nat :=
  [target,[(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(k,true)]]

private def boundaryClause (k : Nat) : Clause Nat := [(3,true),(4,true),(k,true)]

theorem boundary_exact (k : Nat) (hk : 4 ≤ k) (a : Nat → Bool) :
    Allowed (book k,target) a ↔ (boundaryClause k).eval a = true := by
  have focus : nearby (book k,target) = book k := by
    simp [nearby,TwoTerminal.localRows,TwoTerminal.touches,scope,target,book]
  have clear : exteriorBinary (book k,target) = [] := by
    simp [exteriorBinary,TwoTerminal.outsideRows,TwoTerminal.touches,scope,target,book]
  unfold Allowed
  rw [clear,CNF.eval_nil]
  simp only [eq_self,true_and]
  rw [family_projects (show target.length = 3 from rfl),focus]
  constructor
  · rintro ⟨b,model,agrees⟩
    have eq3 : b 3 = a 3 := agrees 3 (by simp [scope,target])
    have eq4 : b 4 = a 4 := agrees 4 (by simp [scope,target])
    have eqk : b k = a k := agrees k (by simp [scope,target]; omega)
    by_contra off
    have none : a 3 = false ∧ a 4 = false ∧ a k = false := by
      simpa [boundaryClause,Clause.eval_cons,Bool.not_eq_true] using off
    simp [book,target,CNF.eval_cons,Clause.eval_cons,eq3,eq4,eqk,none] at model
    grind
  · intro yes
    let b (v : Nat) : Bool := if v = 0 then a 3 else if v = 1 then a 4 else if v = 2 then a k else a v
    have agrees (v : Nat) (off : v ∉ scope target) : b v = a v := by
      simp [scope,target] at off
      simp [b,off.1,off.2.1,off.2.2]
    have b3 : b 3 = a 3 := agrees 3 (by simp [scope,target])
    have b4 : b 4 = a 4 := agrees 4 (by simp [scope,target])
    have bk : b k = a k := agrees k (by simp [scope,target]; omega)
    have val0 : b 0 = a 3 := rfl
    have val1 : b 1 = a 4 := rfl
    have val2 : b 2 = a k := rfl
    refine ⟨b,?_,fun v off => agrees v off⟩
    have one : a 3 = true ∨ a 4 = true ∨ a k = true := by
      simpa [boundaryClause,Clause.eval_cons,Bool.or_eq_true,or_assoc] using yes
    simp [book,target,CNF.eval_cons,Clause.eval_cons,b3,b4,bk,val0,val1,val2,Bool.or_eq_true,one]

private theorem book_width (k : Nat) : WidthThree (book k,target) := by
  simp [WidthThree,book,target]

private theorem two_boundary_form (a : Nat → Bool) :
    Allowed (book 4,target) a ↔ Clause.eval a [(3,true),(4,true)] = true := by
  simpa [boundaryClause,Clause.eval_cons,Bool.or_self] using boundary_exact 4 (by decide) a

theorem positive_recognized : exactCheck (book 4,target) = true := by
  apply (exactCheck_iff_majority (show target.length = 3 from rfl) (book_width 4)).mpr
  intro a b c ha hb hc
  have thin : ∀ r ∈ ([[(3,true),(4,true)]] : CNF Nat), r.length ≤ 2 := by decide
  have fixed (v : Nat → Bool) :
      (CNF.eval v [[(3,true),(4,true)]]) = true ↔ Allowed (book 4,target) v := by
    simpa [CNF.eval_cons] using (two_boundary_form v).symm
  exact (fixed _).mp (BinaryCoreSummary.widthTwo_majority _ thin a b c
    ((fixed a).mpr ha) ((fixed b).mpr hb) ((fixed c).mpr hc))

private def on (v : Nat) (w : Nat) : Bool := w == v

theorem negative_recognized : exactCheck (book 5,target) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have each3 : Allowed (book 5,target) (on 3) := (boundary_exact 5 (by decide) _).mpr (by decide +kernel)
  have each4 : Allowed (book 5,target) (on 4) := (boundary_exact 5 (by decide) _).mpr (by decide +kernel)
  have each5 : Allowed (book 5,target) (on 5) := (boundary_exact 5 (by decide) _).mpr (by decide +kernel)
  have common := (exactCheck_iff_majority (show target.length = 3 from rfl) (book_width 5)).mp yes
    (on 3) (on 4) (on 5) each3 each4 each5
  have impossible := (boundary_exact 5 (by decide) _).mp common
  have off : (boundaryClause 5).eval
      (fun v => BoundaryStates.majority (on 3 v) (on 4 v) (on 5 v)) = false := by decide +kernel
  exact Bool.false_ne_true (off.symm.trans impossible)

theorem deletion_stalls_before_projection :
    LocalClauseRepair.step (book 4) = book 4 := by
  let q : Job := ((book 4).tail,target)
  have neighboring : nearby q = (book 4).tail := by
    simp [q,nearby,TwoTerminal.localRows,TwoTerminal.touches,scope,target,book]
  have noGuard : exteriorBinary q = [] := by
    simp [q,exteriorBinary,TwoTerminal.outsideRows,TwoTerminal.touches,scope,target,book]
  have no : ¬ Repairable q := by
    intro repair
    have all : (nearby q).eval (fun _ => false) = true := by
      rw [neighboring]
      decide +kernel
    have guards : (exteriorBinary q).eval (fun _ => false) = true := by rw [noGuard,CNF.eval_nil]
    obtain ⟨b,stay,yes,agree⟩ := repair (fun _ => false) all guards
    have off3 : b 3 = false := agree 3 (by simp [q,scope,target])
    have off4 : b 4 = false := agree 4 (by simp [q,scope,target])
    have zero : b 0 = false ∧ b 1 = false ∧ b 2 = false := by
      simpa [neighboring,book,CNF.eval_cons,Clause.eval_cons,off3,off4] using stay
    simp [q,target,Clause.eval_cons,zero] at yes
  have rejected : LocalClauseRepair.accepts q = false :=
    Bool.eq_false_of_not_eq_true (fun yes => no ((accepts_exact q).mp yes).2.2)
  have same : LocalClauseRepair.without (book 4) target = (book 4).tail := by decide +kernel
  have none : LocalClauseRepair.pick (book 4) = none := by
    apply List.find?_eq_none.mpr
    intro r used pass
    rcases List.mem_cons.mp used with eq | tail
    · subst r
      change LocalClauseRepair.accepts (LocalClauseRepair.without (book 4) target,target) = true at pass
      rw [same,show ((book 4).tail,target) = q from rfl,rejected] at pass
      contradiction
    · have short : r.length = 2 := by
        have tailWidth : ∀ c ∈ (book 4).tail, c.length = 2 := by decide +kernel
        exact tailWidth r tail
      have wide : r.length = 3 := ((accepts_exact _).mp pass).1.length_eq
      exact (by decide : (2 : Nat) ≠ 3) (short.symm.trans wide)
  simp [LocalClauseRepair.step,none]

private def endpoint (x y : Bool) (v : Nat) : Bool := if v = 3 then x else if v = 4 then y else false

private def checks (r : Clause Nat) : Bool :=
  r.eval (endpoint true false) && r.eval (endpoint false true) && r.eval (endpoint true true)

private theorem two_point_summary :
    summary (book 4,target) = (BinaryCoreSummary.catalog [3,4]).filter checks := by
  have names : surface (book 4,target) = [3,4] := by decide +kernel
  unfold summary summaryWith
  rw [names]
  apply List.filter_congr
  intro r listed
  apply Bool.eq_iff_iff.mpr
  rw [learned_exact (show target.length = 3 from rfl) (book_width 4)]
  have reads : ∀ l ∈ r, l.1 = 3 ∨ l.1 = 4 := by
    intro l hl
    have member := ((BinaryCoreSummary.catalog_spec ..).mp listed).2 l hl
    simpa using member
  constructor
  · intro all
    have model (x y : Bool) (on : (x || y) = true) : Allowed (book 4,target) (endpoint x y) :=
      (two_boundary_form _).mpr (by simpa [endpoint,Clause.eval_cons] using on)
    simp only [checks,Bool.and_eq_true_iff]
    exact ⟨⟨all _ (model true false rfl),all _ (model false true rfl)⟩,all _ (model true true rfl)⟩
  · intro yes a valid
    have bound := (two_boundary_form a).mp valid
    have agree : r.eval (endpoint (a 3) (a 4)) = r.eval a := by
      apply Clause.eval_congr
      intro l hl
      rcases reads l hl with eqVar | eqVar <;> simp [endpoint,eqVar]
    simp only [checks,Bool.and_eq_true_iff] at yes
    have left : r.eval (endpoint true false) = true := yes.1.1
    have right : r.eval (endpoint false true) = true := yes.1.2
    have both : r.eval (endpoint true true) = true := yes.2
    have passes : r.eval (endpoint (a 3) (a 4)) = true := by
      cases h3 : a 3 <;> cases h4 : a 4 <;> simp_all [Clause.eval_cons]
    exact agree.symm.trans passes

theorem source_contracts_exactly :
    bits (step (book 4)) < bits (book 4) ∧
      ∀ a : Nat → Bool, (step (book 4)).eval a = true ↔ Clause.eval a [(3,true),(4,true)] = true := by
  let q : Job := (book 4,target)
  let g := replaceWith q (summary q)
  have syntaxOk : shape q = true := by decide +kernel
  have yes : project q = some g := by
    have exactSummary : exactWith (summaryWith q (family q)) (family q) = true := by
      simpa only [exactCheck,summary,q] using positive_recognized
    simp only [project,syntaxOk,ite_true,exactSummary,g,summary]
  have smaller : bits g < bits (book 4) := by
    change bits (replaceWith (book 4,target) (summary (book 4,target))) < bits (book 4)
    rw [two_point_summary]
    decide +kernel
  have first : reducing q = some g := by simp [reducing,yes,q,smaller]
  have selected : pick (book 4) = some g := by
    unfold pick
    change ((target :: (book 4).tail).findSome? (fun r => reducing (book 4,r))) = some g
    have found : reducing (book 4,target) = some g := first
    rw [List.findSome?_cons,found]
  have exactStep : step (book 4) = g := by simp [step,selected]
  have empty : outside q = [] := by
    simp [q,outside,TwoTerminal.outsideRows,TwoTerminal.touches,scope,target,book]
  refine ⟨by simpa only [exactStep] using smaller,?_⟩
  intro a
  rw [exactStep]
  have outer : (outside q).eval a = true := by rw [empty,CNF.eval_nil]
  have relation : g.eval a = true ↔ (summary q).eval a = true := by
    change (replaceWith q (summary q)).eval a = true ↔ _
    simpa only [replaceWith,CNF.eval_append,outer,Bool.true_and] using trim_exact (g := summary q) outer
  exact relation.trans (((exactCheck_iff (show target.length = 3 from rfl) (book_width 4)).mp
    positive_recognized a).trans (two_boundary_form a))

theorem rejects_nonbinary_projection :
    project (book 5,target) = none ∧
    ¬ ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2) ∧
      ∀ a, GuardedCoreProjection.Projects g (surface (book 5,target)) a ↔ Allowed (book 5,target) a := by
  constructor
  · cases enabled : shape (book 5,target)
    · simp [project,enabled]
    · have miss : exactWith (summaryWith (book 5,target) (family (book 5,target)))
          (family (book 5,target)) = false := by simpa only [exactCheck,summary] using negative_recognized
      simp [project,enabled,miss]
  · rintro ⟨g,thin,meaning⟩
    exact failed_no_binary_projection (show target.length = 3 from rfl) (book_width 5)
      negative_recognized thin meaning

#eval
  ((book 4).length,(step (book 4)).length,bits (book 4),bits (step (book 4)),
   exactCheck (book 4,target),exactCheck (book 5,target))

end CanonicalResidual.LocalClauseRepair.BinaryProjection.Tests
