
import ResidualTwoTerminalNative
import PropagationRepair

/-! Recover and contract a private two-wire relay directly from its incidence in a CNF. -/
namespace CanonicalResidual.PrivateWireContraction

open Cslib.Logic.PL
open PropagationRepair (opposite)
open TwoTerminal (localRows outsideRows touches)

abbrev WirePair := Literal Nat × Literal Nat

def names (q : WirePair) : List Nat := [q.1.1, q.2.1]

def internal (q : WirePair) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => (names q).contains l.1

def exterior (q : WirePair) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => !(names q).contains l.1

def middle (q : WirePair) (r : Clause Nat) : Bool :=
  internal q r == [opposite q.1, q.2] || internal q r == [q.2, opposite q.1]

def incident (f : CNF Nat) (q : WirePair) : CNF Nat := localRows f (names q)

def valid (f : CNF Nat) (q : WirePair) : Bool :=
  let rows := incident f q
  (q.1.1 != q.2.1) &&
    (rows.length == 3) &&
    rows.all (fun r => decide ((exterior q r).length ≤ 1)) &&
    rows.any (fun r => internal q r == [q.1]) &&
    rows.any (middle q) &&
    rows.any (fun r => internal q r == [opposite q.2])

def offers (r : Clause Nat) : List WirePair :=
  r.flatMap fun a => r.map fun b => (opposite a,b)

def candidates (f : CNF Nat) : List WirePair := f.flatMap offers

def first (f : CNF Nat) : Option WirePair := (candidates f).find? (valid f)

def merged (f : CNF Nat) (q : WirePair) : Clause Nat :=
  (incident f q).flatMap (exterior q)

def project (f : CNF Nat) (q : WirePair) : CNF Nat :=
  outsideRows f (names q) ++ [merged f q]

theorem valid_iff {f : CNF Nat} {q : WirePair} : valid f q = true ↔
    q.1.1 ≠ q.2.1 ∧ (incident f q).length = 3 ∧
    (∀ r ∈ incident f q, (exterior q r).length ≤ 1) ∧
    (∃ r ∈ incident f q, internal q r = [q.1]) ∧
    (∃ r ∈ incident f q, middle q r = true) ∧
    (∃ r ∈ incident f q, internal q r = [opposite q.2]) := by
  simp only [valid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq]
  tauto

theorem first_spec {f : CNF Nat} {q : WirePair} (hit : first f = some q) : valid f q = true :=
  List.find?_some (p := valid f) hit

theorem first_complete {f : CNF Nat} {q : WirePair} (ready : valid f q = true) :
    ∃ p, first f = some p := by
  obtain ⟨r,inRows,h⟩ := (valid_iff.mp ready).2.2.2.2.1
  have hr : r ∈ f := (TwoTerminal.mem_local.mp inRows).1
  have middleLits : opposite q.1 ∈ r ∧ q.2 ∈ r := by
    simp only [middle, Bool.or_eq_true, beq_iff_eq] at h
    have sub : internal q r ⊆ r := List.filter_sublist.subset
    rcases h with h | h <;> exact ⟨sub (by simp [h]),sub (by simp [h])⟩
  have offered : q ∈ candidates f := by
    apply List.mem_flatMap.mpr
    refine ⟨r,hr,List.mem_flatMap.mpr ⟨opposite q.1,middleLits.1,?_⟩⟩
    apply List.mem_map.mpr
    refine ⟨q.2,middleLits.2,?_⟩
    rcases q with ⟨⟨n,b⟩,v⟩
    simp [opposite]
  cases result : first f with
  | none => exact (List.find?_eq_none.mp result q offered ready).elim
  | some p => exact ⟨p,rfl⟩

theorem three_rows {f : CNF Nat} {q : WirePair} (ready : valid f q = true) :
    ∃ l m r : Clause Nat, [l,m,r].Perm (incident f q) ∧
      internal q l = [q.1] ∧ middle q m = true ∧ internal q r = [opposite q.2] := by
  obtain ⟨apart,count,_,⟨l,hl,left⟩,⟨m,hm,mid⟩,⟨r,hr,right⟩⟩ := valid_iff.mp ready
  have ml : (internal q m).length = 2 := by
    simp only [middle, Bool.or_eq_true, beq_iff_eq] at mid
    rcases mid with mid | mid <;> simp [mid]
  have lm : l ≠ m := by
    intro eq
    rw [← eq,left] at ml
    simp at ml
  have mr : m ≠ r := by
    intro eq
    rw [eq,right] at ml
    simp at ml
  have lr : l ≠ r := by
    intro eq
    rw [eq,right] at left
    have same := congrArg Prod.fst (List.singleton_inj.mp left)
    exact apart same.symm
  have unique : [l,m,r].Nodup := by simp [lm,mr,lr]
  have included : [l,m,r] ⊆ incident f q := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hl
    · exact hm
    · exact hr
  exact ⟨l,m,r,(List.subperm_of_subset unique included).perm_of_length_le
    (by rw [count]; simp),left,mid,right⟩

private theorem eval_split (q : WirePair) (r : Clause Nat) (a : Nat → Bool) :
    r.eval a = ((internal q r).eval a || (exterior q r).eval a) := by
  change r.any (Literal.eval a) = _
  have p := List.filter_append_perm (fun l : Literal Nat => (names q).contains l.1) r
  rw [← p.any_eq (f := Literal.eval a),List.any_append]
  rfl

private theorem eval_exterior {q : WirePair} {a w : Nat → Bool}
    (same : ∀ v ∉ names q, w v = a v) (r : Clause Nat) :
    (exterior q r).eval w = (exterior q r).eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  have agree (l : Literal Nat) (hl : l ∈ exterior q r) : w l.1 = a l.1 :=
    same _ (by simpa [exterior] using (List.mem_filter.mp hl).2)
  constructor
  · rintro ⟨l,hl,value⟩
    exact ⟨l,hl,(agree l hl).symm.trans value⟩
  · rintro ⟨l,hl,value⟩
    exact ⟨l,hl,(agree l hl).trans value⟩

private theorem relay_truth : ∀ a b c : Bool,
    (a || b || c) = true ↔
      ∃ x y : Bool, (x || a) = true ∧ ((!x || y) || b) = true ∧ (!y || c) = true := by
  decide +kernel

private theorem neg_eval (a : Nat → Bool) (l : Literal Nat) :
    (opposite l).eval a = !(l.eval a) := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases hv : a v <;> simp [opposite,Literal.eval,hv]

private theorem mid_eval {q : WirePair} {r : Clause Nat}
    (role : middle q r = true) (a : Nat → Bool) :
    (internal q r).eval a = (!q.1.eval a || q.2.eval a) := by
  simp only [middle,Bool.or_eq_true,beq_iff_eq] at role
  rcases role with h | h <;>
    simp [h,Clause.eval_cons,neg_eval,Bool.or_comm]

private theorem exterior_eval_iff {f : CNF Nat} {q : WirePair} {l m r : Clause Nat}
    (p : [l,m,r].Perm (incident f q)) (a : Nat → Bool) :
    (merged f q).eval a = true ↔
      ((exterior q l).eval a || (exterior q m).eval a || (exterior q r).eval a) = true := by
  simp only [merged,Clause.eval_eq_true_iff,List.mem_flatMap,Bool.or_eq_true]
  constructor
  · rintro ⟨lit,⟨row,used,hl⟩,h⟩
    have hh : row ∈ [l,m,r] := p.mem_iff.mpr used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact .inl (.inl ⟨lit,hl,h⟩)
    · exact .inl (.inr ⟨lit,hl,h⟩)
    · exact .inr ⟨lit,hl,h⟩
  · rintro ((⟨lit,hl,h⟩ | ⟨lit,hl,h⟩) | ⟨lit,hl,h⟩)
    · exact ⟨lit,⟨l,p.mem_iff.mp (by simp),hl⟩,h⟩
    · exact ⟨lit,⟨m,p.mem_iff.mp (by simp),hl⟩,h⟩
    · exact ⟨lit,⟨r,p.mem_iff.mp (by simp),hl⟩,h⟩

private theorem local_exact {f : CNF Nat} {q : WirePair}
    (ready : valid f q = true) (a : Nat → Bool) :
    (merged f q).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ names q, w v = a v) ∧ (incident f q).eval w = true := by
  obtain ⟨l,m,r,p,left,mid,right⟩ := three_rows ready
  have rows (w : Nat → Bool) (same : ∀ v ∉ names q, w v = a v) :
      (incident f q).eval w = true ↔
        (q.1.eval w || (exterior q l).eval a) = true ∧
        ((!q.1.eval w || q.2.eval w) || (exterior q m).eval a) = true ∧
        (!q.2.eval w || (exterior q r).eval a) = true := by
    have all : (incident f q).eval w = true ↔ l.eval w = true ∧ m.eval w = true ∧ r.eval w = true := by
      rw [CNF.eval_eq_true_iff]
      constructor
      · intro h
        exact ⟨h _ (p.mem_iff.mp (by simp)),h _ (p.mem_iff.mp (by simp)),h _ (p.mem_iff.mp (by simp))⟩
      · rintro ⟨hl,hm,hr⟩ row used
        have inTriple := p.mem_iff.mpr used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inTriple
        rcases inTriple with rfl | rfl | rfl <;> assumption
    rw [all,eval_split q l w,eval_split q m w,eval_split q r w,left,right,mid_eval mid,
      eval_exterior same l,eval_exterior same m,eval_exterior same r]
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,neg_eval]
  rw [exterior_eval_iff p,relay_truth]
  constructor
  · rintro ⟨x,y,on⟩
    let w := Function.update (Function.update a q.1.1 (if x then q.1.2 else !q.1.2))
      q.2.1 (if y then q.2.2 else !q.2.2)
    have same : ∀ v ∉ names q, w v = a v := by
      intro v hv
      have h1 : v ≠ q.1.1 := fun h => hv (by simp [names,h])
      have h2 : v ≠ q.2.1 := fun h => hv (by simp [names,h])
      simp [w,Function.update_of_ne h1,Function.update_of_ne h2]
    have apart := (valid_iff.mp ready).1
    have bx : q.1.eval w = x := by
      unfold Literal.eval
      rw [show w q.1.1 = _ from Function.update_of_ne apart ..]
      simp only [Function.update_self]
      cases x <;> cases q.1.2 <;> decide
    have by' : q.2.eval w = y := by
      unfold Literal.eval
      simp only [w,Function.update_self]
      cases y <;> cases q.2.2 <;> decide
    refine ⟨w,same,(rows w same).mpr ?_⟩
    rwa [bx,by']
  · rintro ⟨w,same,all⟩
    exact ⟨q.1.eval w,q.2.eval w,(rows w same).mp all⟩

theorem project_exact {f : CNF Nat} {q : WirePair} (ready : valid f q = true) (a : Nat → Bool) :
    (project f q).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ names q, w v = a v) ∧ f.eval w = true := by
  apply TwoTerminal.combine_exact a
  simpa only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,incident] using local_exact ready a

theorem project_sat {f : CNF Nat} {q : WirePair} (ready : valid f q = true) :
    (project f q).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨w,_,holds⟩ := (project_exact ready a).mp ok
    exact ⟨w,holds⟩
  · rintro ⟨w,holds⟩
    exact ⟨w,(project_exact ready w).mpr ⟨w,fun _ _ => rfl,holds⟩⟩

theorem project_rows {f : CNF Nat} {q : WirePair} (ready : valid f q = true) :
    (project f q).length + 2 = f.length := by
  have cover := (List.filter_append_perm (touches (names q)) f).length_eq
  change (incident f q ++ outsideRows f (names q)).length = f.length at cover
  simp only [List.length_append,(valid_iff.mp ready).2.1] at cover
  simp only [project,List.length_append,List.length_singleton]
  omega

theorem merged_width {f : CNF Nat} {q : WirePair} (ready : valid f q = true) :
    (merged f q).length ≤ 3 := by
  obtain ⟨l,m,r,p,_,_,_⟩ := three_rows ready
  have short := (valid_iff.mp ready).2.2.1
  have hl := short l (p.mem_iff.mp (by simp))
  have hm := short m (p.mem_iff.mp (by simp))
  have hr := short r (p.mem_iff.mp (by simp))
  have size := (p.flatMap_right (exterior q)).length_eq
  change ([l,m,r].flatMap (exterior q)).length = (merged f q).length at size
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,Nat.add_zero] at size
  omega

#print axioms first_complete
#print axioms project_exact
#print axioms project_rows
#print axioms merged_width

end CanonicalResidual.PrivateWireContraction
