import ResidualChoiceSingleBlockerProjection

/-! Reconstruct the Boolean variable carried by a retained pair. Negative
rows allow a satisfying selection to be reduced to one true option per pair. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback

open Cslib.Logic.PL Cslib.Complexity
open SingleBlocker (Lit leftName blocker pair pairs collapsed fromThreeSAT prepared)

def posPair (v : Nat) : Clause Nat := (pair v).map (·,true)

def validName (x : Nat) : Bool := x % 4 == 0 || x % 4 == 2

def readLit (l : Lit) : Lit := (l.1 / 4, l.1 % 4 == 0)

def read (q : CNF Nat) : CNF Nat :=
  (q.filter ConflictTransversal.negativeRow).map (List.map readLit)

def checkRow (q : CNF Nat) (r : Clause Nat) : Bool :=
  if ConflictTransversal.negativeRow r then
    r.all fun l => validName l.1 && q.contains (posPair (l.1 / 4))
  else r == posPair ((r.headD (0,false)).1 / 4)

def checked (q : CNF Nat) : Bool := q.all (checkRow q)

private theorem name_index (v : Nat) (b : Bool) : leftName (v,b) / 4 = v := by
  cases b <;> simp [leftName]
  omega

private theorem name_slot (v : Nat) (b : Bool) :
    leftName (v,b) % 4 = if b then 2 else 0 := by
  cases b <;> simp [leftName]

private theorem recoverName {x : Nat} (good : validName x = true) :
    x = leftName (x/4,x%4 == 2) := by
  simp only [validName,Bool.or_eq_true,beq_iff_eq] at good
  rcases good with h | h
  · simp [leftName,h]; omega
  · simp [leftName,h]; omega

theorem read_blocker (l : Lit) : readLit (blocker l,false) = l := by
  rcases l with ⟨v,b⟩
  simp only [blocker,readLit,name_index,name_slot]
  cases b <;> rfl

private theorem positive_not_negative (v : Nat) :
    ConflictTransversal.negativeRow (posPair v) = false := by
  simp [ConflictTransversal.negativeRow,posPair,pair]

private theorem pair_eval (a : Nat → Bool) (v : Nat) :
    (posPair v).eval a = true ↔ a (leftName (v,false)) = true ∨ a (leftName (v,true)) = true := by
  simp [posPair,pair,Clause.eval_cons,Literal.eval,Bool.or_eq_true]

theorem read_sat {q : CNF Nat} (good : checked q = true) :
    (read q).Satisfiable ↔ q.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    let fill (x : Nat) : Bool := a (x/4) == (x%4 == 2)
    have pairSat (v : Nat) : (posPair v).eval fill = true := by
      rw [pair_eval]
      simp only [fill,name_index,name_slot]
      cases a v <;> decide
    refine ⟨fill,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have row := List.all_eq_true.mp good r hr
    by_cases neg : ConflictTransversal.negativeRow r = true
    · have cooked : r.map readLit ∈ read q := List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,neg⟩)
      have hit := (CNF.eval_eq_true_iff ..).mp model _ cooked
      obtain ⟨lit,hl,sat⟩ := (Clause.eval_eq_true_iff ..).mp hit
      obtain ⟨⟨x,b⟩,seen,rfl⟩ := List.mem_map.mp hl
      have s : b = false := by simpa [ConflictTransversal.negativeRow] using List.all_eq_true.mp neg _ seen
      subst b
      have tested : (r.all fun l => validName l.1 && q.contains (posPair (l.1/4))) = true := by
        simpa only [checkRow,neg,ite_true] using row
      have isGood := (Bool.and_eq_true ..).mp (List.all_eq_true.mp tested _ seen)
      have shape : x % 4 = 0 ∨ x % 4 = 2 := by simpa [validName,Bool.or_eq_true] using isGood.1
      refine (Clause.eval_eq_true_iff ..).mpr ⟨(x,false),seen,?_⟩
      rcases shape with h | h <;> simp_all [readLit,fill]
    · have same := beq_iff_eq.mp (by simpa only [checkRow,ite_eq_right neg] using row)
      exact same.symm ▸ pairSat _
  · rintro ⟨a,model⟩
    let decode (v : Nat) : Bool := a (leftName (v,true))
    refine ⟨decode,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨present,neg⟩ := List.mem_filter.mp hs
    have hit := (CNF.eval_eq_true_iff ..).mp model _ present
    obtain ⟨⟨x,b⟩,used,sat⟩ := (Clause.eval_eq_true_iff ..).mp hit
    have s : b = false := by simpa using List.all_eq_true.mp neg _ used
    subst b
    have row := List.all_eq_true.mp good source present
    have info : validName x = true ∧ posPair (x/4) ∈ q := by
      simp only [checkRow,neg,ite_true] at row
      simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp row _ used
    have eq := recoverName info.1
    have which : x % 4 = 0 ∨ x % 4 = 2 := by simpa [validName,Bool.or_eq_true] using info.1
    have binary := (pair_eval a (x/4)).mp ((CNF.eval_eq_true_iff ..).mp model _ info.2)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨readLit (x,false),List.mem_map_of_mem used,?_⟩
    rcases which with h | h
    · have off : a (leftName (x/4,false)) = false := by
        have label : x = leftName (x/4,false) := by simpa [h] using eq
        exact (congrArg a label).symm.trans sat
      have on := binary.resolve_left (fun yes => Bool.noConfusion (off.symm.trans yes))
      simpa [decode,readLit,h,Literal.eval] using on
    · have label : x = leftName (x/4,true) := by simpa [h] using eq
      have off : a (leftName (x/4,true)) = false := (congrArg a label).symm.trans sat
      simpa [decode,readLit,h,Literal.eval] using off

private theorem all_neg (r : Row) : ConflictTransversal.negativeRow (r.map (·,false)) = true := by
  simp [ConflictTransversal.negativeRow,List.all_map,Function.comp_def]

theorem checked_collapsed (f : CNF Nat) : checked (collapsed f) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  rcases List.mem_append.mp hr with pos | neg
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp pos
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    change checkRow (collapsed f) (posPair v) = true
    have idx : ((posPair v).headD (0,false)).1 / 4 = v := name_index v false
    simp only [checkRow,positive_not_negative,Bool.false_eq_true,ite_false,idx,beq_self_eq_true]
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp neg
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    simp only [checkRow,all_neg,ite_true,List.all_eq_true]
    intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨lit,used,rfl⟩ := List.mem_map.mp hx
    have name := CNF.mem_vars.mpr ⟨c,hc,lit.2,used⟩
    have paired : posPair lit.1 ∈ collapsed f :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (CNF.mem_distinctVars.mpr name)))
    have origin : (blocker lit) / 4 = lit.1 := name_index _ _
    have modulo := name_slot lit.1 (!lit.2)
    change blocker lit % 4 = (if !lit.2 then 2 else 0) at modulo
    cases lit.2 <;> simp [origin,modulo,validName,paired]

theorem read_collapsed (f : CNF Nat) : read (collapsed f) = f := by
  have pos : (positive (pairs f)).filter ConflictTransversal.negativeRow = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨used,shape⟩ := List.mem_filter.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    rw [show ConflictTransversal.negativeRow ((pair v).map (·,true)) = false from positive_not_negative v] at shape
    contradiction
  have neg : (negative (f.map (List.map blocker))).filter ConflictTransversal.negativeRow =
      negative (f.map (List.map blocker)) := by
    apply List.filter_eq_self.mpr
    rintro r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    exact all_neg u
  rw [read,collapsed,List.filter_append,pos,neg,List.nil_append]
  have each (r : Clause Nat) : ((r.map blocker).map (·,false)).map readLit = r := by
    simp only [List.map_map,Function.comp_def,read_blocker,List.map_id']
  simp only [negative,List.map_map]
  change f.map (fun r => ((r.map blocker).map (·,false)).map readLit) = f
  simp only [each,List.map_id']

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback
