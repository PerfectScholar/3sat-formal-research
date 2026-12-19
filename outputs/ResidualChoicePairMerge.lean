import ResidualChoicePairReadback
import ResidualHornPairNative
import ResidualPhaseCommonQuotient

/-! Propose copy identifications from their names and validate them against the
binary clauses before rewriting any wide clause. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback

open Cslib.Logic.PL Cslib.Complexity
open SingleBlocker (normalize normalize_width prepared fromThreeSAT)
open SignedPropagationSubstitution (tautology)

def original (v : Nat) : Nat := (Nat.unpair v).1

theorem original_copy (v i j : Nat) : original (ThreeSATThree.numberCopy (v,i,j)) = v := by
  simp [original,ThreeSATThree.numberCopy,ThreeSATThree.copyCodec,NatCodec.pair_apply,Nat.unpair_pair]

def binary (q : CNF Nat) : CNF Nat := q.filter (fun r => decide (r.length ≤ 2))

private theorem binary_width (q : CNF Nat) : ∀ r ∈ binary q, r.length ≤ 2 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

def testPair (base : CNF Nat) (u v : Nat) : Bool :=
  if u = v then true else JointPivot.implies (base,CommonQuotient.rows u v false)

def representative (names : List Nat) (v : Nat) : Nat :=
  (names.find? fun u => original u == original v).getD v

private theorem representative_data {names : List Nat} {v : Nat} (used : v ∈ names) :
    representative names v ∈ names ∧ original (representative names v) = original v := by
  unfold representative
  cases found : names.find? (fun u => original u == original v) with
  | none => simp [used]
  | some w =>
    have same : (original w == original v) = true :=
      List.find?_some (p := fun u => original u == original v) found
    exact ⟨List.mem_of_find?_eq_some found,beq_iff_eq.mp same⟩

theorem representative_shared {names : List Nat} {u v : Nat} (used : u ∈ names)
    (eq : original u = original v) : representative names u = representative names v := by
  have same : names.find? (fun w => original w == original u) =
      names.find? (fun w => original w == original v) := by rw [eq]
  unfold representative
  rw [← same]
  cases found : names.find? (fun w => original w == original u) with
  | none => exact ((List.find?_eq_none.mp found) u used (by simp)).elim
  | some w => rfl

private theorem testPair_exact (q : CNF Nat) (u v : Nat) :
    testPair (binary q) u v = true ↔ ∀ a, (binary q).eval a = true → a u = a v := by
  by_cases same : u = v
  · simp [same,testPair]
  · rw [testPair,ite_eq_right same,JointPivot.implies_spec _ _ (binary_width q)]
    refine forall_congr' (fun a => imp_congr_right fun _ => ?_)
    simpa [SignedPropagationSubstitution.signedValue] using CommonQuotient.rows_eval a u v false

def merges (q : CNF Nat) : Bool :=
  let names := q.distinctVars
  let base := binary q
  names.all fun u => testPair base u (representative names u)

theorem merges_exact (q : CNF Nat) : merges q = true ↔
    ∀ u ∈ q.vars, ∀ v ∈ q.vars, original u = original v →
      ∀ a : Nat → Bool, (binary q).eval a = true → a u = a v := by
  simp only [merges,List.all_eq_true,testPair_exact]
  constructor
  · intro valid u hu v hv eq a model
    have ul := CNF.mem_distinctVars.mpr hu
    have left := valid u ul a model
    have right := valid v (CNF.mem_distinctVars.mpr hv) a model
    exact left.trans ((congrArg a (representative_shared ul eq)).trans right.symm)
  · intro full u hu
    have rep := representative_data hu
    exact full u (CNF.mem_distinctVars.mp hu) _ (CNF.mem_distinctVars.mp rep.1) rep.2.symm

def clean (q : CNF Nat) : CNF Nat :=
  HornPair.clean (q.filter (fun r => !tautology r))

theorem clean_eval (q : CNF Nat) (a : Nat → Bool) : (clean q).eval a = q.eval a := by
  rw [clean,HornPair.clean_eval,Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro h r used
    cases yes : tautology r
    · exact h r (List.mem_filter.mpr ⟨used,by simp [yes]⟩)
    · exact SignedPropagationSubstitution.tautology_true r a yes
  · exact fun h r used => h r (List.mem_filter.mp used).1

def combine (q : CNF Nat) : CNF Nat := clean (q.relabel original)

theorem combine_sat {q : CNF Nat} (cert : merges q = true) :
    (combine q).Satisfiable ↔ q.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have model' := model
    rw [combine,clean_eval,CNF.eval_relabel] at model'
    exact ⟨a ∘ original,model'⟩
  · rintro ⟨a,model⟩
    classical
    let choose (x : Nat) : Bool := if h : ∃ v ∈ q.vars, original v = x then a (Classical.choose h) else false
    have base : (binary q).eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)
    have same (u : Nat) (used : u ∈ q.vars) : (choose ∘ original) u = a u := by
      have hit : ∃ v ∈ q.vars, original v = original u := ⟨u,used,rfl⟩
      simp only [Function.comp_apply,choose,dite_eq_left hit]
      have data := Classical.choose_spec hit
      exact (merges_exact q).mp cert _ data.1 _ used data.2 a base
    refine ⟨choose,?_⟩
    rw [combine,clean_eval,CNF.eval_relabel]
    exact (CNF.eval_congr same).trans model

private theorem split_form (f : CNF Nat) :
    prepared f = (normalize f).toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
  have ok : (normalize f).all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (normalize_width f r hr).2)
  simp [prepared,toThreeSATThree,ok]

private theorem origin_info {f : CNF Nat} {u : Nat} (used : u ∈ (prepared f).vars) :
    ∃ c ∈ (normalize f).occurrenceClauses.vars, ThreeSATThree.numberCopy c = u := by
  rw [split_form,CNF.vars_relabel] at used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  have live := List.count_pos_iff.mpr hc
  rw [CNF.count_vars_toThreeOccurrence] at live
  exact ⟨c,List.count_pos_iff.mp (by omega),rfl⟩

theorem merges_prepared (f : CNF Nat) : merges (prepared f) = true := by
  apply (merges_exact _).mpr
  intro u hu v hv same a model
  obtain ⟨c,used,rfl⟩ := origin_info hu
  obtain ⟨d,also,rfl⟩ := origin_info hv
  have base : c.1 = d.1 := by
    rcases c with ⟨x,i,j⟩
    rcases d with ⟨y,k,l⟩
    simpa only [original_copy] using same
  let frame := normalize f
  have label : c.1 ∈ frame.distinctVars := by
    rw [CNF.mem_distinctVars,← CNF.map_fst_vars_occurrenceClauses]
    exact List.mem_map_of_mem used
  have cycle : (CNF.implicationCycle (frame.occurrenceCopies c.1)).eval
      (a ∘ ThreeSATThree.numberCopy) = true := by
    rw [← CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨old,inCycle,rfl⟩ := List.mem_map.mp hr
    apply (CNF.eval_eq_true_iff ..).mp model
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · rw [split_form]
      exact List.mem_map_of_mem (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c.1,label,inCycle⟩))
    · simpa [Clause.relabel] using (CNF.length_of_mem_implicationCycle _ inCycle).le
  have inC : c ∈ frame.occurrenceCopies c.1 := List.mem_filter.mpr ⟨used,by simp⟩
  have inD : d ∈ frame.occurrenceCopies c.1 := List.mem_filter.mpr ⟨also,by simp [base]⟩
  exact (CNF.eval_implicationCycle ..).mp cycle c inC d inD

private theorem clean_cons_drop {r : Clause Nat} {q : CNF Nat} (h : tautology r = true) :
    clean (r :: q) = clean q := by simp [clean,h]

private theorem opposed_row (v : Nat) : tautology ([(v,false),(v,true)] : Clause Nat) = true := by
  simp [tautology,PropagationRepair.opposite]

private theorem constant_path {root current : Nat × Nat × Nat} {tail : List (Nat × Nat × Nat)}
    (rootEq : root.1 = current.1) (related : ∀ x ∈ tail, x.1 = root.1) :
    clean ((CNF.implicationPath root current tail).relabel Prod.fst) = [] := by
  induction tail generalizing current with
  | nil =>
    change clean ([ (current.1,false),(root.1,true)] :: []) = []
    rw [rootEq,clean_cons_drop (opposed_row current.1)]
    rfl
  | cons x tail ih =>
    have same := related x List.mem_cons_self
    have next := ih same.symm (fun y hy => related y (List.mem_cons_of_mem _ hy))
    change clean ([(current.1,false),(x.1,true)] ::
      (CNF.implicationPath root x tail).relabel Prod.fst) = []
    have head : tautology [(current.1,false),(x.1,true)] = true := by
      rw [same,rootEq]
      exact opposed_row _
    rw [clean_cons_drop head]
    exact next

private theorem cycle_erases (q : CNF Nat) (v : Nat) :
    clean ((CNF.implicationCycle (q.occurrenceCopies v)).relabel Prod.fst) = [] := by
  have all (x : Nat × Nat × Nat) (used : x ∈ q.occurrenceCopies v) : x.1 = v := by
    simpa using (List.mem_filter.mp used).2
  cases hit : q.occurrenceCopies v with
  | nil => rfl
  | cons root tail =>
    have rootEq := all root (by simp [hit])
    exact constant_path rfl (fun x used => (all x (by simp [hit,used])).trans rootEq.symm)

private theorem clean_join (f g : CNF Nat) : clean (f ++ g) = clean f ++ clean g := by
  simp [clean,HornPair.clean,List.filter_append]

private theorem cycles_erase (q : CNF Nat) (names : List Nat) :
    clean (CNF.relabel Prod.fst (names.flatMap fun v => CNF.implicationCycle (q.occurrenceCopies v))) = [] := by
  induction names with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.flatMap_cons,CNF.relabel,List.map_append,clean_join]
    exact congrArg₂ List.append (cycle_erases q v) ih

theorem combine_prepared (f : CNF Nat) : combine (prepared f) = clean (normalize f) := by
  have composition :
      ((normalize f).toThreeOccurrence.relabel ThreeSATThree.numberCopy).relabel original =
        (normalize f).toThreeOccurrence.relabel Prod.fst := by
    simp only [CNF.relabel,Clause.relabel,List.map_map,Function.comp_def]
    congr 1
    funext r
    congr 1
    funext l
    rcases l with ⟨⟨v,i,j⟩,sign⟩
    change (original (ThreeSATThree.numberCopy (v,i,j)),sign) = (v,sign)
    rw [original_copy]
  rw [combine,split_form,composition,CNF.toThreeOccurrence]
  simp only [CNF.relabel,List.map_append]
  rw [clean_join]
  change clean ((normalize f).occurrenceClauses.relabel Prod.fst) ++
    clean (CNF.relabel Prod.fst ((normalize f).distinctVars.flatMap
      fun v => CNF.implicationCycle ((normalize f).occurrenceCopies v))) = _
  rw [CNF.relabel_occurrenceClauses,cycles_erase,List.append_nil]

def recover (q : CNF Nat) : Option (CNF Nat) :=
  if checked q then
    let signed := read q
    some (if merges signed then combine signed else signed)
  else none

theorem recover_sat {q g : CNF Nat} (hit : recover q = some g) :
    g.Satisfiable ↔ q.Satisfiable := by
  by_cases accepted : checked q = true
  · by_cases pass : merges (read q) = true
    · have chosen : combine (read q) = g := by simpa [recover,accepted,pass] using hit
      exact chosen ▸ (combine_sat pass).trans (read_sat accepted)
    · have chosen : read q = g := by simpa [recover,accepted,pass] using hit
      exact chosen ▸ read_sat accepted
  · simp [recover,accepted] at hit

theorem recover_compiled (f : CNF Nat) :
    recover (project (fromThreeSAT f)) = some (clean (normalize f)) := by
  rw [SingleBlocker.project_collapses]
  simp only [recover,checked_collapsed,read_collapsed,ite_true,merges_prepared,combine_prepared]

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback
