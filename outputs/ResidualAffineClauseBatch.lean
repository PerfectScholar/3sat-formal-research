import ResidualAffineAbsorption
import ResidualAffineSharedEliminationCNF

/-! One sparse affine elimination certifies all bounded clause denials. -/
namespace CanonicalResidual.AffineClauseBatch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open SignedPropagationSubstitution (tautology tautology_true)
open PropagationRepair (opposite)

abbrev System := XORSAT.System
abbrev Eqn := AffineEquation Nat
abbrev Row := Clause Nat

def denial (r : Row) : Bool := (r.map (fun l => !l.2)).sum

def candidate (r : Row) : Eqn := ⟨r.map Prod.fst,!(denial r)⟩

def candidates (r : Row) : System := (r.dedup.take 3).sublists.map candidate

def small (r : Row) : Bool := decide (r.dedup.length ≤ 3)

def requests (f : CNF Nat) : System := (f.flatMap candidates).dedup

set_option maxHeartbeats 1100000

private theorem literal_value {r : Row} {l : Literal Nat} {a : Nat → Bool}
    (absent : r.eval a = false) (used : l ∈ r) : a l.1 = !l.2 := by
  have no : a l.1 ≠ l.2 := by
    intro yes
    have sat := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,yes⟩
    rw [absent] at sat
    contradiction
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp_all

private theorem denial_sum (r : Row) (a : Nat → Bool)
    (denied : ∀ l ∈ r,a l.1 = !l.2) : ((r.map Prod.fst).map a).sum = denial r := by
  unfold denial
  rw [List.map_map]
  congr 1
  exact List.map_congr_left denied

theorem candidate_sound {r : Row} {e : Eqn} (made : e ∈ candidates r) {a : Nat → Bool}
    (holds : e.Holds a) : r.eval a = true := by
  obtain ⟨s,used,rfl⟩ := List.mem_map.mp made
  have part : s ⊆ r := ((List.mem_sublists.mp used).trans
    ((List.take_sublist _ _).trans (List.dedup_sublist r))).subset
  by_contra! falseRow
  have off : r.eval a = false := Bool.eq_false_iff.mpr falseRow
  have eq := denial_sum s a (fun l hl => literal_value off (part hl))
  change ((s.map Prod.fst).map a).sum = !denial s at holds
  rw [eq] at holds
  cases bit : denial s <;> simp [bit] at holds

private theorem same_sign {r : Row} (no : tautology r = false)
    {l q : Literal Nat} (lIn : l ∈ r) (qIn : q ∈ r) (name : l.1 = q.1) : l = q := by
  rcases l with ⟨x,b⟩
  rcases q with ⟨y,c⟩
  change x = y at name
  subst y
  by_contra diff
  have contra : opposite (x,b) = (x,c) := by
    cases b <;> cases c <;> simp_all [opposite]
  have present : tautology r = true :=
    List.any_eq_true.mpr ⟨(x,b),lIn,List.contains_iff_mem.mpr (contra.symm ▸ qIn)⟩
  rw [no] at present
  contradiction

private def witness (r : Row) (v : Nat) : Bool := (r.contains (v,false))

private theorem witness_at {r : Row} (no : tautology r = false) {l : Literal Nat} (used : l ∈ r) :
    witness r l.1 = !l.2 := by
  rcases l with ⟨v,b⟩
  cases b
  · exact List.contains_iff_mem.mpr used
  · apply Bool.eq_false_iff.mpr
    intro off
    have eq := same_sign no used (List.contains_iff_mem.mp off) rfl
    exact Bool.noConfusion (congrArg Prod.snd eq)

private theorem witness_eval {r : Row} (no : tautology r = false) :
    r.eval (witness r) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have counter := witness_at no hl
  rcases l with ⟨v,b⟩
  cases b <;> simp_all

theorem candidate_complete (board : System) (r : Row) (narrow : small r = true)
    (noMirror : tautology r = false) (entails : ∀ a,board.Holds a → r.eval a = true) :
    ∃ e ∈ candidates r, ∀ a,board.Holds a → e.Holds a := by
  let hidden := (XORSAT.labels board).filter (fun v => !(r.map Prod.fst).contains v)
  let projected := AffineRows.project board hidden
  have modelBlock : ¬ projected.Holds (witness r) := by
    intro yes
    obtain ⟨a,agree,holds⟩ := (AffineRows.project_exact ..).mp yes
    have eq : r.eval a = r.eval (witness r) := Clause.eval_congr (fun l used => by
      apply agree
      intro unseen
      have marked : (r.map Prod.fst).contains l.1 = true :=
        List.contains_iff_mem.mpr (List.mem_map_of_mem used)
      have missing : !((r.map Prod.fst).contains l.1) = true := (List.mem_filter.mp unseen).2
      rw [marked] at missing
      contradiction)
    rw [entails a holds,witness_eval noMirror] at eq
    contradiction
  obtain ⟨e,eIn,denied⟩ : ∃ e ∈ projected, ¬ e.Holds (witness r) := by
    by_contra! none
    exact modelBlock none
  have form := AffineRows.project_board board hidden e eIn
  have scope : e.vars ⊆ r.map Prod.fst := by
    intro v inVars
    by_contra outside
    have omitted : v ∈ hidden := List.mem_filter.mpr ⟨form.subset inVars,by simp [outside]⟩
    exact AffineRows.project_omits board hidden omitted e eIn inVars
  let s := r.dedup.filter (fun l => e.vars.contains l.1)
  have sub : s.Sublist r.dedup := List.filter_sublist
  have sPart : s ⊆ r := (sub.trans (List.dedup_sublist r)).subset
  have sUnique : (s.map Prod.fst).Nodup :=
    ((List.nodup_dedup r).filter _).map_on fun _ hx _ hy eq => same_sign noMirror (sPart hx) (sPart hy) eq
  have perm : (s.map Prod.fst).Perm e.vars := by
    apply (List.perm_ext_iff_of_nodup sUnique ((XORSAT.nodup_labels board).sublist form)).mpr
    intro n
    constructor
    · rintro found
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
      exact List.contains_iff_mem.mp (List.mem_filter.mp hl).2
    · intro he
      obtain ⟨l,hl,same⟩ := List.mem_map.mp (scope he)
      exact List.mem_map.mpr ⟨l,List.mem_filter.mpr
        ⟨List.mem_dedup.mpr hl,List.contains_iff_mem.mpr (same.symm ▸ he)⟩,same⟩
  have sum := denial_sum s (witness r) (fun l hl => witness_at noMirror (sPart hl))
  have bit : e.rhs = !denial s := by
    unfold AffineEquation.Holds at denied
    rw [← (perm.map (witness r)).sum_eq,sum] at denied
    cases a : denial s <;> cases b : e.rhs <;> simp_all
  have limit : r.dedup.length ≤ 3 := of_decide_eq_true narrow
  have seen : s ∈ (r.dedup.take 3).sublists := by
    rw [List.take_of_length_le limit]
    exact List.mem_sublists.mpr sub
  refine ⟨candidate s,List.mem_map_of_mem seen,?_⟩
  intro a ha
  have projectedModel := (AffineRows.project_exact board hidden a).mpr ⟨a,fun _ _ => rfl,ha⟩
  change ((s.map Prod.fst).map a).sum = !denial s
  rw [(perm.map a).sum_eq,← bit]
  exact projectedModel e eIn

def selected (q : System × List Bool) : System := ((q.1.zip q.2).filter Prod.snd).map Prod.fst

def report (board : System) (f : CNF Nat) : Bool × System :=
  let qs := requests f
  let result := AffineSharedElimination.run (board,qs)
  (result.1,selected (qs,result.2))

theorem report_live (board : System) (f : CNF Nat) :
    (report board f).1 = true ↔ XORSAT.Satisfiable board := AffineSharedElimination.run_live _

theorem report_exact (board : System) (f : CNF Nat) (e : Eqn) :
    e ∈ (report board f).2 ↔ e ∈ requests f ∧ ∀ a,board.Holds a → e.Holds a := by
  constructor
  · intro h
    obtain ⟨⟨q,b⟩,seen,rfl⟩ := List.mem_map.mp h
    obtain ⟨inZip,pass⟩ := List.mem_filter.mp seen
    have yes : b = true := pass
    subst b
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp inZip
    obtain ⟨listed,trueAt⟩ := List.getElem?_zip_eq_some.mp atI
    obtain ⟨z,found,entailed⟩ := (AffineSharedElimination.run_replies (board,requests f) i).mp trueAt
    rw [listed] at found
    exact ⟨List.mem_of_getElem? listed,Option.some.inj found ▸ entailed⟩
  · rintro ⟨used,entailed⟩
    obtain ⟨i,listed⟩ := List.mem_iff_getElem?.mp used
    have atI := (AffineSharedElimination.run_replies (board,requests f) i).mpr ⟨_,listed,entailed⟩
    exact List.mem_map.mpr ⟨(e,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨listed,atI⟩),rfl⟩,rfl⟩

def discharged (board facts : System) (r : Row) : Bool :=
  if small r then tautology r || (candidates r).any facts.contains
  else ConsequenceClosure.affineImplies board r

theorem discharged_exact (board : System) (f : CNF Nat) {r : Row} (hr : r ∈ f) :
    discharged board (report board f).2 r = true ↔ ∀ a,board.Holds a → r.eval a = true := by
  unfold discharged
  by_cases bound : small r = true
  · rw [ite_eq_left bound]
    simp only [Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem]
    constructor
    · rintro (taut | ⟨e,used,known⟩) a ha
      · exact tautology_true r a taut
      · exact candidate_sound used (((report_exact ..).mp known).2 a ha)
    · intro sem
      by_cases taut : tautology r = true
      · exact Or.inl taut
      · obtain ⟨e,used,fact⟩ := candidate_complete board r bound (Bool.eq_false_iff.mpr taut) sem
        have covers : e ∈ requests f := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,used⟩)
        exact Or.inr ⟨e,used,(report_exact ..).mpr ⟨covers,fact⟩⟩
  · rw [ite_eq_right bound]
    exact AffineAbsorption.affineImplies_exact _ _

theorem candidate_count (r : Row) : (candidates r).length ≤ 8 := by
  rw [candidates,List.length_map,List.length_sublists]
  have bound : (r.dedup.take 3).length ≤ 3 := by simp
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) bound

theorem request_count (f : CNF Nat) : (requests f).length ≤ 8 * f.length := by
  unfold requests
  apply (List.dedup_sublist _).length_le.trans
  induction f with
  | nil => decide
  | cons r rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have cap := candidate_count r
    omega

def trim (q : System × CNF Nat) : CNF Nat :=
  let facts := (report q.1 q.2).2
  q.2.filter (fun r => !discharged q.1 facts r)

theorem trim_eq (q : System × CNF Nat) : trim q = AffineAbsorption.retain q := by
  unfold trim AffineAbsorption.retain
  apply List.filter_congr
  intro r hr
  have same := (discharged_exact q.1 q.2 hr).trans (AffineAbsorption.affineImplies_exact q.1 r).symm
  exact congrArg Bool.not (Bool.eq_iff_iff.mpr same)

def body (f : CNF Nat) : Bool × (System × CNF Nat) :=
  let g := Neighbourhood.MixedAffine.equations f
  let checks := report g f
  (checks.1,(g,f.filter (fun r => !discharged g checks.2 r)))

theorem body_trim (f : CNF Nat) :
    (body f).2 = (Neighbourhood.MixedAffine.equations f,
      trim (Neighbourhood.MixedAffine.equations f,f)) := rfl

theorem body_exact (f : CNF Nat) (a : Nat → Bool) :
    (body f).2.1.Holds a ∧ (body f).2.2.eval a = true ↔ f.eval a = true := by
  rw [body_trim,trim_eq]
  have implication (full : f.eval a = true) : (Neighbourhood.MixedAffine.equations f).Holds a := by
    have models := (Neighbourhood.MixedAffine.detach_exact (Neighbourhood.MixedAffine.fromCNF f) a).mpr
      (by simpa using full)
    simpa [Neighbourhood.MixedAffine.Valid,Neighbourhood.MixedAffine.detach,Neighbourhood.MixedAffine.common,
      Neighbourhood.MixedAffine.fromCNF] using models.1
  exact ⟨fun ⟨g,rest⟩ => (AffineAbsorption.retain_exact (Neighbourhood.MixedAffine.equations f,f) a g).mp rest,
    fun h => ⟨implication h,
      (AffineAbsorption.retain_exact (Neighbourhood.MixedAffine.equations f,f) a (implication h)).mpr h⟩⟩

theorem body_live (f : CNF Nat) : (body f).1 = true ↔ XORSAT.Satisfiable (body f).2.1 := report_live _ _

def verdict (p : Bool × (System × CNF Nat)) : Option Bool :=
  if !p.1 then some false
  else if p.2.2.isEmpty then some true
  else none

def solve (f : CNF Nat) : Option Bool := verdict (body f)

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable := by
  unfold solve verdict at h
  cases live : (body f).1
  · have no : ¬ f.Satisfiable := by
      rintro ⟨a,m⟩
      have yes := (body_live f).mpr ⟨a,((body_exact f a).mpr m).1⟩
      rw [live] at yes
      contradiction
    have bit : false = b := Option.some.inj (by simpa [live] using h)
    subst b
    simp [no]
  · have sat := (body_live f).mp live
    cases empty : (body f).2.2.isEmpty
    · simp [live,empty] at h
    · have bit : true = b := Option.some.inj (by simpa [live,empty] using h)
      obtain ⟨a,ha⟩ := sat
      have shape : (body f).2.2 = [] := List.isEmpty_iff.mp empty
      have yes : f.Satisfiable := ⟨a,(body_exact f a).mp ⟨ha,by simp [shape]⟩⟩
      subst b
      simp [yes]

theorem solve_of_cover {f : CNF Nat} (model : f.Satisfiable)
    (complete : ∀ a,(Neighbourhood.MixedAffine.equations f).Holds a → f.eval a = true) :
    solve f = some true := by
  obtain ⟨a,yes⟩ := model
  have live : (body f).1 = true := (body_live f).mpr ⟨a,((body_exact f a).mpr yes).1⟩
  have empty : (body f).2.2 = [] := by
    rw [body_trim]
    change trim (Neighbourhood.MixedAffine.equations f,f) = []
    rw [trim_eq]
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have implied := (AffineAbsorption.affineImplies_exact _ _).mpr
      (fun w core => (CNF.eval_eq_true_iff ..).mp (complete w core) r hr)
    simp [implied]
  simp [solve,verdict,live,empty]

def projectedBody (q : CNF Nat × List Nat) : System × CNF Nat :=
  AffineAbsorption.project ((body q.1).2,q.2)

theorem projectedBody_eq (q : CNF Nat × List Nat) : projectedBody q = AffineAbsorption.reduce q := by
  simp only [projectedBody,AffineAbsorption.reduce,AffineAbsorption.prepare,body_trim,trim_eq]

end CanonicalResidual.AffineClauseBatch
