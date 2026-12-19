import ResidualAutarkyConsensusNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsOracle

/-! Omission sets of paying partial assignments of a binary CNF form a graph independence system. -/
namespace CanonicalResidual.SeedAutarky.OmissionGraph

open Cslib.Logic.PL
open PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build)
open GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK pinOK_exact)

abbrev Names := List Nat
abbrev Edges := List (Nat × Nat)

def keep (omitted : Names) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => !(omitted.contains l.1))

def cut (f : CNF Nat) (omitted : Names) : CNF Nat := f.map (keep omitted)

def PaysWithout (f : CNF Nat) (omitted : Names) : Prop := (cut f omitted).Satisfiable

def hasName (v : Nat) (r : Clause Nat) : Bool := r.any (fun l => l.1 == v)

def adjacent (f : CNF Nat) (v : Nat) : Marks :=
  (f.filter (hasName v)).flatMap fun r => r.filter fun l => l.1 != v

def requests (f : CNF Nat) (omitted : Names) : Marks := omitted.flatMap (adjacent f)

def uncovered (f : CNF Nat) (omitted : Names) : Bool :=
  f.any (fun r => r.all (fun l => omitted.contains l.1))

def probe (g : CNF Nat × Oracle) (omitted : Names) : Bool :=
  !uncovered g.1 omitted && pinOK (g.2,requests g.1 omitted)

set_option maxHeartbeats 820000

theorem cut_eval (f : CNF Nat) (omitted : Names) (a : Nat → Bool) :
    (cut f omitted).eval a = true ↔
      ∀ r ∈ f,∃ l ∈ r,l.1 ∉ omitted ∧ l.eval a = true := by
  simp [cut,CNF.eval_map_eq_true_iff,Clause.eval_eq_true_iff,keep,List.mem_filter,and_assoc]

theorem uncovered_exact {f : CNF Nat} {omitted : Names} :
    uncovered f omitted = true ↔ ∃ r ∈ f,∀ l ∈ r,l.1 ∈ omitted := by
  simp [uncovered,List.any_eq_true,List.all_eq_true]

theorem adjacent_mem {f : CNF Nat} {v : Nat} {q : Lit} :
    q ∈ adjacent f v ↔ ∃ r ∈ f,∃ p ∈ r,p.1 = v ∧ q ∈ r ∧ q.1 ≠ v := by
  simp only [adjacent,List.mem_flatMap,List.mem_filter,hasName,List.any_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨r,⟨hr,p,hp,eq⟩,hq,other⟩
    exact ⟨r,hr,p,hp,eq,hq,other⟩
  · rintro ⟨r,hr,p,hp,eq,hq,other⟩
    exact ⟨r,⟨hr,p,hp,eq⟩,hq,other⟩

private theorem two_cover {r : Clause Nat} {p q : Lit}
    (small : r.length ≤ 2) (hp : p ∈ r) (hq : q ∈ r) (apart : p ≠ q) :
    ∀ w ∈ r,w = p ∨ w = q := by
  rcases r with _ | ⟨l,_ | ⟨m,rest⟩⟩
  · simp at hp
  · have left := List.mem_singleton.mp hp
    have right := List.mem_singleton.mp hq
    exact (apart (left.trans right.symm)).elim
  · have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using small)
    subst rest
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq ⊢
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · contradiction
    · exact fun _ h => h
    · exact fun _ h => h.symm
    · contradiction

theorem paying_is_pinned {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (omitted : Names) (a : Nat → Bool) :
    (cut f omitted).eval a = true ↔
      uncovered f omitted = false ∧ f.eval a = true ∧ GuardAnchorChain.Fits (requests f omitted) a := by
  rw [cut_eval]
  constructor
  · intro pays
    have room : uncovered f omitted = false := by
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨r,hr,lost⟩ := uncovered_exact.mp h
      obtain ⟨l,hl,stays,_⟩ := pays r hr
      exact stays (lost l hl)
    refine ⟨room,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r hr
      obtain ⟨l,hl,_,works⟩ := pays r hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp works⟩
    · intro q hq
      obtain ⟨v,vIn,used⟩ := List.mem_flatMap.mp hq
      obtain ⟨r,hr,p,hp,name,qIn,apart⟩ := adjacent_mem.mp used
      obtain ⟨l,lIn,stays,works⟩ := pays r hr
      rcases two_cover (width r hr) hp qIn (fun eq => apart (eq ▸ name)) l lIn with eq | eq
      · exact (stays (show l.1 ∈ omitted by rw [eq,name]; exact vIn)).elim
      · exact eq ▸ works
  · rintro ⟨room,base,pins⟩ r hr
    by_cases touched : ∃ p ∈ r,p.1 ∈ omitted
    · obtain ⟨p,hp,used⟩ := touched
      have someRemains : ∃ q ∈ r,q.1 ∉ omitted := by
        by_contra! none
        have dead := uncovered_exact.mpr ⟨r,hr,none⟩
        rw [room] at dead
        contradiction
      obtain ⟨q,hq,stays⟩ := someRemains
      have apart : q.1 ≠ p.1 := fun eq => stays (eq ▸ used)
      have demand : q ∈ requests f omitted := List.mem_flatMap.mpr
        ⟨p.1,used,adjacent_mem.mpr ⟨r,hr,p,hp,rfl,hq,apart⟩⟩
      exact ⟨q,hq,stays,pins q demand⟩
    · obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp base r hr)
      exact ⟨l,hl,fun h => touched ⟨l,hl,h⟩,(Literal.eval_eq_true_iff ..).mpr good⟩

theorem probe_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (omitted : Names) :
    probe (f,build f) omitted = true ↔ PaysWithout f omitted := by
  simp only [probe,Bool.and_eq_true,Bool.not_eq_true',pinOK_exact width,PaysWithout,CNF.Satisfiable]
  exact ⟨fun ⟨room,a,h,fit⟩ => ⟨a,(paying_is_pinned width omitted a).mpr ⟨room,h,fit⟩⟩,
    fun ⟨a,h⟩ => let ⟨room,base,fit⟩ := (paying_is_pinned width omitted a).mp h; ⟨room,a,base,fit⟩⟩

theorem monotone_omission {f : CNF Nat} {s t : Names} (sub : s ⊆ t) :
    PaysWithout f t → PaysWithout f s := by
  rintro ⟨a,h⟩
  refine ⟨a,(cut_eval ..).mpr (fun r hr => ?_)⟩
  obtain ⟨l,hl,stays,good⟩ := (cut_eval ..).mp h r hr
  exact ⟨l,hl,fun off => stays (sub off),good⟩

theorem omission_pairwise {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (omitted : Names) :
    PaysWithout f omitted ↔ f.Satisfiable ∧
      ∀ v ∈ omitted,∀ w ∈ omitted,PaysWithout f [v,w] := by
  constructor
  · intro h
    refine ⟨?_,fun v hv w hw => monotone_omission ?_ h⟩
    · obtain ⟨a,paid⟩ := h
      exact ⟨a,((paying_is_pinned width omitted a).mp paid).2.1⟩
    · intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact hv
      · exact hw
  · rintro ⟨base,pairs⟩
    apply (probe_exact width omitted).mp
    simp only [probe,Bool.and_eq_true,Bool.not_eq_true',pinOK,List.all_eq_true]
    have live : (build f).1 = false := by
      apply Bool.eq_false_iff.mpr
      intro no
      exact (GuardImplicationTable.conflict_exact width).mp no base
    refine ⟨?_,live,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro allGone
      obtain ⟨r,hr,gone⟩ := uncovered_exact.mp allGone
      have rNonempty : r ≠ [] := by
        intro eq
        obtain ⟨a,model⟩ := base
        have bad := (CNF.eval_eq_true_iff ..).mp model r hr
        simp [eq] at bad
      have two : ∃ l ∈ r,∃ q ∈ r,∀ t ∈ r,t = l ∨ t = q := by
        have len := width r hr
        rcases r with _ | ⟨l,_ | ⟨q,rest⟩⟩
        · contradiction
        · exact ⟨l,by simp,l,by simp,by simp⟩
        · have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
          subst rest
          exact ⟨l,by simp,q,by simp,by simp⟩
      obtain ⟨l,hl,q,hq,all⟩ := two
      obtain ⟨a,paid⟩ := pairs l.1 (gone l hl) q.1 (gone q hq)
      obtain ⟨w,hw,retained,_⟩ := (cut_eval ..).mp paid r hr
      exact retained ((all w hw).elim (fun eq => eq ▸ List.mem_cons_self) (fun eq => eq ▸ by simp))
    · intro p pIn q qIn
      obtain ⟨u,uo,one⟩ := List.mem_flatMap.mp pIn
      obtain ⟨v,vo,two⟩ := List.mem_flatMap.mp qIn
      have picked := (probe_exact width [u,v]).mpr (pairs u uo v vo)
      simp only [probe,Bool.and_eq_true,Bool.not_eq_true',pinOK,List.all_eq_true] at picked
      exact picked.2.2 p (List.mem_flatMap.mpr ⟨u,by simp,one⟩)
        q (List.mem_flatMap.mpr ⟨v,by simp,two⟩)

abbrev Report := Bool × Edges

def links (g : CNF Nat × Oracle) : Edges :=
  g.1.distinctVars.flatMap fun v =>
    (g.1.distinctVars.filter (fun w => !probe g [v,w])).map (fun w => (v,w))

def summarize (f : CNF Nat) : Report :=
  let g := build f
  (g.1,links (f,g))

def allows (report : Report) (omitted : Names) : Bool :=
  !report.1 && !(report.2.any fun e => omitted.contains e.1 && omitted.contains e.2)

theorem link_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {v w : Nat} :
    (v,w) ∈ (summarize f).2 ↔
      v ∈ f.vars ∧ w ∈ f.vars ∧ ¬ PaysWithout f [v,w] := by
  have rejects : probe (f,build f) [v,w] = false ↔ ¬ PaysWithout f [v,w] :=
    Bool.eq_false_iff.trans (not_congr (probe_exact width _))
  simp [links,summarize,List.mem_flatMap,List.mem_map,List.mem_filter,CNF.mem_distinctVars,rejects]

private theorem restrict_inventory (f : CNF Nat) (omitted : Names) :
    cut f (omitted.filter (fun v => f.distinctVars.contains v)) = cut f omitted := by
  unfold cut
  apply List.map_congr_left
  intro r hr
  unfold keep
  apply List.filter_congr
  intro v hv
  have live : v.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,v.2,hv⟩)
  simp [live]

theorem summarize_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (omitted : Names) :
    allows (summarize f) omitted = true ↔ PaysWithout f omitted := by
  have base : (summarize f).1 = false ↔ f.Satisfiable := by
    change (build f).1 = false ↔ f.Satisfiable
    have conflict : (build f).1 = true ↔ ¬f.Satisfiable :=
      GuardImplicationTable.conflict_exact width
    exact Bool.eq_false_iff.trans ((not_congr conflict).trans not_not)
  simp only [allows,Bool.and_eq_true,Bool.not_eq_true',base]
  constructor
  · rintro ⟨sat,noEdge⟩
    have inside : PaysWithout f (omitted.filter (fun v => f.distinctVars.contains v)) := by
      apply (omission_pairwise width _).mpr
      refine ⟨sat,?_⟩
      intro v hv w hw
      have vIn := List.mem_filter.mp hv
      have wIn := List.mem_filter.mp hw
      by_contra fails
      have edge := (link_exact width).mpr
        ⟨CNF.mem_distinctVars.mp (List.contains_iff_mem.mp vIn.2),
          CNF.mem_distinctVars.mp (List.contains_iff_mem.mp wIn.2),fails⟩
      exact (Bool.eq_false_iff.mp noEdge) (List.any_eq_true.mpr ⟨(v,w),edge,by simp [vIn.1,wIn.1]⟩)
    simpa only [PaysWithout,restrict_inventory] using inside
  · intro yes
    have each := (omission_pairwise width _).mp yes
    refine ⟨each.1,?_⟩
    apply Bool.eq_false_iff.mpr
    intro hits
    obtain ⟨⟨v,w⟩,edge,blocked⟩ := List.any_eq_true.mp hits
    have occurs : v ∈ omitted ∧ w ∈ omitted := by simpa using blocked
    exact ((link_exact width).mp edge).2.2 (each.2 v occurs.1 w occurs.2)

def graphFormula (graph : Edges) : CNF Nat := graph.map (fun e => [(e.1,true),(e.2,true)])

theorem graph_realized (graph : Edges) (omitted : Names) :
    PaysWithout (graphFormula graph) omitted ↔
      ∀ e ∈ graph, e.1 ∉ omitted ∨ e.2 ∉ omitted := by
  constructor
  · rintro ⟨a,yes⟩ ⟨u,v⟩ used
    have row : [(u,true),(v,true)] ∈ graphFormula graph := List.mem_map_of_mem used
    obtain ⟨l,hl,away,_⟩ := (cut_eval ..).mp yes _ row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl away
    · exact Or.inr away
  · intro ok
    refine ⟨fun _ => true,(cut_eval ..).mpr ?_⟩
    intro r hr
    obtain ⟨⟨u,v⟩,used,rfl⟩ := List.mem_map.mp hr
    rcases ok (u,v) used with left | right
    · exact ⟨(u,true),by simp,left,rfl⟩
    · exact ⟨(v,true),by simp,right,rfl⟩

end CanonicalResidual.SeedAutarky.OmissionGraph
