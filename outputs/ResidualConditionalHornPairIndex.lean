import ResidualConditionalHornPairs

namespace CanonicalResidual.ConditionalHornPairs

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (Head clause)
open GuardedLayerCut.Bank.Horn.Branch.Board (core core_sublist core_unsat)

set_option maxRecDepth 19500
set_option maxHeartbeats 2750000

def tails (rs : List Occurrence) (h : Head) : List (Option Lit) :=
  (rs.filter fun p => p.1 == h).map Prod.snd

private theorem tails_exact {rs : List Occurrence} {h : Head} {t : Option Lit} :
    t ∈ tails rs h ↔ (h,t) ∈ rs := by
  constructor
  · intro used
    obtain ⟨⟨k,s⟩,entry,rfl⟩ := List.mem_map.mp used
    obtain ⟨listed,same⟩ := List.mem_filter.mp entry
    exact (show k = h from beq_iff_eq.mp same) ▸ listed
  · intro used
    exact List.mem_map.mpr ⟨(h,t),List.mem_filter.mpr ⟨used,beq_self_eq_true _⟩,rfl⟩

def common (ts : List (Option Lit)) : Option Lit :=
  match ts with
  | some l :: rest => if rest.all (· == some l) then some l else none
  | _ => none

private theorem common_exact {ts : List (Option Lit)} (live : ts ≠ []) (l : Lit) :
    common ts = some l ↔ ∀ t ∈ ts,t = some l := by
  cases ts with
  | nil => contradiction
  | cons t rest =>
    cases t with
    | none =>
      refine ⟨by simp [common],fun all => ?_⟩
      cases all none List.mem_cons_self
    | some x =>
      constructor
      · intro yes
        change (if rest.all (· == some x) then some x else none) = some l at yes
        split at yes
        next agrees =>
          obtain rfl := Option.some.inj yes
          intro t ht
          rcases List.mem_cons.mp ht with rfl | tail
          · rfl
          · exact beq_iff_eq.mp (List.all_eq_true.mp agrees _ tail)
        next => contradiction
      · intro all
        have same : l = x := (Option.some.inj (all (some x) List.mem_cons_self)).symm
        subst l
        have tail : rest.all (· == some x) = true := List.all_eq_true.mpr
          (fun t ht => beq_iff_eq.mpr (all t (List.mem_cons_of_mem _ ht)))
        simp [common,tail]

def heads (rs : List Occurrence) : List Head := (rs.map Prod.fst).dedup

def pack (rs : List Occurrence) : List Occurrence :=
  (heads rs).map fun h => (h,common (tails rs h))

private theorem headHasTail {rs : List Occurrence} {h : Head} (found : h ∈ heads rs) :
    tails rs h ≠ [] := by
  obtain ⟨⟨k,t⟩,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
  intro empty
  have used := tails_exact.mpr listed
  rw [empty] at used
  exact List.not_mem_nil used

theorem packed_survival {rs : List Occurrence} {h : Head} (found : h ∈ heads rs)
    (v : Nat) (b : Bool) :
    survives (h,common (tails rs h)) v b = true ↔
      ∃ t,(h,t) ∈ rs ∧ survives (h,t) v b = true := by
  have live := headHasTail found
  rw [survives,Bool.and_eq_true]
  constructor
  · rintro ⟨apart,notShared⟩
    have existsTail : ∃ t ∈ tails rs h,t ≠ some (v,b) := by
      by_contra! all
      have same := (common_exact live (v,b)).mpr all
      simp [same] at notShared
    obtain ⟨t,used,distinct⟩ := existsTail
    exact ⟨t,tails_exact.mp used,by simp [survives,apart,distinct]⟩
  · rintro ⟨t,used,retained⟩
    obtain ⟨apart,other⟩ := Bool.and_eq_true_iff.mp retained
    refine ⟨apart,?_⟩
    have missing : common (tails rs h) ≠ some (v,b) := fun eq => by
      simp [(common_exact live (v,b)).mp eq t (tails_exact.mpr used)] at other
    simpa using missing

def unpinned (p : List Occurrence) : Rows := p.map fun r => clause r.1

def branch (p : List Occurrence) (v : Nat) (b : Bool) : Rows :=
  ((p.filter fun r => survives r v b).map fun r => clause r.1)

theorem indexed_branch_mem (rs : List Occurrence) (v : Nat) (b : Bool) (r : Row) :
    r ∈ branch (pack rs) v b ↔ r ∈ branch rs v b := by
  constructor
  · intro a
    obtain ⟨p,stay,rfl⟩ := List.mem_map.mp a
    obtain ⟨here,good⟩ := List.mem_filter.mp stay
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp here
    obtain ⟨t,listed,okay⟩ := (packed_survival hh v b).mp good
    exact List.mem_map.mpr ⟨(h,t),List.mem_filter.mpr ⟨listed,okay⟩,rfl⟩
  · intro a
    obtain ⟨⟨h,t⟩,stay,rfl⟩ := List.mem_map.mp a
    obtain ⟨here,good⟩ := List.mem_filter.mp stay
    have hh : h ∈ heads rs := List.mem_dedup.mpr (List.mem_map_of_mem here)
    have okay := (packed_survival hh v b).mpr ⟨t,here,good⟩
    exact List.mem_map.mpr ⟨(h,common (tails rs h)),List.mem_filter.mpr ⟨List.mem_map_of_mem hh,okay⟩,rfl⟩

private theorem normalize_branch_eval (rs : List Occurrence) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (branch (rs.map normalize) v b).eval a = (branch rs v b).eval a := by
  simp only [branch,List.filter_map,Function.comp_def,normalize_survives,List.map_map]
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,List.forall_mem_map,normalize_eval]

theorem branch_exact {f : Rows} (small : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (branch (pack (recorded f)) v b).eval a = (Orientation.checks (f.restrict v b)).eval a := by
  have commonModel : (branch (pack (recorded f)) v b).eval a = (branch (recorded f) v b).eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,indexed_branch_mem]
  rw [commonModel,recorded,normalize_branch_eval]
  apply Bool.eq_iff_iff.mpr
  change CNF.eval a (liveRows f v b) = true ↔ (Orientation.checks (f.restrict v b)).eval a = true
  simp only [CNF.eval_eq_true_iff,live_mem small]

theorem unpinned_exact {f : Rows} (small : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (unpinned (pack (recorded f))).eval a = (Orientation.checks f).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [unpinned,pack,heads,recorded,CNF.eval_eq_true_iff,List.forall_mem_map,
    List.mem_dedup,normalize_eval,raw,Orientation.checks,List.forall_mem_flatMap]
  refine forall_congr' fun r => imp_congr_right fun used => ?_
  rw [← emit_checks r (small r used),List.forall_mem_map]

def conflict (p : List Occurrence) : List Occurrence :=
  let bad := core (unpinned p)
  p.filter fun entry => bad.contains (clause entry.1)

def affected (p : Occurrence) (b : Bool) : List Nat :=
  [p.1.1.1,p.1.2.1] ++
    (p.2.toList.filter fun l => l.2 == b).map Prod.fst

theorem affected_exact (p : Occurrence) (b : Bool) (v : Nat) :
    v ∈ affected p b ↔ survives p v b = false := by
  obtain ⟨⟨⟨x,s⟩,⟨y,t⟩⟩,tail⟩ := p
  rcases tail with _ | ⟨z,c⟩
  · simp [affected,survives,away,ne_comm]
    tauto
  · cases b <;> cases c <;> simp [affected,survives,away,ne_comm]
    all_goals tauto

def proposed (p : List Occurrence) : List Nat :=
  let bad := conflict p
  let right := bad.flatMap (fun e => affected e true)
  (bad.flatMap (fun e => affected e false)).dedup.filter right.contains

theorem conflict_required {p : List Occurrence} (bad : ¬ (unpinned p).Satisfiable) (v : Nat) (b : Bool)
    (feasible : (branch p v b).Satisfiable) : v ∈ (conflict p).flatMap (fun e => affected e b) := by
  have width : ∀ c ∈ unpinned p,c.length ≤ 2 := by
    intro c hc
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
    exact le_rfl
  have impossible := core_unsat width bad
  by_contra silent
  apply impossible
  obtain ⟨a,model⟩ := feasible
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((core_sublist _).subset used)
  have inConflict : e ∈ conflict p := List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr used⟩
  have live : survives e v b = true := Bool.eq_true_of_not_eq_false (fun fail =>
    silent (List.mem_flatMap.mpr ⟨e,inConflict,(affected_exact ..).mpr fail⟩))
  exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨he,live⟩))

theorem proposed_complete {p : List Occurrence} (bad : ¬ (unpinned p).Satisfiable) (v : Nat)
    (lo : (branch p v false).Satisfiable) (hi : (branch p v true).Satisfiable) : v ∈ proposed p :=
  List.mem_filter.mpr ⟨List.mem_dedup.mpr (conflict_required bad v false lo),
    List.contains_iff_mem.mpr (conflict_required bad v true hi)⟩

theorem proposed_bound (p : List Occurrence) : (proposed p).length ≤ 3 * (conflict p).length := by
  have localBound (e : Occurrence) : (affected e false).length ≤ 3 := by
    obtain ⟨⟨x,y⟩,_ | ⟨z,b⟩⟩ := e
    · simp [affected]
    · cases b <;> simp [affected]
  have bound (es : List Occurrence) : (es.flatMap (fun e => affected e false)).length ≤ 3 * es.length := by
    induction es with
    | nil => exact le_rfl
    | cons e es ih =>
      have each := localBound e
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans (bound (conflict p)))

#print axioms packed_survival
#print axioms indexed_branch_mem
#print axioms branch_exact
#print axioms unpinned_exact
#print axioms affected_exact
#print axioms proposed_complete
#print axioms proposed_bound

end CanonicalResidual.ConditionalHornPairs
