import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrence

namespace CanonicalResidual.NAE.LowOccurrence.GuardedPairs

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def withinOccurrences (old new : Formula) : Bool :=
  new.distinctVars.all (fun x => decide (new.vars.count x ≤ old.vars.count x))

theorem within_iff {old new : Formula} :
    withinOccurrences old new = true ↔ new.vars.Subperm old.vars := by
  rw [List.subperm_iff_count]
  constructor
  · intro yes x
    by_cases live : x ∈ new.vars
    · exact of_decide_eq_true
        (List.all_eq_true.mp yes x (CNF.mem_distinctVars.mpr live))
    · rw [List.count_eq_zero_of_not_mem live]
      exact Nat.zero_le _
  · intro bounded
    exact List.all_eq_true.mpr (fun x _ => decide_eq_true (bounded x))

def summarize (incident : Formula) (v : Nat) : Option Formula :=
  match incident with
  | [r,s,t] =>
    let summary := pairFusions v [r,s,t]
    if withinOccurrences incident summary then some summary else none
  | _ => replacement incident v

private theorem clean_one (r : Row) : (clean r).length ≤ 1 := by
  unfold clean
  split <;> simp

theorem summarize_spec {incident summary : Formula} {v : Nat}
    (pass : summarize incident v = some summary) :
    summary = pairFusions v incident ∧ summary.vars.Subperm incident.vars ∧
      summary.length ≤ incident.length ∧ incident ≠ [] := by
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,_ | ⟨u,us⟩⟩⟩⟩
  · contradiction
  · have base : replacement [r] v = some summary := pass
    obtain rfl := (Option.some.inj base).symm
    exact ⟨rfl,(replacement_names base).subperm,(replacement_strict base).le,List.cons_ne_nil _ _⟩
  · have base : replacement [r,s] v = some summary := pass
    obtain rfl := (Option.some.inj base).symm
    exact ⟨by simp [pairFusions],(replacement_names base).subperm,
      (replacement_strict base).le,List.cons_ne_nil _ _⟩
  · change (if withinOccurrences [r,s,t] (pairFusions v [r,s,t]) then
        some (pairFusions v [r,s,t]) else none) = some summary at pass
    split at pass
    next yes =>
      obtain rfl := (Option.some.inj pass).symm
      refine ⟨rfl,within_iff.mp yes,?_,List.cons_ne_nil _ _⟩
      have rs := clean_one (fused v r s)
      have rt := clean_one (fused v r t)
      have st := clean_one (fused v s t)
      simp [pairFusions]
      omega
    next _ => contradiction
  · contradiction

def offer (f : Formula) (v : Nat) : Option Formula :=
  (summarize (hitRows f v) v).map (· ++ restRows f v)

structure ValidEdit (f g : Formula) : Prop where
  projected : Projects f g
  shape : DistinctNames g
  rows : g.length ≤ f.length
  names : g.vars.Subperm f.vars
  drops : g.vars.length < f.vars.length

theorem offer_valid {f g : Formula} (shape : DistinctNames f) (wide : Wide f)
    {v : Nat} (found : offer f v = some g) : ValidEdit f g := by
  obtain ⟨summary,pass,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨rfl,limited,rows,someRows⟩ := summarize_spec pass
  let kept := projectByPairs f v
  have names : kept.vars.Subperm f.vars := by
    unfold kept projectByPairs
    rw [vars_append]
    have before := (vars_perm (hit_rest_perm f v)).subperm
    rw [vars_append] at before
    exact (limited.append (.refl _)).trans before
  have live : v ∈ f.vars := by
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ someRows
    obtain ⟨l,mem,eq⟩ := carries_exact.mp (mem_hitRows.mp used).2
    exact CNF.mem_vars.mpr ⟨r,(mem_hitRows.mp used).1,l.2,by cases l; simp_all⟩
  have strict : kept.vars.length < f.vars.length := by
    by_contra h
    have same := names.perm_of_length_le (Nat.le_of_not_gt h)
    exact project_by_pairs_omits f v (same.mem_iff.mpr live)
  refine ⟨project_by_pairs_projects shape wide v,?_,?_,names,strict⟩
  · intro q used
    rcases List.mem_append.mp used with new | old
    · exact pair_fusions_distinct v _ q new
    · exact shape q (mem_restRows.mp old).1
  · have old := (hit_rest_perm f v).length_eq
    simp only [List.length_append] at old ⊢
    omega

def locate (f : Formula) : Option Formula := f.distinctVars.findSome? (offer f)

def step (f : Formula) : Formula :=
  if smallRow f then f else (locate f).getD f

theorem step_valid {f : Formula} (shape : DistinctNames f) :
    DistinctNames (step f) ∧ Projects f (step f) ∧ (step f).length ≤ f.length ∧
      (step f).vars.Subperm f.vars ∧
      (step f ≠ f → (step f).vars.length < f.vars.length) := by
  by_cases small : smallRow f = true
  · rw [step,ite_eq_left small]
    exact ⟨shape,Projects.refl f,le_rfl,.refl _,fun h => (h rfl).elim⟩
  cases chosen : locate f with
  | none =>
    rw [step,ite_eq_right small,chosen]
    exact ⟨shape,Projects.refl f,le_rfl,.refl _,fun h => (h rfl).elim⟩
  | some g =>
    obtain ⟨v,_,matchV⟩ := List.exists_of_findSome?_eq_some chosen
    have found := offer_valid shape (not_small_wide small) matchV
    rw [step,ite_eq_right small,chosen]
    exact ⟨found.shape,found.projected,found.rows,found.names,fun _ => found.drops⟩

def rounds (f : Formula) (i : Nat) : Formula := step^[i] f

def close (f : Formula) : Formula :=
  rounds (normalize f) (normalize f).vars.length

structure ValidRun (f g : Formula) : Prop where
  shape : DistinctNames g
  projected : Projects f g
  rows : g.length ≤ f.length
  names : g.vars.Subperm f.vars

theorem rounds_valid {f : Formula} (shape : DistinctNames f) (i : Nat) :
    ValidRun f (rounds f i) := by
  induction i with
  | zero => exact ⟨shape,Projects.refl f,le_rfl,.refl _⟩
  | succ i ih =>
    rw [rounds,Function.iterate_succ_apply']
    obtain ⟨proper,projected,rows,names,_⟩ := step_valid ih.shape
    exact ⟨proper,ih.projected.trans projected names.subset,rows.trans ih.rows,names.trans ih.names⟩

private theorem unsettled_spends {f : Formula} (shape : DistinctNames f) (i : Nat)
    (live : step (rounds f i) ≠ rounds f i) : (rounds f i).vars.length + i ≤ f.vars.length := by
  induction i with
  | zero => simp [rounds]
  | succ i ih =>
    rw [rounds,Function.iterate_succ_apply'] at live ⊢
    change (step (rounds f i)).vars.length + (i+1) ≤ f.vars.length
    have active : step (rounds f i) ≠ rounds f i := fun same => live (congrArg step same)
    have strict := (step_valid (rounds_valid shape i).shape).2.2.2.2 active
    have budget := ih active
    omega

theorem close_fixed (f : Formula) : step (close f) = close f := by
  by_contra live
  have bound : (close f).vars.length + (normalize f).vars.length ≤ (normalize f).vars.length :=
    unsettled_spends (normalize_distinct f) _ live
  have empty : (close f).vars = [] := List.eq_nil_of_length_eq_zero (by omega)
  have nodes : (close f).distinctVars = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x used
    exact List.not_mem_nil (empty ▸ CNF.mem_distinctVars.mp used)
  exact live (by simp [step,locate,nodes])

theorem close_projects (f : Formula) : Projects f (close f) := by
  have norm : Projects f (normalize f) := by
    intro a
    constructor
    · exact fun yes => ⟨a,(normalize_exact a f).mp yes,fun _ _ => rfl⟩
    · rintro ⟨b,live,agrees⟩
      exact (CNF.evalNAE_congr agrees).symm.trans ((normalize_exact b f).mpr live)
  have safe := rounds_valid (normalize_distinct f) (normalize f).vars.length
  exact norm.trans safe.projected safe.names.subset

theorem close_no_eligible_offer (f : Formula) (wide : smallRow (close f) ≠ true) {v : Nat}
    (used : v ∈ (close f).vars) : offer (close f) v = none := by
  cases found : offer (close f) v with
  | none => rfl
  | some g =>
    have located : ∃ h, locate (close f) = some h := by
      cases h : locate (close f)
      · have missed := List.findSome?_eq_none_iff.mp h v (CNF.mem_distinctVars.mpr used)
        rw [missed] at found
        contradiction
      · exact ⟨_,rfl⟩
    obtain ⟨h,hs⟩ := located
    obtain ⟨u,_,offered⟩ := List.exists_of_findSome?_eq_some hs
    have sep := offer_valid (rounds_valid (normalize_distinct f) _).shape (not_small_wide wide) offered
    have same : h = close f := by simpa [step,wide,hs] using close_fixed f
    rw [same] at sep
    exact (Nat.lt_irrefl _ sep.drops).elim

theorem close_surviving_degree {f : Formula} (wide : smallRow (close f) ≠ true)
    {v : Nat} (live : v ∈ (close f).vars) : 3 ≤ (close f).vars.count v := by
  have shape := (rounds_valid (normalize_distinct f) (normalize f).vars.length).shape
  have count := hit_count (close f) shape v
  by_contra high
  have positive : 0 < (close f).vars.count v := List.count_pos_iff.mpr live
  have cannot := close_no_eligible_offer f wide live
  unfold offer at cannot
  generalize eq : hitRows (close f) v = incident at count cannot
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · simp at count
    omega
  · contradiction
  · contradiction
  · simp at count
    omega

#print axioms summarize_spec
#print axioms offer_valid
#print axioms close_fixed
#print axioms close_projects
#print axioms close_no_eligible_offer
#print axioms close_surviving_degree

end CanonicalResidual.NAE.LowOccurrence.GuardedPairs

