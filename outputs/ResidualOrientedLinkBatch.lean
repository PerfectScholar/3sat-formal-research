import ResidualCompanionCollapse

/-! Eliminate isolated links having one positive ternary premise and one negative
binary premise. Sharing a premise blocks simultaneous selection. -/
namespace CanonicalResidual.OrientedLinkBatch

open Cslib.Logic.PL
open BoundedInputResolution (without join)

set_option maxHeartbeats 950000
set_option maxRecDepth 20000

abbrev Job := Nat × Clause Nat × Clause Nat

def side (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat := f.filter fun r => r.contains (v,b)
def incident (v : Nat) (r : Clause Nat) : Bool := r.any fun l => l.1 == v

def offer (f : CNF Nat) (v : Nat) : Option Job :=
  match side f v true,side f v false with
  | [p],[n] => if p.length == 3 && n.length == 2 then some (v,p,n) else none
  | _,_ => none

def proposed (f : CNF Nat) : List Job := f.distinctVars.filterMap (offer f)

def isolated (js : List Job) (j : Job) : Bool :=
  js.all fun k => (k.1 == j.1) || (!(incident k.1 j.2.1) && !(incident k.1 j.2.2))

def selected (f : CNF Nat) : List Job := (proposed f).filter (isolated (proposed f))

def outside (js : List Job) (r : Clause Nat) : Bool := js.all fun j => !(incident j.1 r)

def emit (j : Job) : Clause Nat := (join j.2.1 j.2.2 (j.1,true)).dedup

def applyJobs (f : CNF Nat) (js : List Job) : CNF Nat :=
  (f.filter (outside js)) ++ js.map emit

def reduce (f : CNF Nat) : CNF Nat := applyJobs f (selected f)

def Ready (f : CNF Nat) (j : Job) : Prop :=
  side f j.1 true = [j.2.1] ∧ side f j.1 false = [j.2.2] ∧ j.2.1.length = 3 ∧ j.2.2.length = 2

structure ValidBatch (f : CNF Nat) (js : List Job) : Prop where
  ready : ∀ j ∈ js, Ready f j
  separate : ∀ {j k}, j ∈ js → k ∈ js → k.1 ≠ j.1 →
    incident k.1 j.2.1 = false ∧ incident k.1 j.2.2 = false

theorem offer_exact {f : CNF Nat} {v : Nat} {j : Job} : offer f v = some j ↔ j.1 = v ∧ Ready f j := by
  constructor
  · intro hit
    unfold offer at hit
    split at hit
    · rename_i p n hp hn
      split at hit
      · rename_i fits
        obtain rfl := (Option.some.inj hit).symm
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp fits
        exact ⟨rfl,hp,hn,beq_iff_eq.mp a,beq_iff_eq.mp b⟩
      · contradiction
    · contradiction
  · rintro ⟨same,hp,hn,wp,wn⟩
    rcases j with ⟨name,p,n⟩
    change name = v at same
    subst v
    simp [offer,hp,hn,wp,wn]

theorem selected_ready {f : CNF Nat} {j : Job} (used : j ∈ selected f) : Ready f j := by
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp (List.mem_filter.mp used).1
  exact (offer_exact.mp hit).2

theorem proposed_ready {f : CNF Nat} {j : Job} (used : j ∈ proposed f) : Ready f j := by
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp used
  exact (offer_exact.mp hit).2

theorem side_mem {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ side f v b ↔ r ∈ f ∧ (v,b) ∈ r := by simp [side]

theorem incident_exact {v : Nat} {r : Clause Nat} :
    incident v r = true ↔ ∃ b, (v,b) ∈ r := by
  constructor
  · intro yes
    obtain ⟨l,seen,eq⟩ := List.any_eq_true.mp yes
    have name : l.1 = v := beq_iff_eq.mp eq
    exact ⟨l.2,(Prod.ext name rfl : l = (v,l.2)) ▸ seen⟩
  · rintro ⟨b,seen⟩
    exact List.any_eq_true.mpr ⟨(v,b),seen,by simp⟩

private theorem positive_input {f : CNF Nat} {j : Job} (ready : Ready f j) :
    j.2.1 ∈ f ∧ (j.1,true) ∈ j.2.1 :=
  side_mem.mp (ready.1.symm ▸ List.mem_singleton_self _)

private theorem negative_input {f : CNF Nat} {j : Job} (ready : Ready f j) :
    j.2.2 ∈ f ∧ (j.1,false) ∈ j.2.2 :=
  side_mem.mp (ready.2.1.symm ▸ List.mem_singleton_self _)

theorem sides_only {f : CNF Nat} {j : Job} (ready : Ready f j) {r : Clause Nat}
    (used : r ∈ f) (touch : incident j.1 r = true) : r = j.2.1 ∨ r = j.2.2 := by
  obtain ⟨b,mem⟩ := incident_exact.mp touch
  have inSide := side_mem.mpr ⟨used,mem⟩
  cases b
  · exact .inr (List.mem_singleton.mp (ready.2.1 ▸ inSide))
  · exact .inl (List.mem_singleton.mp (ready.1 ▸ inSide))

private theorem positive_clean {f : CNF Nat} {j : Job} (ready : Ready f j) : (j.1,false) ∉ j.2.1 := by
  intro wrong
  have same := List.mem_singleton.mp (ready.2.1 ▸ side_mem.mpr ⟨(positive_input ready).1,wrong⟩)
  have length := congrArg List.length same
  have ⟨_,_,wp,wn⟩ := ready
  omega

private theorem negative_clean {f : CNF Nat} {j : Job} (ready : Ready f j) : (j.1,true) ∉ j.2.2 := by
  intro wrong
  have same := List.mem_singleton.mp (ready.1 ▸ side_mem.mpr ⟨(negative_input ready).1,wrong⟩)
  have length := congrArg List.length same
  have ⟨_,_,wp,wn⟩ := ready
  omega

theorem no_shared_premise {f : CNF Nat} {j k : Job} (hj : j ∈ selected f) (hk : k ∈ selected f)
    (distinct : k.1 ≠ j.1) : incident k.1 j.2.1 = false ∧ incident k.1 j.2.2 = false := by
  have accepted := List.all_eq_true.mp (List.mem_filter.mp hj).2 k (List.mem_filter.mp hk).1
  simpa [distinct] using accepted

private theorem eq_job {f : CNF Nat} {j k : Job} (hj : Ready f j) (hk : Ready f k) (same : j.1 = k.1) : j = k := by
  apply Prod.ext same
  have lp : [j.2.1] = [k.2.1] := hj.1.symm.trans (by simpa only [same] using hk.1)
  have rp : [j.2.2] = [k.2.2] := hj.2.1.symm.trans (by simpa only [same] using hk.2.1)
  exact Prod.ext (List.singleton_inj.mp lp) (List.singleton_inj.mp rp)

private theorem emit_subsets {j : Job} {l : Literal Nat} (used : l ∈ emit j) :
    l ∈ without (j.1,true) j.2.1 ∨ l ∈ without (j.1,false) j.2.2 :=
  List.mem_append.mp (List.mem_dedup.mp used)

private theorem emit_eval (j : Job) (a : Nat → Bool) :
    (emit j).eval a = ((without (j.1,true) j.2.1).eval a || (without (j.1,false) j.2.2).eval a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,Bool.or_eq_true]
  constructor
  · rintro ⟨l,used,yes⟩
    exact (emit_subsets used).imp (fun h => ⟨l,h,yes⟩) (fun h => ⟨l,h,yes⟩)
  · rintro (⟨l,h,yes⟩ | ⟨l,h,yes⟩)
    · exact ⟨l,List.mem_dedup.mpr (List.mem_append_left _ h),yes⟩
    · exact ⟨l,List.mem_dedup.mpr (List.mem_append_right _ h),yes⟩

private theorem off_selected {js : List Job} {r : Clause Nat} (out : outside js r = true) {l : Literal Nat}
    (used : l ∈ r) : ∀ j ∈ js, j.1 ≠ l.1 := by
  intro j hj same
  have off := List.all_eq_true.mp out j hj
  have on := incident_exact.mpr ⟨l.2,(Prod.ext same.symm rfl : l = (j.1,l.2)) ▸ used⟩
  simp [on] at off

private theorem off_body {f : CNF Nat} {js : List Job} (valid : ValidBatch f js) {j : Job} (hj : j ∈ js) {l : Literal Nat} :
    (l ∈ without (j.1,true) j.2.1 ∨ l ∈ without (j.1,false) j.2.2) → ∀ k ∈ js, k.1 ≠ l.1 := by
  intro used k hk hit
  have ready := valid.ready j hj
  by_cases eq : k.1 = j.1
  · have name : l.1 = j.1 := hit.symm.trans eq
    rcases used with left | right
    · obtain ⟨mem,off⟩ := List.mem_filter.mp left
      cases sign : l.2
      · exact positive_clean ready ((Prod.ext name sign : l = (j.1,false)) ▸ mem)
      · exact (bne_iff_ne.mp off) (Prod.ext name sign)
    · obtain ⟨mem,off⟩ := List.mem_filter.mp right
      cases sign : l.2
      · exact (bne_iff_ne.mp off) (Prod.ext name sign)
      · exact negative_clean ready ((Prod.ext name sign : l = (j.1,true)) ▸ mem)
  · have ⟨offLeft,offRight⟩ := valid.separate hj hk eq
    have lit : l = (k.1,l.2) := Prod.ext hit.symm rfl
    rcases used with left | right
    · have yes := incident_exact.mpr ⟨l.2,lit ▸ (List.mem_filter.mp left).1⟩
      rw [offLeft] at yes
      contradiction
    · have yes := incident_exact.mpr ⟨l.2,lit ▸ (List.mem_filter.mp right).1⟩
      rw [offRight] at yes
      contradiction

def repair (js : List Job) (a : Nat → Bool) (v : Nat) : Bool :=
  ((js.find? fun j => j.1 == v).map fun j => !((without (v,true) j.2.1).eval a)).getD (a v)

private theorem repair_outside {js : List Job} (a : Nat → Bool) {v : Nat} (off : ∀ j ∈ js,j.1 ≠ v) :
    repair js a v = a v := by
  have missing : (js.find? fun j => j.1 == v) = none := List.find?_eq_none.mpr fun j hj => by simp [off j hj]
  simp [repair,missing]

private theorem repair_at {f : CNF Nat} {js : List Job} (valid : ValidBatch f js) {j : Job} (hj : j ∈ js) (a : Nat → Bool) :
    repair js a j.1 = !((without (j.1,true) j.2.1).eval a) := by
  cases found : js.find? (fun k => k.1 == j.1) with
  | none => exact ((List.find?_eq_none.mp found j hj) (by simp)).elim
  | some k =>
    have eq := eq_job (valid.ready k (List.mem_of_find?_eq_some found)) (valid.ready j hj)
      (beq_iff_eq.mp (List.find?_some (p := fun t : Job => t.1 == j.1) found))
    simp [repair,found,eq]

theorem applyJobs_exact {f : CNF Nat} {js : List Job} (valid : ValidBatch f js) (a : Nat → Bool) :
    (applyJobs f js).eval a = true ↔ ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, (∀ j ∈ js,j.1 ≠ v) → b v = a v := by
  change CNF.eval a ((f.filter (outside js)) ++ js.map emit) = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨rest,derived⟩
    refine ⟨repair js a,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ off => repair_outside a off⟩
    intro r used
    cases flag : outside js r
    · have exists_ : ∃ j ∈ js, incident j.1 r = true := by
        by_contra absent
        push Not at absent
        have all : outside js r = true := List.all_eq_true.mpr fun j hj => by
          simp [Bool.eq_false_of_not_eq_true (absent j hj)]
        simp [flag] at all
      obtain ⟨j,hj,hit⟩ := exists_
      have ready := valid.ready j hj
      have joined := (CNF.eval_eq_true_iff ..).mp derived _ (List.mem_map_of_mem hj)
      rw [emit_eval,Bool.or_eq_true_iff] at joined
      have carry (l : Literal Nat) (body : l ∈ without (j.1,true) j.2.1 ∨ l ∈ without (j.1,false) j.2.2) :
          repair js a l.1 = a l.1 := repair_outside a (off_body valid hj body)
      rcases sides_only ready used hit with rfl | rfl
      · cases active : (without (j.1,true) j.2.1).eval a
        · refine (Clause.eval_eq_true_iff ..).mpr ⟨(j.1,true),(positive_input ready).2,?_⟩
          change repair js a j.1 = true
          rw [repair_at valid hj a,active]
          rfl
        · obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp active
          exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,(carry l (.inl hl)).trans on⟩
      · cases active : (without (j.1,true) j.2.1).eval a
        · rw [active] at joined
          obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp (joined.resolve_left Bool.false_ne_true)
          exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,(carry l (.inr hl)).trans on⟩
        · refine (Clause.eval_eq_true_iff ..).mpr ⟨(j.1,false),(negative_input ready).2,?_⟩
          change repair js a j.1 = false
          rw [repair_at valid hj a,active]
          rfl
    · have on := (CNF.eval_eq_true_iff ..).mp rest r (List.mem_filter.mpr ⟨used,flag⟩)
      exact (Clause.eval_congr (fun l hl => repair_outside a (off_selected flag hl))).trans on
  · rintro ⟨b,model,agrees⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro r used
      obtain ⟨old,out⟩ := List.mem_filter.mp used
      exact (Clause.eval_congr (fun l hl => (agrees l.1 (off_selected out hl)).symm)).trans
        ((CNF.eval_eq_true_iff ..).mp model r old)
    · intro r used
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
      have ready := valid.ready j hj
      have left := (CNF.eval_eq_true_iff ..).mp model _ (positive_input ready).1
      have right := (CNF.eval_eq_true_iff ..).mp model _ (negative_input ready).1
      have on := BoundedInputResolution.join_sound j.2.1 j.2.2 (j.1,true) b left right
      have same : (emit j).eval b = true := by
        obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp on
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr hl,value⟩
      exact (Clause.eval_congr (fun l hl => (agrees l.1 (off_body valid hj (emit_subsets hl))).symm)).trans same

theorem selected_valid (f : CNF Nat) : ValidBatch f (selected f) :=
  ⟨fun _ => selected_ready,no_shared_premise⟩

theorem reduce_exact (f : CNF Nat) (a : Nat → Bool) :
    (reduce f).eval a = true ↔ ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, (∀ j ∈ selected f,j.1 ≠ v) → b v = a v :=
  applyJobs_exact (selected_valid f) a

theorem applyJobs_sat {f : CNF Nat} {js : List Job} (valid : ValidBatch f js) :
    (applyJobs f js).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := (applyJobs_exact valid a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(applyJobs_exact valid a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable :=
  applyJobs_sat (selected_valid f)

theorem emit_width {f : CNF Nat} {j : Job} (ready : Ready f j) : (emit j).length ≤ 3 := by
  have left : (without (j.1,true) j.2.1).length < j.2.1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,(positive_input ready).2,by simp⟩
  have right : (without (j.1,false) j.2.2).length < j.2.2.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,(negative_input ready).2,by simp⟩
  obtain ⟨_,_,wp,wn⟩ := ready
  rw [wp] at left
  rw [wn] at right
  exact (List.dedup_sublist _).length_le.trans (by
    change (without (j.1,true) j.2.1 ++ without (j.1,false) j.2.2).length ≤ 3
    rw [List.length_append]
    omega)

theorem applyJobs_width {f : CNF Nat} {js : List Job} (valid : ValidBatch f js)
    (small : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ applyJobs f js,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with outside_ | new
  · exact small r (List.mem_filter.mp outside_).1
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp new
    exact emit_width (valid.ready j hj)

theorem reduce_width {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ reduce f,r.length ≤ 3 :=
  applyJobs_width (selected_valid _) small

theorem selected_nodup (f : CNF Nat) : (selected f).Nodup := by
  have distinct (xs : List Nat) (unique : xs.Nodup) : (xs.filterMap (offer f)).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons v xs ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
      cases found : offer f v with
      | none => simpa [List.filterMap_cons,found] using ih tail
      | some j =>
        have never : j ∉ xs.filterMap (offer f) := by
          intro used
          obtain ⟨u,hu,here⟩ := List.mem_filterMap.mp used
          have eq : u = v := (offer_exact.mp here).1.symm.trans (offer_exact.mp found).1
          exact absent (eq ▸ hu)
        simpa [List.filterMap_cons,found] using List.nodup_cons.mpr ⟨never,ih tail⟩
  exact (distinct _ (CNF.nodup_distinctVars f)).filter _

theorem applyJobs_length {f : CNF Nat} {js : List Job} (valid : ValidBatch f js)
    (unique : js.Nodup) : (applyJobs f js).length + js.length ≤ f.length := by
  let ps := js.map fun j => j.2.1
  let ns := js.map fun j => j.2.2
  have posUnique : ps.Nodup := List.Nodup.map_on (fun j hj k hk same => by
    by_cases names : k.1 = j.1
    · exact eq_job (valid.ready j hj) (valid.ready k hk) names.symm
    · have hit := incident_exact.mpr ⟨true,(positive_input (valid.ready k hk)).2⟩
      change j.2.1 = k.2.1 at same
      rw [← same,(valid.separate hj hk names).1] at hit
      contradiction) unique
  have negUnique : ns.Nodup := List.Nodup.map_on (fun j hj k hk same => by
    by_cases names : k.1 = j.1
    · exact eq_job (valid.ready j hj) (valid.ready k hk) names.symm
    · have hit := incident_exact.mpr ⟨false,(negative_input (valid.ready k hk)).2⟩
      change j.2.2 = k.2.2 at same
      rw [← same,(valid.separate hj hk names).2] at hit
      contradiction) unique
  have both : (ps ++ ns).Nodup := by
    refine List.nodup_append.mpr ⟨posUnique,negUnique,?_⟩
    intro l hl r hr same
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    have length := congrArg List.length same
    rw [(valid.ready j hj).2.2.1,(valid.ready k hk).2.2.2] at length
    contradiction
  have removed_row {r : Clause Nat} (source : r ∈ f) {j : Job} (hj : j ∈ js)
      (hit : incident j.1 r = true) : r ∈ f.filter (fun r => !(outside js r)) := by
    refine List.mem_filter.mpr ⟨source,?_⟩
    have failed : outside js r = false := by
      apply Bool.eq_false_of_not_eq_true
      intro out
      have no := List.all_eq_true.mp out j hj
      simp [hit] at no
    simp [failed]
  have sub : ps ++ ns ⊆ f.filter (fun r => !(outside js r)) := by
    intro r used
    rcases List.mem_append.mp used with left | right
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp left
      obtain ⟨source,pos⟩ := positive_input (valid.ready j hj)
      exact removed_row source hj (incident_exact.mpr ⟨true,pos⟩)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp right
      obtain ⟨source,neg⟩ := negative_input (valid.ready j hj)
      exact removed_row source hj (incident_exact.mpr ⟨false,neg⟩)
  have removed := both.length_le_of_subset sub
  simp only [ps,ns,List.length_append,List.length_map] at removed
  have split := List.length_eq_length_filter_add (l := f) (outside js)
  change ((f.filter (outside js)) ++ js.map emit).length + js.length ≤ f.length
  rw [List.length_append,List.length_map]
  omega

theorem reduce_length (f : CNF Nat) : (reduce f).length + (selected f).length ≤ f.length :=
  applyJobs_length (selected_valid f) (selected_nodup f)

end CanonicalResidual.OrientedLinkBatch
