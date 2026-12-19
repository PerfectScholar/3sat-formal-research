import ResidualTernaryBoundaryLiftSupport
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleEvidenceContraction

/-! Restart all separator searches after a productive partial-evidence contraction. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleRepeat

open Cslib.Logic.PL
open PhaseJoin PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names mem_outside)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open TripleBatch (Group Ports Request erased)
open TripleLift (Prepared assembly chooseNames_data offPorts)

namespace Geometry
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel
  (candidates_mem)
end Geometry

set_option maxRecDepth 15000
set_option maxHeartbeats 550000

theorem erased_active {q : Request} {gs : List Group} (good : TripleBatch.Valid q gs)
    {v : Nat} (used : v ∈ erased gs) : v ∈ candidates q.1 := by
  obtain ⟨ns,member,hit⟩ := List.mem_flatten.mp used
  obtain ⟨g,inList,rfl⟩ := List.mem_map.mp member
  have active := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp (good g inList).1) hit)
  exact (List.mem_filter.mp active.2).1

theorem ports_active {s : State} {p : Ports}
    (used : p ∈ TripleBatch.Geometry.candidates (candidates s)) : AffineScopedShortening.labels p ⊆ candidates s := by
  obtain ⟨left,mid,right,_,_⟩ := Geometry.candidates_mem.mp used
  intro v hv
  simp only [AffineScopedShortening.labels,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact left
  · exact mid
  · exact right

theorem contraction_names {cap : Nat} {q : Request} {out : Prepared}
    (ports : AffineScopedShortening.labels q.2 ⊆ candidates q.1) (hit : TripleEvidence.prepare cap q = some out) :
    candidates (TripleBatch.replace q.1 (assembly out)) ⊆ candidates q.1 ∧
      (candidates (TripleBatch.replace q.1 (assembly out))).length < (candidates q.1).length := by
  let gs := TripleBatch.reports cap q
  have issued : TripleEvidence.assemble q.2 gs (TripleEvidence.live gs) = some out := hit
  obtain ⟨chosen,w,picked,summary⟩ := TripleEvidence.assemble_data issued
  obtain ⟨same,count,left,right,apart⟩ := chooseNames_data (List.nodup_dedup _) picked
  have v₁ : w.2.1 ∈ erased out.1 := List.mem_dedup.mp left
  have v₂ : w.2.2 ∈ erased out.1 := List.mem_dedup.mp right
  have valid : TripleBatch.Valid q out.1 := by
    rw [chosen]
    exact fun g used => TripleBatch.reports_valid cap q g ((TripleEvidence.selected_sublist gs).subset used)
  let source := TernaryMixedRelation.Lift.names w
  have summaryScope : (∀ e ∈ out.2.2.1,∀ v ∈ e.vars,v ∈ source) ∧
      (∀ r ∈ out.2.2.2,∀ l ∈ r,l.1 ∈ source) := by
    rw [summary]
    exact TernaryMixedRelation.Lift.compile_support w (TripleEvidence.live gs)
  have sourceScope : source ⊆ candidates q.1 := by
    intro v used
    change v ∈ AffineScopedShortening.labels w.1 ++ [w.2.1,w.2.2] at used
    rcases List.mem_append.mp used with port | aux
    · exact ports (same ▸ port)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at aux
      rcases aux with rfl | rfl
      · exact erased_active valid v₁
      · exact erased_active valid v₂
  let after := TripleBatch.replace q.1 (assembly out)
  have where_ {v : Nat} (used : v ∈ candidates after) :
      v ∈ source ∨ v ∈ candidates q.1 ∧ v ∉ erased out.1 := by
    rcases Saturation.mem_names.mp used with ⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩
    · simp only [after,TripleBatch.replace,assembly] at hr
      rcases List.mem_append.mp hr with fresh | remains
      · exact .inl (summaryScope.2 r fresh _ hb)
      · obtain ⟨row,untouched⟩ := mem_outside.mp remains
        exact .inr ⟨Saturation.mem_names.mpr (.inl ⟨r,row,b,hb⟩),untouched (v,b) hb⟩
    · simp only [after,TripleBatch.replace,assembly] at he
      rcases List.mem_append.mp he with remains | fresh
      · obtain ⟨row,untouched⟩ := List.mem_filter.mp remains
        have outName : v ∉ erased out.1 := by
          intro inside
          have found : e.vars.any (erased out.1).contains = true :=
            List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inside⟩
          change (!(e.vars.any (erased out.1).contains)) = true at untouched
          rw [found] at untouched
          contradiction
        exact .inr ⟨Saturation.mem_names.mpr (.inr ⟨e,row,hv⟩),outName⟩
      · exact .inl (summaryScope.1 e fresh v hv)
  have subset : candidates after ⊆ candidates q.1 := by
    intro v hv
    rcases where_ hv with made | kept
    · exact sourceScope made
    · exact kept.1
  have chosenDrop : ∃ v ∈ (erased out.1).dedup,v ∉ [w.2.1,w.2.2] := by
    by_contra h
    push Not at h
    have impossible := (List.nodup_dedup (erased out.1)).length_le_of_subset h
    simp only [List.length_cons,List.length_nil] at impossible
    omega
  obtain ⟨v,inside,offAux⟩ := chosenDrop
  have gone := List.mem_dedup.mp inside
  have absent : v ∉ candidates after := by
    intro used
    rcases where_ used with made | kept
    · change v ∈ AffineScopedShortening.labels w.1 ++ [w.2.1,w.2.2] at made
      rcases List.mem_append.mp made with port | aux
      · exact offPorts valid gone (same ▸ port)
      · exact offAux aux
    · exact kept.2 gone
  have unique : (v :: candidates after).Nodup :=
    List.nodup_cons.mpr ⟨absent,CNF.nodup_distinctVars _⟩
  refine ⟨subset,?_⟩
  have fits : v :: candidates after ⊆ candidates q.1 := by
    intro i mem
    rcases List.mem_cons.mp mem with rfl | used
    · exact erased_active valid gone
    · exact subset used
  exact unique.length_le_of_subset fits

def around (cap : Nat) (q : Request) : Option State :=
  (TripleEvidence.prepare cap q).map fun out => TripleBatch.replace q.1 (assembly out)

def pick (cap : Nat) (s : State) : Option State :=
  (TripleBatch.Geometry.candidates (candidates s)).findSome? fun p => around cap (s,p)

structure Progress (s t : State) : Prop where
  names : candidates t ⊆ candidates s
  fewer : (candidates t).length < (candidates s).length
  sat : Satisfiable t ↔ Satisfiable s
  width : Small s.2 → Small t.2

theorem pick_progress {cap : Nat} {s t : State} (hit : pick cap s = some t) : Progress s t := by
  obtain ⟨p,seen,how⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨out,atCut,rfl⟩ := Option.map_eq_some_iff.mp how
  have ⟨mono,strict⟩ := contraction_names (q := (s,p)) (ports_active seen) atCut
  have issued : TripleEvidence.assemble p (TripleBatch.reports cap (s,p))
      (TripleEvidence.live (TripleBatch.reports cap (s,p))) = some out := atCut
  have exact' := TripleEvidence.replace_sat (TripleBatch.reports_valid cap (s,p)) issued
  refine ⟨mono,strict,exact',?_⟩
  intro width r hr
  rcases List.mem_append.mp hr with added | left
  · exact (TripleEvidence.assemble_budget issued).2.2 r added
  · exact width r (mem_outside.mp left).1

def next (cap : Nat) (start cur : State) : Option State :=
  (JointSaturation.next cap start cur).orElse (fun _ => pick cap cur)

theorem next_progress {cap : Nat} {start cur t : State} (hit : next cap start cur = some t) :
    Progress cur t := by
  cases how : JointSaturation.next cap start cur with
  | none => exact pick_progress (by simpa [next,how] using hit)
  | some u =>
    have same : u = t := by simpa [next,how] using hit
    subst t
    have r := JointSaturation.next_reduction how
    refine ⟨r.subset,r.smaller,⟨?_,?_⟩,r.narrow⟩
    · rintro ⟨a,holds⟩
      obtain ⟨b,model,_⟩ := (r.exactModel a).mp holds
      exact ⟨b,model⟩
    · rintro ⟨a,holds⟩
      exact ⟨a,(r.exactModel a).mpr ⟨a,holds,fun _ _ => rfl⟩⟩

def step (cap : Nat) (start cur : State) : State := (next cap start cur).getD cur

def tick (cap : Nat) (start : State) (status : Saturation.Snapshot) : Saturation.Snapshot :=
  if status.1 then status else
    (next cap start status.2).elim (true,status.2) (fun t => (false,t))

def run (cap : Nat) (s : State) : State :=
  ((candidates s).foldl (fun status _ => tick cap s status) (false,s)).2

private theorem tick_flag {cap : Nat} {start : State} (status : Saturation.Snapshot)
    (valid : status.1 = true → next cap start status.2 = none) :
    (tick cap start status).1 = true → next cap start (tick cap start status).2 = none := by
  rcases status with ⟨done,cur⟩
  cases done
  · cases h : next cap start cur <;> simp [tick,h]
  · simpa [tick] using valid

private theorem tick_step {cap : Nat} {start : State} (status : Saturation.Snapshot)
    (valid : status.1 = true → next cap start status.2 = none) :
    (tick cap start status).2 = step cap start status.2 := by
  rcases status with ⟨done,cur⟩
  cases done
  · cases h : next cap start cur <;> simp [tick,step,h]
  · have h := valid rfl
    simp [tick,step,h]

private theorem fold_iter {cap : Nat} {start : State} (xs : Names) (s : Saturation.Snapshot)
    (valid : s.1 = true → next cap start s.2 = none) :
    (xs.foldl (fun status _ => tick cap start status) s).2 =
      (step cap start)^[xs.length] s.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    rw [List.foldl_cons,List.length_cons,Function.iterate_succ_apply,ih _ (tick_flag s valid),tick_step s valid]

theorem run_iter (cap : Nat) (s : State) :
    run cap s = (step cap s)^[(candidates s).length] s :=
  fold_iter (candidates s) (false,s) (by simp)

theorem run_fixed (cap : Nat) (s : State) : next cap s (run cap s) = none := by
  have bounded (fuel : Nat) (cur : State) (enough : (candidates cur).length ≤ fuel) :
      next cap s ((step cap s)^[fuel] cur) = none := by
    induction fuel generalizing cur with
    | zero =>
      cases hit : next cap s cur with
      | none => exact hit
      | some t => have strict := (next_progress hit).fewer; omega
    | succ n ih =>
      cases hit : next cap s cur with
      | none =>
        have fixed : step cap s cur = cur := by simp [step,hit]
        simpa only [Function.iterate_fixed fixed] using hit
      | some t =>
        have strict := (next_progress hit).fewer
        rw [Function.iterate_succ_apply]
        exact ih _ (by simpa [step,hit] using (show (candidates t).length ≤ n by omega))
  rw [run_iter]
  exact bounded _ _ le_rfl

theorem run_common_fixed (cap : Nat) (s : State) :
    JointSaturation.next cap s (run cap s) = none ∧ pick cap (run cap s) = none := by
  have fixed := run_fixed cap s
  cases h : JointSaturation.next cap s (run cap s) with
  | none => exact ⟨rfl,by simpa only [next,h,Option.orElse_none] using fixed⟩
  | some v =>
    simp only [next,h,Option.orElse_some] at fixed
    contradiction

theorem run_sat_width (cap : Nat) (s : State) :
    (Satisfiable (run cap s) ↔ Satisfiable s) ∧ (Small s.2 → Small (run cap s).2) := by
  have each (n : Nat) (t : State) :
      (Satisfiable ((step cap s)^[n] t) ↔ Satisfiable t) ∧
      (Small t.2 → Small ((step cap s)^[n] t).2) := by
    induction n generalizing t with
    | zero => exact ⟨Iff.rfl,id⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨correct,thin⟩ := ih (step cap s t)
      cases h : next cap s t with
      | none => simpa [step,h] using And.intro correct thin
      | some u =>
        have progress := next_progress h
        have changed : step cap s t = u := by simp [step,h]
        rw [changed] at correct thin
        rw [changed]
        exact ⟨correct.trans progress.sat,fun width => thin (progress.width width)⟩
  rw [run_iter]
  exact each _ s

#print axioms contraction_names
#print axioms run_common_fixed
#print axioms run_sat_width

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleRepeat
