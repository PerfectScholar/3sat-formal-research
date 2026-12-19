import ResidualAffineBoundarySyndromeGuardPathOneMiddleNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open BypassRegions (table reads reads_exact)
open Factors (Between)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK pinOK_exact)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Edge Graph)

set_option maxHeartbeats 910000
set_option maxRecDepth 4100

def required (o : Oracle) (r : Clause Nat) : Bool := pinOK (o,r.map Propagation.flip)

def available (o : Oracle) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => pinOK (o,[l])

def domains (o : Oracle) (f : CNF Nat) : CNF Nat :=
  ((f.filter (required o)).map (available o)).dedup

theorem domains_exact {base f : CNF Nat} (binary : ∀ r ∈ base, r.length ≤ 2)
    {a : Assignment} (model : base.eval a = true) :
    (domains (build base) f).eval a = true ↔ f.eval a = true := by
  let o := build base
  constructor
  · intro passes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    by_cases necessary : required o r = true
    · have selected : available o r ∈ domains o f :=
        List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,necessary⟩))
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp passes _ selected)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,on⟩
    · apply Bool.eq_true_of_not_eq_false
      intro fails
      have consistent : pinOK (o,r.map Propagation.flip) = true := by
        apply (pinOK_exact binary _).mpr
        refine ⟨a,model,?_⟩
        intro l hl
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
        rw [Propagation.flip_eval]
        have no : k.eval a = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          exact Bool.false_ne_true (fails.symm.trans ((Clause.eval_eq_true_iff ..).mpr
            ⟨k,hk,(Literal.eval_eq_true_iff a k).mp yes⟩))
        rw [no]
        rfl
      exact necessary consistent
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    change row ∈ ((f.filter (required o)).map (available o)).dedup at hr
    obtain ⟨r,requiredRow,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp all r (List.mem_filter.mp requiredRow).1)
    have usable : pinOK (o,[l]) = true :=
      (pinOK_exact binary _).mpr ⟨a,model,fun k hk =>
        (List.mem_singleton.mp hk).symm ▸ (Literal.eval_eq_true_iff a l).mpr on⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,usable⟩,on⟩

abbrev Slot := Clause Nat × Nat

def clashes (o : Oracle) (r s : Clause Nat) : Bool :=
  r.any fun l => s.any fun k => !(pinOK (o,[l,k]))

def links (o : Oracle) (first : Slot) (slots : List Slot) : Graph :=
  slots.flatMap fun z =>
    if clashes o first.1 z.1 then [(first.2,z.2),(z.2,first.2)] else []

def skeleton (o : Oracle) (slots : List Slot) : Graph :=
  slots.flatMap fun r => links o r slots

def bucket (reach : Oracle) (slots : List Slot) (i : Nat) : CNF Nat :=
  (slots.filter (fun p => reads reach i p.2)).map Prod.fst

def plan (o : Oracle) (f : CNF Nat) : List (CNF Nat) :=
  let slots := f.zipIdx
  let reach := table (skeleton o slots)
  (slots.map (fun p => bucket reach slots p.2)).dedup

private theorem links_symmetric {o : Oracle} {r : Slot} {slots : List Slot} {i j : Nat}
    (h : (i,j) ∈ links o r slots) : (j,i) ∈ links o r slots := by
  obtain ⟨s,hs,edge⟩ := List.mem_flatMap.mp h
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,?_⟩
  cases test : clashes o r.1 s.1
  · simp [test] at edge
  · simp only [test,ite_true,List.mem_cons,List.not_mem_nil,or_false] at edge ⊢
    rcases edge with edge | edge
    · exact Or.inr (congrArg Prod.swap edge)
    · exact Or.inl (congrArg Prod.swap edge)

theorem skeleton_symmetric {o : Oracle} {slots : List Slot} {i j : Nat}
    (h : (i,j) ∈ skeleton o slots) : (j,i) ∈ skeleton o slots := by
  obtain ⟨r,hr,edge⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨r,hr,links_symmetric edge⟩

theorem clash_edge {o : Oracle} {slots : List Slot} {r s : Slot}
    (hr : r ∈ slots) (hs : s ∈ slots) (bad : clashes o r.1 s.1 = true) :
    (r.2,s.2) ∈ skeleton o slots := by
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨s,hs,by simp [bad]⟩⟩

theorem opposite_path {o : Oracle} {slots : List Slot} {i j : Nat}
    (route : Between (skeleton o slots) i j) : Between (skeleton o slots) j i := by
  induction route with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (skeleton_symmetric edge)).trans ih

theorem same_bucket {o : Oracle} {slots : List Slot} {i j : Nat}
    (route : Between (skeleton o slots) i j) :
    bucket (table (skeleton o slots)) slots i = bucket (table (skeleton o slots)) slots j := by
  unfold bucket
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  rw [reads_exact,reads_exact]
  exact ⟨fun h => (opposite_path route).trans h,fun h => route.trans h⟩

theorem bucket_has_self {o : Oracle} {slots : List Slot} {p : Slot} (used : p ∈ slots) :
    p.1 ∈ bucket (table (skeleton o slots)) slots p.2 :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨used,(reads_exact ..).mpr .refl⟩)

theorem bucket_subset {o : Oracle} {f : CNF Nat} {g : CNF Nat} (hg : g ∈ plan o f) : g ⊆ f := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hg)
  intro r hr
  obtain ⟨q,seen,rfl⟩ := List.mem_map.mp hr
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp seen).1)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
