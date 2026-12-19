import ResidualProbeSharedSeedPairDoubleCoverSearchRelaxation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Leaves.Closure.Joint

abbrev SearchQuery := Tie.FixedPoint.Query
abbrev SearchChildren := Option SearchQuery × Option SearchQuery
abbrev SearchStep := Option Bool × SearchChildren

def after (q : SearchQuery) : SearchQuery := ((close q.1).1,q.2-(close q.1).2)

def verdict (b : Bool) : SearchStep := (some b,(none,none))

def closedStep (q : SearchQuery) : SearchStep :=
  (prepareEnlarged q).elim (verdict (decide ((vertices q.1).length ≤ q.2))) (fun p => (none,p))

def advance (q : SearchQuery) : SearchStep :=
  if (close q.1).2 ≤ q.2 then closedStep (after q) else verdict false

def stepAccepts (o : SearchStep) : Prop :=
  match o.1 with
  | some b => b = true
  | none => (∃ r, o.2.1 = some r ∧ Tie.FixedPoint.within r) ∨
      (∃ r, o.2.2 = some r ∧ Tie.FixedPoint.within r)

private theorem margin_two_fixed {g : Edges} (two : SurplusAtLeast g 2) : Tie.pick g = none := by
  apply (checked_one_iff_fixed g).mp
  apply (margin_check_exact g 1).mpr
  intro i h live iIn hIn apart links
  have bound := two live iIn hIn apart links
  omega

private theorem planned_branch_margin {g : Edges} {p : RegionPlan} (shape : Region g p.2 p.1)
    (two : SurplusAtLeast g 2) : 2 ≤ p.1 := by
  have nonempty : p.2.2.1.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr shape.anchor⟩
  have bound := two nonempty
    (fun _ h => List.mem_toFinset.mpr (shape.sideLive (List.mem_toFinset.mp h)))
    (fun _ h => List.mem_toFinset.mpr (shape.headLive (List.mem_toFinset.mp h))) shape.apart
    (fun e he => ⟨fun h => List.mem_toFinset.mpr ((shape.links e he).1 (List.mem_toFinset.mp h)),
      fun h => List.mem_toFinset.mpr ((shape.links e he).2 (List.mem_toFinset.mp h))⟩)
  rw [List.toFinset_card_of_nodup shape.sideUnique,List.toFinset_card_of_nodup shape.headUnique,shape.headLength] at bound
  omega

theorem closed_step_exact (q : SearchQuery) (two : SurplusAtLeast q.1 2) :
    Tie.FixedPoint.within q ↔ stepAccepts (closedStep q) := by
  cases selected : prepareEnlarged q with
  | some p =>
    simpa only [closedStep,selected,Option.elim_some,stepAccepts] using prepared_enlarged_exact selected
  | none =>
    have fixed := margin_two_fixed two
    have initial : plan q.1 = none := by
      cases h : plan q.1 with
      | none => rfl
      | some p =>
        obtain ⟨r,result,_,_,_,_,_,_⟩ := enlarged_plan_correct h
        simp [prepareEnlarged,result] at selected
    have required (v : Nat) (live : v ∈ vertices q.1) : (v,v) ∈ q.1 := by
      by_contra missing
      have chosen := plan_exists fixed live missing
      simp [initial] at chosen
    change Tie.FixedPoint.within (q.1,q.2) ↔ _
    rw [loop_only_exact required]
    simp [closedStep,selected,stepAccepts,verdict]

theorem advance_exact (q : SearchQuery) : Tie.FixedPoint.within q ↔ stepAccepts (advance q) := by
  by_cases paid : (close q.1).2 ≤ q.2
  · rw [advance,ite_eq_left paid,close_budget_exact q,and_iff_right paid]
    exact closed_step_exact (after q) (close_margin_two q.1)
  · rw [advance,ite_eq_right paid,close_budget_exact q]
    simp [paid,stepAccepts,verdict]

theorem close_scope (g : Edges) : (close g).1.length ≤ g.length ∧ vertices (close g).1 ⊆ vertices g := by
  obtain ⟨rows,labels,_⟩ := Neighborhood.iteration_bound reduce_valid ((g,0),false) ((vertices g).length+1)
  exact ⟨rows,labels⟩

structure ChildBound (q child : SearchQuery) (loss : Nat) : Prop where
  slackLoss : slack child+loss ≤ slack q
  edgeCount : child.1.length ≤ q.1.length
  names : vertices child.1 ⊆ vertices q.1
  budget : child.2 ≤ q.2

private theorem closed_child_bounds {q : SearchQuery} {p : SearchChildren} (two : SurplusAtLeast q.1 2)
    (prepared : prepareEnlarged q = some p) :
    (∀ child, p.1 = some child → ChildBound q child 1) ∧
      (∀ child, p.2 = some child → ChildBound q child 2) := by
  obtain ⟨r,selected,rfl⟩ := Option.map_eq_some_iff.mp prepared
  obtain ⟨shape,margin,_,_⟩ := enlarged_plan_spec selected
  have fixed := margin_two_fixed two
  have dTwo := planned_branch_margin shape two
  have positive : 1 ≤ r.2.2.1.length := List.length_pos_iff.mpr (fun h => by
    have leaf := shape.anchor
    simp [h] at leaf)
  constructor
  · intro child selected
    obtain ⟨rfl,paid,viable⟩ := surviving_data selected
    have progress := viable_side_decrease fixed shape margin paid viable
    have steps : 1 ≤ min r.2.2.1.length r.1 := le_min positive (by omega)
    exact ⟨(Nat.add_le_add_left steps _).trans progress,List.length_filter_le _ _,
      fun _ h => (drop_vertex_names h).1,Nat.sub_le ..⟩
  · intro child selected
    obtain ⟨rfl,paid,viable⟩ := surviving_data selected
    have progress := viable_head_exact_decrease fixed shape margin paid viable
    exact ⟨(Nat.add_le_add_left dTwo _).trans_eq progress,List.length_filter_le _ _,
      fun _ h => (drop_vertex_names h).1,Nat.sub_le ..⟩

theorem advance_child_bounds (q : SearchQuery) :
    (∀ child, (advance q).2.1 = some child → ChildBound q child 1) ∧
      (∀ child, (advance q).2.2 = some child → ChildBound q child 2) := by
  by_cases paid : (close q.1).2 ≤ q.2
  · cases chosen : prepareEnlarged (after q) with
    | none => simp [advance,paid,closedStep,chosen,verdict]
    | some p =>
      have scopes := close_scope q.1
      have starts (child : SearchQuery) (loss : Nat) (h : ChildBound (after q) child loss) : ChildBound q child loss :=
        ⟨h.slackLoss.trans_eq (close_slack_exact paid),h.edgeCount.trans scopes.1,
          fun _ h' => scopes.2 (h.names h'),h.budget.trans (Nat.sub_le ..)⟩
      have bounds := closed_child_bounds (q := after q) (close_margin_two q.1) chosen
      have transfer : (∀ child, p.1 = some child → ChildBound q child 1) ∧
          (∀ child, p.2 = some child → ChildBound q child 2) :=
        ⟨fun child h => starts child 1 (bounds.1 child h),fun child h => starts child 2 (bounds.2 child h)⟩
      simpa only [advance,ite_eq_left paid,closedStep,chosen,Option.elim_some] using transfer
  · simp [advance,paid,verdict]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Es := encList (encPair N N)
private abbrev Q := encPair Es N
private abbrev P := encPair Es U
private abbrev O := encOption Q
private abbrev C := encPair O O
private abbrev S := encPair (encOption B) C

theorem closed_step_poly : ComputableInPolyTime closedStep Q S := by
  let size := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp (fst Es N)))
  let enough := binary_le' size (snd Es N)
  let finish := ((optionSome B).comp enough).prod (const (encOut := C) (none,none))
  have fork := (const (encOut := encOption B) none).prod (snd Q C)
  exact optionElimWithInput (body := fun (_ : SearchQuery) children => (none,children)) prepare_enlarged_poly finish fork

theorem advance_poly : ComputableInPolyTime advance Q S := by
  let q := fst Q P
  let packet := snd Q P
  let cost := unary_to_binary.comp packet.snd'
  let pay := binary_le' cost q.snd'
  let budget := binary_sub' q.snd' cost
  let next := closed_step_poly.comp (packet.fst'.prod budget)
  let choose := pay.ite next (const (verdict false))
  exact (choose.comp (id'.prod (close_poly.comp (fst Es N)))).of_enc_eq
    (fun q => by by_cases fits : (close q.1).2 ≤ q.2 <;> simp [advance,after,fits])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
