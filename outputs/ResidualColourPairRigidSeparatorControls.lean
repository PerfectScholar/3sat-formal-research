import ResidualColourPairRigidSeparatorDecision
import ResidualColourPairForcedComponentsControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Controls

open Cslib.Logic.PL
open Erase (erase)
open Realize (node)
open TwoPortProjection.Discovery (mem_component)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open Forced.Controls (keys sample sample_on_side report_undecided)

set_option maxHeartbeats 550000
set_option maxRecDepth 10000

private def odd : List Edge := [(0,1),(0,2),(1,2),(3,4),(5,6)]
private def core : Graph := (List.range 7,odd)

private def wires (broken : Bool) : List Edge :=
  [(0,1),(0,2),(3,4),(5,6),(1,3),(2,5)] ++
    (if broken then [(2,3),(1,4),(2,4)] else [])

def graph (broken : Bool) : Graph := Realize.make core (wires broken)
def view (broken : Bool) : Erase.Pattern := Realize.view core (wires broken)

private theorem scoped_core : PairQuotient.ScopedEdges core := by
  have all : odd.all (fun e => decide (e.1 ∈ core.1 ∧ e.2 ∈ core.1)) = true := by decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

private theorem ordered (broken : Bool) : Realize.OrderedSupport core (wires broken) := by
  have all : (wires broken).all (fun e => decide (e.1 ∈ core.1 ∧ e.2 ∈ core.1 ∧ e.1 < e.2)) = true := by
    cases broken <;> decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

private theorem odd_mem (broken : Bool) (e : Edge) :
    e ∈ (erase (view broken)).2 ↔ e ∈ odd.map Realize.wire := Realize.view_edges scoped_core

private theorem even_mem (broken : Bool) (e : Edge) :
    e ∈ table (view broken) ↔ e ∈ (wires broken).map Realize.wire := Realize.view_table (ordered broken)

private theorem exterior (broken : Bool) {v : Nat} : v ∈ (erase (view broken)).1 ↔ v ∈ keys := Realize.view_exterior

private def shown (broken : Bool) : CNF Nat :=
  let es := odd.map Realize.wire
  let ps := ((wires broken).map Realize.wire).filter (fun e => es.contains e || es.contains (e.2,e.1))
  es.map (row false) ++ ps.map (row true)

private theorem same_binary (broken : Bool) (z : Nat → Bool) :
    (frame (view broken)).eval z = true ↔ (frame (Forced.Controls.view false)).eval z = true := by
  have mem (c : Clause Nat) : c ∈ frame (view broken) ↔ c ∈ shown broken := by
    simp only [frame,active,shown,List.mem_append,List.mem_map,List.mem_filter,odd_mem,even_mem,
      adjacent_iff,Bool.or_eq_true,List.contains_iff_mem]
  have same : shown broken = Forced.Controls.shownFrame false := by cases broken <;> decide +kernel
  simp only [CNF.eval_eq_true_iff,mem,same,Forced.Controls.shown_mem]

private theorem fits (broken a b : Bool) : (frame (view broken)).eval (sample a b) = true :=
  (same_binary broken _).mpr (Forced.Controls.sample_fits false a b)

private theorem retained (broken : Bool) {v : Nat} :
    v ∈ remaining (prepare (view broken)) ↔ v ∈ [node 1,node 2,node 3,node 4,node 5,node 6] := by
  have marked : forced (build (frame (view broken))) (node 0) true = true :=
    forced_exact.mpr fun z h => (Forced.Controls.mesh ((same_binary broken z).mp h)).1
  have noHub : node 0 ∉ remaining (prepare (view broken)) := by
    intro h
    have flag := (List.mem_filter.mp h).2
    change (!forced (build (frame (view broken))) (node 0) true) = true at flag
    simp only [marked,Bool.not_true,Bool.false_eq_true] at flag
  constructor
  · intro h
    have source := (exterior broken).mp (List.mem_filter.mp h).1
    exact (List.mem_cons.mp source).resolve_left (fun eq => noHub (eq ▸ h))
  · intro h
    have existsOff : sample false false v = false ∨ sample true true v = false := by
      have all : [node 1,node 2,node 3,node 4,node 5,node 6].all
          (fun v => sample false false v == false || sample true true v == false) = true := by decide +kernel
      simpa only [Bool.or_eq_true,beq_iff_eq] using List.all_eq_true.mp all v h
    have source := (exterior broken).mpr (List.mem_cons_of_mem _ h)
    by_contra missing
    rcases existsOff with off | off
    · exact Bool.false_ne_true (off.symm.trans (removed_is_selected source missing (fits broken false false)))
    · exact Bool.false_ne_true (off.symm.trans (removed_is_selected source missing (fits broken true true)))

private theorem rigid_members (broken : Bool) {v : Nat} :
    v ∈ rigid (prepare (view broken)) ↔ v = node 1 ∨ v = node 2 := by
  constructor
  · intro h
    obtain ⟨live,h⟩ := List.mem_filter.mp h
    by_contra absent
    have witness : sample false false v = true ∨ sample true true v = true := by
      have all : [node 3,node 4,node 5,node 6].all
          (fun v => sample false false v || sample true true v) = true := by decide +kernel
      have here : v ∈ [node 3,node 4,node 5,node 6] := by
        have inList := (retained broken).mp live
        simp only [List.mem_cons] at inList ⊢
        exact (inList.resolve_left (fun e => absent (.inl e))).resolve_left (fun e => absent (.inr e))
      simpa only [Bool.or_eq_true] using List.all_eq_true.mp all v here
    rcases witness with on | on
    · exact Bool.false_ne_true ((forced_exact.mp h _ (fits broken false false)).symm.trans on)
    · exact Bool.false_ne_true ((forced_exact.mp h _ (fits broken true true)).symm.trans on)
  · intro h
    have pin (z : Nat → Bool) (fit : (frame (view broken)).eval z = true) : z v = false := by
      have m := Forced.Controls.mesh ((same_binary broken z).mp fit)
      rcases h with rfl | rfl
      · exact m.2.1
      · exact m.2.2.1
    have live : v ∈ remaining (prepare (view broken)) := by
      apply (retained broken).mpr
      rcases h with rfl | rfl <;> decide
    exact List.mem_filter.mpr ⟨live,forced_exact.mpr pin⟩

private def separator (broken : Bool) : List Nat := rigidPart (prepare (view broken)) (node 1)

theorem detected (broken : Bool) : separator broken ∈ cuts (prepare (view broken)) :=
  List.mem_dedup.mpr (List.mem_map_of_mem ((rigid_members broken).mpr (.inl rfl)))

theorem separator_members (broken : Bool) {v : Nat} :
    v ∈ separator broken ↔ v = node 1 ∨ v = node 2 := by
  constructor
  · exact fun h => (rigid_members broken).mp (mem_component.mp h).1
  · intro h
    have a := (rigid_members broken).mpr (.inl rfl)
    have b := (rigid_members broken).mpr (.inr rfl)
    rcases h with rfl | rfl
    · exact mem_component.mpr ⟨a,.refl⟩
    · have seen : (node 1,node 2) ∈ (joint (view broken)).2 :=
        List.mem_append_left _ ((odd_mem broken _).mpr (by decide))
      have internal : (node 1,node 2) ∈ (rigidGraph (prepare (view broken))).2 := by
        change (node 1,node 2) ∈ (induce (joint (view broken)) (rigid (prepare (view broken)))).2
        simp [induce,seen,a,b]
      exact mem_component.mpr ⟨b,.single (.inl internal)⟩

private theorem avoids {broken : Bool} {v : Nat} (used : v ∈ outside (prepare (view broken),separator broken)) :
    v ≠ node 0 ∧ v ≠ node 1 ∧ v ≠ node 2 := by
  obtain ⟨live,cut⟩ := outside_iff.mp used
  exact ⟨fun e => (by decide : node 0 ∉ [node 1,node 2,node 3,node 4,node 5,node 6]) (e ▸ (retained broken).mp live),
    fun e => cut ((separator_members broken).mpr (.inl e)),
    fun e => cut ((separator_members broken).mpr (.inr e))⟩

private def blocked (v : Nat) : Bool := v == node 0 || v == node 1 || v == node 2

private theorem no_cross {broken : Bool} {u v : Nat}
    (arc : Merge.Arc (outsideGraph (prepare (view broken),separator broken)).2 u v) : Forced.Controls.side u = Forced.Controls.side v := by
  have cover (e : Edge) (h : e ∈ (outsideGraph (prepare (view broken),separator broken)).2) :
      Forced.Controls.side e.1 = Forced.Controls.side e.2 := by
    change e ∈ (induce (joint (view broken)) (outside (prepare (view broken),separator broken))).2 at h
    obtain ⟨store,a,b⟩ : e ∈ (joint (view broken)).2 ∧
        e.1 ∈ outside (prepare (view broken),separator broken) ∧
        e.2 ∈ outside (prepare (view broken),separator broken) := by simpa only [induce,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem] using h
    have listed : e ∈ odd.map Realize.wire ++ (wires broken).map Realize.wire :=
      List.mem_append.mpr ((List.mem_append.mp store).imp ((odd_mem broken e).mp) ((even_mem broken e).mp))
    have clear {v : Nat} (h : v ∈ outside (prepare (view broken),separator broken)) : blocked v = false := by
      obtain ⟨x,y,z⟩ := avoids h
      simp only [blocked,beq_eq_false_iff_ne.mpr x,beq_eq_false_iff_ne.mpr y,beq_eq_false_iff_ne.mpr z,Bool.or_self]
    have all : (odd.map Realize.wire ++ (wires broken).map Realize.wire).all
        (fun e => blocked e.1 || blocked e.2 || (Forced.Controls.side e.1 == Forced.Controls.side e.2)) = true := by
      cases broken <;> decide +kernel
    simpa only [clear a,clear b,Bool.false_or,beq_iff_eq] using List.all_eq_true.mp all e listed
  exact arc.elim (cover (u,v)) (fun h => (cover (v,u) h).symm)

theorem scope_bound (broken : Bool) : ∀ ns ∈ scopes (prepare (view broken),separator broken),
    AtMostTwoProjections (frame (view broken)) ns := by
  let q : Cut := (prepare (view broken),separator broken)
  have fixed := cut_fixed (detected broken)
  intro ns listed
  rcases List.mem_cons.mp listed with rfl | tails
  · have zero : AtMostTwoProjections (frame (view broken)) [] := ⟨sample false false,sample false false,by simp⟩
    simpa only [List.append_nil] using fixed_adds_no_choices fixed zero
  · obtain ⟨root,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp tails)
    apply fixed_adds_no_choices fixed
    let choice (b : Bool) := if Forced.Controls.side root then sample b false else sample false b
    refine ⟨choice false,choice true,fun z fit => ?_⟩
    let b := if Forced.Controls.side root then z (node 3) else z (node 5)
    have agree (v : Nat) (used : v ∈ TwoPortProjection.Discovery.component (outsideGraph q,root)) : z v = choice b v := by
      have path := mem_component.mp used
      have live := (outside_iff.mp path.1).1
      have key : v ∈ keys := (exterior broken).mp (List.mem_filter.mp live).1
      have mode : Forced.Controls.side root = Forced.Controls.side v := Merge.walk_eq Forced.Controls.side (fun _ _ e => no_cross e) path.2
      rw [Forced.Controls.sampled ((same_binary broken z).mp fit) key,sample_on_side key,← mode]
      cases tag : Forced.Controls.side root <;> simp [choice,b,tag]
    cases value : b
    · exact .inl (by simpa only [value] using agree)
    · exact .inr (by simpa only [value] using agree)

private theorem old_walk {v : Nat} (live : v ∈ remaining (prepare (view false))) :
    Merge.Walk (reduced (prepare (view false))).2 (node 1) v := by
  have kept {n : Nat} (valid : n ∈ [node 1,node 2,node 3,node 4,node 5,node 6]) :
      n ∈ remaining (prepare (view false)) := (retained false).mpr valid
  have step (a b : Nat) (source : (a,b) ∈ (joint (view false)).2)
      (left : a ∈ [node 1,node 2,node 3,node 4,node 5,node 6])
      (right : b ∈ [node 1,node 2,node 3,node 4,node 5,node 6]) :
      Merge.Arc (reduced (prepare (view false))).2 a b := by
    have ra := kept left
    have rb := kept right
    apply Or.inl
    change (a,b) ∈ (induce (joint (view false)) (remaining (prepare (view false)))).2
    simp [induce,source,ra,rb]
  have a : Merge.Walk (reduced (prepare (view false))).2 (node 1) (node 2) :=
    .single (step _ _ (List.mem_append_left _ ((odd_mem false _).mpr (by decide))) (by decide) (by decide))
  have b : Merge.Walk (reduced (prepare (view false))).2 (node 1) (node 3) :=
    .single (step _ _ (List.mem_append_right _ ((even_mem false _).mpr (by decide))) (by decide) (by decide))
  have c : Merge.Walk (reduced (prepare (view false))).2 (node 1) (node 4) :=
    b.tail (step _ _ (List.mem_append_left _ ((odd_mem false _).mpr (by decide))) (by decide) (by decide))
  have e : Merge.Walk (reduced (prepare (view false))).2 (node 1) (node 5) :=
    a.tail (step _ _ (List.mem_append_right _ ((even_mem false _).mpr (by decide))) (by decide) (by decide))
  have f : Merge.Walk (reduced (prepare (view false))).2 (node 1) (node 6) :=
    e.tail (step _ _ (List.mem_append_left _ ((odd_mem false _).mpr (by decide))) (by decide) (by decide))
  have list := (retained false).mp live
  simp only [List.mem_cons,List.not_mem_nil,or_false] at list
  rcases list with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact a
  · exact b
  · exact c
  · exact e
  · exact f

private theorem old_piece_whole {ns : List Nat} (used : ns ∈ pieces (prepare (view false))) :
    ns = remaining (prepare (view false)) := by
  obtain ⟨root,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  change ((remaining (prepare (view false))).filter (Merge.connected (reduced (prepare (view false))).2 root)) = _
  have all (v : Nat) (h : v ∈ remaining (prepare (view false))) :
      Merge.connected (reduced (prepare (view false))).2 root v = true :=
    (Merge.connected_exact ..).mpr ((TerminalCut.walk_reverse (old_walk live)).trans (old_walk h))
  simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) all

private theorem pick_none {q : Region} {f : CNF Nat} (width : ∀ row ∈ f,row.length ≤ 2)
    {z : Nat → Bool} (fit : f.eval z = true)
    (vary : ∀ x, ∃ a : Nat → Bool,f.eval a = true ∧ z x = a x ∧ ∃ v ∈ q.2,z v ≠ a v) :
    pick q (build f) = none := by
  apply List.find?_eq_none.mpr
  intro root _ split
  obtain ⟨a,model,pin,v,live,apart⟩ := vary root
  have eq := congrArg (fun b => candidate (build f) root b v) pin
  exact apart ((projected_candidate_agrees width split fit live).symm.trans
    (eq.trans (projected_candidate_agrees width split model live)))

private theorem old_piece_none {ns : List Nat} (listed : ns ∈ pieces (prepare (view false))) :
    solvePart (prepare (view false),ns) = none := by
  have live {v : Nat} (h : v ∈ [node 1,node 2,node 3,node 4,node 5,node 6]) : v ∈ ns :=
    (old_piece_whole listed).symm ▸ (retained false).mpr h
  have found : pick (view false,ns) (build (frame (view false))) = none := by
    apply pick_none (frame_width (view false)) (fits false false false)
    intro x
    by_cases left : x = node 3 ∨ x = node 4
    · refine ⟨sample false true,fits false false true,?_,node 5,live (by decide),by decide +kernel⟩
      rcases left with rfl | rfl <;> decide
    · have n3 : (x == node 3) = false := beq_eq_false_iff_ne.mpr (fun h => left (.inl h))
      have n4 : (x == node 4) = false := beq_eq_false_iff_ne.mpr (fun h => left (.inr h))
      exact ⟨sample true false,fits false true false,by simp [sample,n3,n4],node 3,live (by decide),by decide +kernel⟩
  change (pick (view false,ns) (build (frame (view false)))).map (testBoth (prepare (view false),ns)) = _
  rw [found,Option.map_none]

private theorem prepared_undecided {p : Erase.Pattern} (sat : (frame p).Satisfiable)
    (nonempty : ∃ ns, ns ∈ pieces (prepare p))
    (unresolved : ∀ ns ∈ pieces (prepare p), solvePart (prepare p,ns) = none) :
    solvePrepared (prepare p) = none := by
  let s := prepare p
  let answers := (pieces s).map (fun ns => solvePart (s,ns))
  have noClash : (build (frame p)).1 ≠ true := fun h => (conflict_exact (frame_width p)).mp h sat
  obtain ⟨ns,used⟩ := nonempty
  have ack : solvePart (s,ns) ∈ answers := List.mem_map_of_mem used
  have undef : none ∈ answers := unresolved ns used ▸ ack
  have all (b : Option Bool) (h : b ∈ answers) : b = none := by
    obtain ⟨ns,listed,rfl⟩ := List.mem_map.mp h
    exact unresolved ns listed
  change (if (build (frame p)).1 then some false else CutFactor.report answers) = _
  exact (ite_eq_right noClash).trans (report_undecided undef all)

theorem old_refuses_positive : Forced.attempt (graph false,0) = none := by
  let p := view false
  let s := prepare p
  have good : shape p = true := Realize.view_shape (ordered false)
  have live : node 1 ∈ remaining s := (retained false).mpr (by decide)
  have used : piece s (node 1) ∈ pieces s := part_exists live
  have fail := prepared_undecided (p := p) ⟨_,fits false false false⟩ ⟨_,used⟩ (fun _ h => old_piece_none h)
  change (if shape p then solvePrepared s else none) = _
  exact (ite_eq_left good).trans fail

private def shades (v : Nat) : Bool := v == node 2 || v == node 5

private theorem positive_model :
    ∃ z d : Nat → Bool,(frame (view false)).eval z = true ∧ ResidualSigns (view false) z d := by
  let z := sample false false
  have oddOk : (odd.map Realize.wire).all
      (fun e => decide (z e.1 = false → z e.2 = false → shades e.1 ≠ shades e.2)) = true := by decide +kernel
  have evenOk : ((wires false).map Realize.wire).all
      (fun e => decide (z e.1 = false → z e.2 = false → shades e.1 = shades e.2)) = true := by decide +kernel
  exact ⟨z,shades,fits false false false,
    fun e h => of_decide_eq_true (List.all_eq_true.mp oddOk e ((odd_mem false e).mp h)),
    fun e h => of_decide_eq_true (List.all_eq_true.mp evenOk e ((even_mem false e).mp h))⟩

private theorem negative_model :
    ¬ ∃ z d : Nat → Bool,(frame (view true)).eval z = true ∧ ResidualSigns (view true) z d := by
  rintro ⟨z,d,fit,signs⟩
  obtain ⟨_,a,b,c,_⟩ := Forced.Controls.mesh ((same_binary true z).mp fit)
  have apart := signs.1 (node 1,node 2) ((odd_mem true _).mpr (by decide)) a b
  have linked {v : Nat} (off : z v = false) (left : (node 1,v) ∈ (wires true).map Realize.wire)
      (right : (node 2,v) ∈ (wires true).map Realize.wire) : False :=
    apart ((signs.2 (node 1,v) ((even_mem true _).mpr left) a off).trans
      (signs.2 (node 2,v) ((even_mem true _).mpr right) b off).symm)
  cases mode : z (node 3)
  · exact linked mode (by decide) (by decide)
  · exact linked (v := node 4) (by simpa only [mode,Bool.not_true] using c) (by decide) (by decide)

theorem verdicts : attempt (graph false,0) = some true ∧ attempt (graph true,0) = some false := by
  have go (broken : Bool) : attempt (graph broken,0) = search (prepare (view broken)) :=
    ite_eq_left (show shape (view broken) = true from Realize.view_shape (ordered broken))
  rw [go,go]
  constructor
  · obtain ⟨b,result⟩ := search_total (detected false) (scope_bound false)
    have yes := (search_exact result).mpr positive_model
    simpa only [yes] using result
  · obtain ⟨b,result⟩ := search_total (detected true) (scope_bound true)
    cases b
    · exact result
    · exact (negative_model ((search_exact result).mp rfl)).elim

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Controls
