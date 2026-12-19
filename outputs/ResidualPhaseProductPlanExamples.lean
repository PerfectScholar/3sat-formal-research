import ResidualPhaseProductPlanDecision

namespace CanonicalResidual.ProjectionWidth.ProductPlan

open Cslib.Logic.PL
open ProductZone (Entry Board chooseAnswer)

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

private def edge : Clause Nat := [(0,false),(1,true)]
private def ternary : Clause Nat := [(1,true),(2,true),(3,true)]
private def gate : Clause Nat := [(4,true),(5,true)]
private def first : Entry := ([0,1,2,3],([edge],[ternary]))
private def second : Entry := ([4,5],([gate],[]))
private def es : Board := [second,first]
private def weak : Clause Nat := [(0,true),(6,true),(7,true),(8,true)]
private def strong : Clause Nat := [(0,true),(1,true),(4,true),(5,true)]
private def kWeak : Key := (first,[(0,true)])
private def kStrong : Key := (first,[(0,true),(1,true)])
private def kGate : Key := (second,gate)

private def prepared : SharedProduct.Prepared := ([edge,gate],[ternary],[weak,strong])
private def pivotGroup (v : Nat) : Bool := decide (v < 4)

private theorem discovered : ProductZone.board prepared = es := by
  let f := SharedProduct.short prepared
  have names : f.distinctVars = [0,1,4,5,2,3] := by decide +kernel
  have valid : (Component.links f).eval pivotGroup = true := by decide +kernel
  have aligned (a : Nat → Bool) (ok : (Component.links f).eval a = true) :
      ∀ v ∈ f.distinctVars, a v = a (if pivotGroup v then 0 else 4) := by
    have neighbor {l m : Literal Nat} {r : Clause Nat} (row : r ∈ f) (hl : l ∈ r) (hm : m ∈ r) :
        a l.1 = a m.1 := by
      have hv : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,row,l.2,hl⟩)
      have together := Component.zone_holds_row row hl hm (Component.zone_seed hv)
      exact (Component.zone_mem.mp together).2 a ok
    have h01 : a 0 = a 1 := neighbor (l := (0,false)) (m := (1,true)) (r := edge)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h12 : a 1 = a 2 := neighbor (l := (1,true)) (m := (2,true)) (r := ternary)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h13 : a 1 = a 3 := neighbor (l := (1,true)) (m := (3,true)) (r := ternary)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h45 : a 4 = a 5 := neighbor (l := (4,true)) (m := (5,true)) (r := gate)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro v hv
    rw [names] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h01.symm
    · rfl
    · exact h45.symm
    · exact (h01.trans h12).symm
    · exact (h01.trans h13).symm
  have profiles :
      f.distinctVars.map (Component.zone f (Component.links f)) =
        f.distinctVars.map (fun u => f.distinctVars.filter (fun v => pivotGroup u == pivotGroup v)) := by
    apply List.map_congr_left
    intro u hu
    unfold Component.zone
    apply List.filter_congr
    intro v hv
    apply Bool.eq_iff_iff.mpr
    rw [Component.linked_spec (Component.links_binary f),beq_iff_eq]
    exact ⟨fun h => h pivotGroup valid,fun h a ok => by rw [aligned a ok u hu,aligned a ok v hv,h]⟩
  have parts : Component.zones f = [[4,5],[0,1,2,3]] := by
    rw [Component.zones,profiles,names]
    decide +kernel
  change (Component.zones f).map (ProductZone.slice prepared) = es
  rw [parts]
  decide +kernel

private theorem first_binary : ∀ r ∈ first.2.1, r.length ≤ 2 := by
  intro r h
  cases List.mem_singleton.mp h
  decide +kernel

private theorem second_binary : ∀ r ∈ second.2.1, r.length ≤ 2 := by
  intro r h
  cases List.mem_singleton.mp h
  decide +kernel

private theorem counter_implies_false {f g : CNF Nat} (shape : ∀ r ∈ f, r.length ≤ 2)
    (a : Nat → Bool) (ha : f.eval a = true) (bad : g.eval a = false) :
    JointPivot.implies (f,g) = false :=
  Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true
    (bad.symm.trans ((JointPivot.implies_spec f g shape).mp yes a ha)))

private theorem weak_unknown : trial kWeak = none := by
  let q : SharedProduct.Check := (first.2,kWeak.2)
  have shape := SharedProduct.pinned_binary (q := q) first_binary
  have easy : JointPivot.implies (first.2.1,[kWeak.2]) = false :=
    counter_implies_false first_binary (fun _ => false) (by decide +kernel) (by decide +kernel)
  have full : JointPivot.implies (SharedProduct.pinned q,[ternary]) = false :=
    counter_implies_false shape (fun _ => false) (by decide +kernel) (by decide +kernel)
  have noCut (l : Literal Nat) (hl : l ∈ ternary) :
      SharedProduct.cut (SharedProduct.pinned q) ternary l = false := by
    have binary : ∀ r ∈ SharedProduct.pinned q ++ [[l]], r.length ≤ 2 := by
      intro r hr
      rcases List.mem_append.mp hr with left | right
      · exact shape r left
      · cases List.mem_singleton.mp right
        exact (show (1 : Nat) ≤ 2 by decide)
    apply counter_implies_false binary (· == l.1)
    all_goals
      simp only [ternary,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide +kernel
  have noFind : ternary.find? (SharedProduct.cut (SharedProduct.pinned q) ternary) = none :=
    List.find?_eq_none.mpr (fun l hl => by simp [noCut l hl])
  have kept : SharedProduct.shorten (SharedProduct.pinned q) ternary = [ternary] := by
    rw [SharedProduct.shorten,ite_eq_right (by simp [full]),noFind]
    rfl
  have large : ¬ SharedProduct.binary (SharedProduct.query q) = true := by
    intro h
    have still : ternary ∈ SharedProduct.query q := by
      change ternary ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) [ternary]
      simp [SharedProduct.refineRows,kept]
    have large := (SharedProduct.binary_spec _).mp h ternary still
    exact (show ¬ ternary.length ≤ 2 by decide) large
  change (if JointPivot.implies (first.2.1,[kWeak.2]) then some true
    else SharedProduct.decideBinary (SharedProduct.query q)) = none
  rw [ite_eq_right (by simp [easy]),SharedProduct.decideBinary,ite_eq_right large]

private theorem strong_false : trial kStrong = some false := by
  let q : SharedProduct.Check := (first.2,kStrong.2)
  have shape := SharedProduct.pinned_binary (q := q) first_binary
  have full : JointPivot.implies (SharedProduct.pinned q,[ternary]) = false :=
    counter_implies_false shape (fun _ => false) (by decide +kernel) (by decide +kernel)
  have cut : SharedProduct.cut (SharedProduct.pinned q) ternary (1,true) = true := by
    have binary : ∀ r ∈ SharedProduct.pinned q ++ [[(1,true)]], r.length ≤ 2 := by
      intro r hr
      rcases List.mem_append.mp hr with left | right
      · exact shape r left
      · cases List.mem_singleton.mp right
        decide +kernel
    apply (JointPivot.implies_spec _ _ binary).mpr
    intro a ha
    have never : a 1 = false := by
      have row : [(1,false)] ∈ SharedProduct.pinned q ++ [[(1,true)]] := by decide +kernel
      have yes := (CNF.eval_eq_true_iff ..).mp ha _ row
      cases value : a 1 <;> simp_all [Clause.eval_cons,Literal.eval]
    have no := (CNF.eval_eq_true_iff ..).mp ha [(1,true)] (List.mem_append_right _ List.mem_cons_self)
    simp [Clause.eval_cons,Literal.eval,never] at no
  have hit : ternary.find? (SharedProduct.cut (SharedProduct.pinned q) ternary) = some (1,true) := by
    change ((1,true) :: [(2,true),(3,true)]).find? (SharedProduct.cut (SharedProduct.pinned q) ternary) = _
    rw [List.find?_cons,cut]
  have shrunk : SharedProduct.shorten (SharedProduct.pinned q) ternary = [[(2,true),(3,true)]] := by
    rw [SharedProduct.shorten,ite_eq_right (by simp [full]),hit]
    rfl
  have binary : SharedProduct.binary (SharedProduct.query q) = true := by
    apply (SharedProduct.binary_spec _).mpr
    intro r hr
    change r ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) [ternary] at hr
    rcases List.mem_append.mp hr with pinned | reduced
    · exact shape r pinned
    · simp only [SharedProduct.refineRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,shrunk] at reduced
      cases List.mem_singleton.mp reduced
      decide +kernel
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (SharedProduct.probe_total (q := q) (.inr binary))
  have no : b = false := Bool.eq_false_iff.mpr (fun yes =>
    Bool.false_ne_true (show kStrong.2.eval (· == 2) = true from
      ((SharedProduct.probe_exact first_binary hb).mp yes) _ (by decide +kernel)))
  exact no ▸ hb

private theorem gate_true : trial kGate = some true := by
  have yes : JointPivot.implies (second.2.1,[kGate.2]) = true :=
    (JointPivot.implies_spec _ _ second_binary).mpr (fun _ h => h)
  change (if JointPivot.implies (second.2.1,[kGate.2]) then some true
    else SharedProduct.decideBinary (SharedProduct.query (second.2,kGate.2))) = _
  rw [ite_eq_left yes]

theorem repeated_requests_are_checked_once :
    let rows : CNF Nat := [weak,[(10,true),(0,true),(11,true),(12,true)]]
    (rows.flatMap (requests es)).length = 2 ∧
      schedule es rows = [kWeak] ∧ (stage es rows).2.length = 1 := by
  decide +kernel

theorem subsumption_resolves_unknown :
    ProductZone.runBoard es [weak,strong] = none ∧
      trial kWeak = none ∧ classify (stage es [weak,strong]) [weak,strong] = some false := by
  have oldWeak : ProductZone.probeBoard es weak = none := by
    have hs : Unate.consistent weak = true := by decide +kernel
    have selected : ProductZone.affected es weak = [first] := by decide +kernel
    have trialEq : ProductZone.localProbe weak first = trial kWeak := rfl
    rw [ProductZone.probeBoard,ite_eq_left hs,ProductZone.localAnswers,selected,List.map_cons,
      List.map_nil,trialEq,weak_unknown]
    rfl
  have oldStrong : ProductZone.probeBoard es strong = some true := by
    have hs : Unate.consistent strong = true := by decide +kernel
    have selected : ProductZone.affected es strong = [first,second] := by decide +kernel
    have tf : ProductZone.localProbe strong first = trial kStrong := rfl
    have ts : ProductZone.localProbe strong second = trial kGate := rfl
    rw [ProductZone.probeBoard,ite_eq_left hs,ProductZone.localAnswers,selected,List.map_cons,
      List.map_cons,List.map_nil,tf,ts,strong_false,gate_true]
    rfl
  refine ⟨?_,weak_unknown,?_⟩
  · rw [ProductZone.runBoard,List.map_cons,List.map_cons,List.map_nil,oldWeak,oldStrong]
    rfl
  · let s := stage es [weak,strong]
    have plan_eq : schedule es [weak,strong] = [kWeak,kStrong,kGate] := by decide +kernel
    have valid : Certified s.2 := by
      change Certified (solveKeys (schedule es [weak,strong]))
      rw [plan_eq]
      apply solveKeys_correct
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact first_binary
      · exact first_binary
      · exact second_binary
    have cert : (kStrong,some false) ∈ s.2 := by
      apply mem_solveKeys _ strong_false
      rw [plan_eq]
      simp
    have transferred : reuse s.2 kWeak = some false := by
      apply reuse_no valid cert
      intro l hl
      cases List.mem_singleton.mp hl
      exact List.mem_cons_self
    have weakFalse : probe s weak = some false := by
      have hs : Unate.consistent weak = true := by decide +kernel
      have req : requests es weak = [kWeak] := by decide +kernel
      unfold probe answers
      rw [ite_eq_left hs]
      change chooseAnswer true ((requests es weak).map (reuse s.2)) = _
      rw [req,List.map_cons,List.map_nil,transferred]
      rfl
    change chooseAnswer false ([weak,strong].map (probe s)) = _
    have fails : ([weak,strong].map (probe s)).contains (some false) = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨weak,List.mem_cons_self,weakFalse⟩)
    rw [chooseAnswer,ite_eq_left fails]

theorem prepared_comparison : ProductZone.run prepared = none ∧ run prepared = some false := by
  unfold ProductZone.run run
  rw [discovered]
  exact ⟨subsumption_resolves_unknown.1,subsumption_resolves_unknown.2.2⟩

end CanonicalResidual.ProjectionWidth.ProductPlan

#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.repeated_requests_are_checked_once
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.subsumption_resolves_unknown
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.prepared_comparison
