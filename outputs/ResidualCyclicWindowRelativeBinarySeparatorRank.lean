import ResidualCyclicWindowRelativeBinaryComponentRankNative
import ResidualBinaryTorsoArticulationContractionNative
import ResidualJointParityComponentsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open BinaryTorsoPath.Articulation (Profile regions region_excludes regions_agree regions_cover region_closed)
open BinaryTorsoPath.Articulation.Contraction (Entry pack removed admitsValue boundaryRows boundaryRows_exact)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold localState rowSupport)
open FrameClosure (Small)
open AffineRelativeBasis (solveRank solveRank_exact)

set_option maxHeartbeats 3700000
set_option maxRecDepth 13000

abbrev Query := State × Nat
abbrev Plan := Query × List Entry
abbrev Eqn := AffineEquation Nat

def regionQuery (q : Query) : BinaryTorsoPath.Articulation.Query := (scaffold q.1,q.2)

def pinned (q : Query) (b : Bool) : State := (q.1.1,[(q.2,b)] :: q.1.2)

def Model (s : State) (a : Nat → Bool) : Prop := s.1.Holds a ∧ s.2.eval a = true
def Admits (q : Query) (b : Bool) : Prop := ∃ a,Model q.1 a ∧ a q.2 = b

theorem pinned_sat (q : Query) (b : Bool) : Satisfiable (pinned q b) ↔ Admits q b := by
  simp only [Satisfiable,Admits,Model,pinned,CNF.eval_cons,Clause.eval_cons,
    Clause.eval_nil,Bool.or_false,Bool.and_eq_true,Literal.eval_eq_true_iff]
  exact exists_congr fun _ => by tauto

def profile (cap : Nat) (q : Query) : Profile :=
  (solveRank cap (pinned q false),solveRank cap (pinned q true))

theorem profile_exact {cap : Nat} {q : Query} {bit answer : Bool}
    (out : BinaryTorsoPath.Articulation.valueAt bit (profile cap q) = some answer) :
    answer = true ↔ Admits q bit := by
  have verdict : solveRank cap (pinned q bit) = some answer := by cases bit <;> exact out
  exact (solveRank_exact verdict).trans (pinned_sat q bit)

def selected (cap : Nat) (q : Query) : List Entry :=
  (regions (regionQuery q)).filterMap fun ns => pack ns (profile cap (localState q.1 ns,q.2))

def Valid (q : Query) (ps : List Entry) : Prop :=
  ∀ e ∈ ps,e.1 ∈ regions (regionQuery q) ∧
    ∀ bit, admitsValue e bit = true ↔ Admits (localState q.1 e.1,q.2) bit

theorem selected_valid (cap : Nat) (q : Query) : Valid q (selected cap q) := by
  intro e he
  obtain ⟨ns,listed,hit⟩ := List.mem_filterMap.mp he
  cases h : profile cap (localState q.1 ns,q.2) with
  | mk lo hi =>
    cases lo with
    | none => simp [pack,h] at hit
    | some a =>
      cases hi with
      | none => simp [pack,h] at hit
      | some b =>
        have eq : (ns,a,b) = e := by simpa [pack,h] using hit
        subst e
        refine ⟨listed,fun bit => ?_⟩
        cases bit
        · exact profile_exact (bit := false) (by rw [h]; rfl)
        · exact profile_exact (bit := true) (by rw [h]; rfl)

def restAffine (s : State) (xs : Names) : XORSAT.System :=
  s.1.filter fun e => !(e.vars.any xs.contains)

def message (v : Nat) (ps : List Entry) : CNF Nat :=
  boundaryRows v (ps.all (·.2.1)) (ps.all (·.2.2))

def replace (p : Plan) : State :=
  (restAffine p.1.1 (removed p.2),message p.1.2 p.2 ++ outsideRows p.1.1.2 (removed p.2))

def contract (cap : Nat) (q : Query) : State := replace (q,selected cap q)

private theorem localAffine {s : State} {ns : Names} {e : Eqn} :
    e ∈ (localState s ns).1 ↔ e ∈ s.1 ∧ ∃ v ∈ e.vars,v ∈ ns := by
  simp [localState,List.any_eq_true]

private theorem retainedAffine {s : State} {xs : Names} {e : Eqn} :
    e ∈ restAffine s xs ↔ e ∈ s.1 ∧ ∀ v ∈ e.vars,v ∉ xs := by
  simp [restAffine]

private theorem eqn_agree {e : Eqn} {a b : Nat → Bool} (same : ∀ v ∈ e.vars,a v = b v) :
    e.Holds a ↔ e.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left same]

private theorem message_exact (v : Nat) (ps : List Entry) (a : Nat → Bool) :
    (message v ps).eval a = true ↔ ∀ e ∈ ps,admitsValue e (a v) = true := by
  unfold message
  rw [boundaryRows_exact]
  cases h : a v <;> simp [admitsValue,List.all_eq_true]

private theorem body_closed {q : Query} {ns : Names}
    (listed : ns ∈ regions (regionQuery q)) {r : Clause Nat}
    (hr : r ∈ (localState q.1 ns).2) {l : Literal Nat} (hl : l ∈ r) (off : l.1 ≠ q.2) :
    l.1 ∈ ns := by
  obtain ⟨old,t,used,hit⟩ := mem_local.mp hr
  have touch : r ∈ TwoTerminal.localRows (scaffold q.1) ns :=
    mem_local.mpr ⟨List.mem_append_left _ old,t,used,hit⟩
  exact region_closed listed touch hl off

private theorem equation_closed {q : Query} {ns : Names}
    (listed : ns ∈ regions (regionQuery q)) {e : Eqn} (he : e ∈ (localState q.1 ns).1)
    {v : Nat} (hv : v ∈ e.vars) (off : v ≠ q.2) : v ∈ ns := by
  obtain ⟨old,t,used,hit⟩ := localAffine.mp he
  have touch : rowSupport e ∈ TwoTerminal.localRows (scaffold q.1) ns :=
    mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem old),(t,true),
      List.mem_map_of_mem (f := fun u => (u,true)) used,hit⟩
  exact region_closed listed touch (List.mem_map_of_mem (f := fun u => (u,true)) hv) off

/-- Replace disjoint private regions by a common exact boundary condition. -/
theorem projectRegions_by {α : Type} {s : State} {groups : List (Names × α)}
    {border : Nat → Prop} {summary : (Nat → Bool) → Prop}
    (disjoint : ∀ ns ∈ groups.map Prod.fst, ∀ ms ∈ groups.map Prod.fst, ∀ v ∈ ns,v ∈ ms → ns = ms)
    (external : ∀ ns ∈ groups.map Prod.fst, ∀ v ∈ ns, ¬ border v)
    (affineScope : ∀ ns ∈ groups.map Prod.fst, ∀ e ∈ (localState s ns).1,
      ∀ v ∈ e.vars,border v ∨ v ∈ ns)
    (ordinaryScope : ∀ ns ∈ groups.map Prod.fst, ∀ r ∈ (localState s ns).2,
      ∀ l ∈ r,border l.1 ∨ l.1 ∈ ns)
    (table : ∀ a,summary a ↔ ∀ ns ∈ groups.map Prod.fst,
      ∃ w,Model (localState s ns) w ∧ ∀ v,border v → w v = a v) (a : Nat → Bool) :
    let erased := (groups.map Prod.fst).flatten
    (restAffine s erased).Holds a ∧ summary a ∧ (outsideRows s.2 erased).eval a = true ↔
      ∃ b,Model s b ∧ ∀ v ∉ erased,b v = a v := by
  classical
  let erased := (groups.map Prod.fst).flatten
  let located (v : Nat) := ∃ ns ∈ groups.map Prod.fst,v ∈ ns
  have loc (v : Nat) : located v ↔ v ∈ erased := List.mem_flatten.symm
  have borderOff (v : Nat) (on : border v) : v ∉ erased := by
    intro h
    obtain ⟨ns,hs,hit⟩ := (loc v).mpr h
    exact external ns hs v hit on
  dsimp only
  rw [table]
  constructor
  · rintro ⟨aff,permits,body⟩
    let witness (ns : Names) (used : ns ∈ groups.map Prod.fst) := (permits ns used).choose
    have spec (ns : Names) (used : ns ∈ groups.map Prod.fst) :
        Model (localState s ns) (witness ns used) ∧ ∀ v,border v → witness ns used v = a v :=
      (permits ns used).choose_spec
    let b (v : Nat) := if h : located v then witness h.choose h.choose_spec.1 v else a v
    have off (v : Nat) (hv : v ∉ erased) : b v = a v :=
      dite_eq_right (fun h => hv ((loc v).mp h))
    have inside {ns : Names} (hn : ns ∈ groups.map Prod.fst) {v : Nat} (hv : v ∈ ns) :
        b v = witness ns hn v := by
      have present : located v := ⟨ns,hn,hv⟩
      have same : present.choose = ns :=
        disjoint _ present.choose_spec.1 ns hn v present.choose_spec.2 hv
      unfold b
      rw [dite_eq_left present]
      simp only [same]
    have route {ns : Names} (hn : ns ∈ groups.map Prod.fst) (v : Nat) (h : border v ∨ v ∈ ns) :
        b v = witness ns hn v := by
      rcases h with on | hv
      · exact (off _ (borderOff v on)).trans ((spec _ hn).2 v on).symm
      · exact inside hn hv
    refine ⟨b,⟨?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩,off⟩
    · intro e source
      by_cases kept : ∀ v ∈ e.vars,v ∉ erased
      · have keep := retainedAffine.mpr ⟨source,kept⟩
        exact (eqn_agree fun v hv => off v (kept v hv)).mpr (aff e keep)
      · push Not at kept
        obtain ⟨v,used,there⟩ := kept
        obtain ⟨ns,hn,hv⟩ := (loc v).mpr there
        have belongs : e ∈ (localState s ns).1 := localAffine.mpr ⟨source,v,used,hv⟩
        exact (eqn_agree (fun w hw => route hn w (affineScope ns hn e belongs w hw))).mpr
          ((spec ns hn).1.1 e belongs)
    · intro r source
      by_cases kept : ∀ l ∈ r,l.1 ∉ erased
      · have keep := mem_outside.mpr ⟨source,kept⟩
        exact (Clause.eval_congr fun l hl => off l.1 (kept l hl)).trans
          ((CNF.eval_eq_true_iff ..).mp body r keep)
      · push Not at kept
        obtain ⟨l,hl,there⟩ := kept
        obtain ⟨ns,hn,hv⟩ := (loc l.1).mpr there
        have belongs : r ∈ (localState s ns).2 := mem_local.mpr ⟨source,l,hl,hv⟩
        have evals := (CNF.eval_eq_true_iff ..).mp (spec ns hn).1.2 r belongs
        exact (Clause.eval_congr fun t ht => route hn t.1 (ordinaryScope ns hn r belongs t ht)).trans evals
  · rintro ⟨b,⟨aff,body⟩,agrees⟩
    refine ⟨?_,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e he
      obtain ⟨source,safe⟩ := retainedAffine.mp he
      exact (eqn_agree fun v hv => agrees v (safe v hv)).mp (aff e source)
    · intro ns _
      refine ⟨b,⟨fun r hr => aff r (localAffine.mp hr).1,?_⟩,fun v hv => agrees v (borderOff v hv)⟩
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp body r (mem_local.mp hr).1
    · intro r used
      obtain ⟨source,safe⟩ := mem_outside.mp used
      exact (Clause.eval_congr fun l hl => agrees l.1 (safe l hl)).symm.trans
        ((CNF.eval_eq_true_iff ..).mp body r source)

theorem projectRegions_exact {α : Type} {s : State} {groups : List (Names × α)}
    {border : Nat → Prop} {summary : CNF Nat}
    (disjoint : ∀ ns ∈ groups.map Prod.fst, ∀ ms ∈ groups.map Prod.fst, ∀ v ∈ ns,v ∈ ms → ns = ms)
    (external : ∀ ns ∈ groups.map Prod.fst, ∀ v ∈ ns, ¬ border v)
    (affineScope : ∀ ns ∈ groups.map Prod.fst, ∀ e ∈ (localState s ns).1,
      ∀ v ∈ e.vars,border v ∨ v ∈ ns)
    (ordinaryScope : ∀ ns ∈ groups.map Prod.fst, ∀ r ∈ (localState s ns).2,
      ∀ l ∈ r,border l.1 ∨ l.1 ∈ ns)
    (table : ∀ a,summary.eval a = true ↔ ∀ ns ∈ groups.map Prod.fst,
      ∃ w,Model (localState s ns) w ∧ ∀ v,border v → w v = a v) (a : Nat → Bool) :
    let erased := (groups.map Prod.fst).flatten
    Model (restAffine s erased,summary ++ outsideRows s.2 erased) a ↔
      ∃ b,Model s b ∧ ∀ v ∉ erased,b v = a v := by
  dsimp only [Model]
  rw [CNF.eval_append,Bool.and_eq_true]
  exact projectRegions_by disjoint external affineScope ordinaryScope table a

theorem projectMixedRegions_exact {α : Type} {s : State} {groups : List (Names × α)}
    {border : Nat → Prop} {summary : State}
    (disjoint : ∀ ns ∈ groups.map Prod.fst, ∀ ms ∈ groups.map Prod.fst, ∀ v ∈ ns,v ∈ ms → ns = ms)
    (external : ∀ ns ∈ groups.map Prod.fst, ∀ v ∈ ns, ¬ border v)
    (affineScope : ∀ ns ∈ groups.map Prod.fst, ∀ e ∈ (localState s ns).1,
      ∀ v ∈ e.vars,border v ∨ v ∈ ns)
    (ordinaryScope : ∀ ns ∈ groups.map Prod.fst, ∀ r ∈ (localState s ns).2,
      ∀ l ∈ r,border l.1 ∨ l.1 ∈ ns)
    (table : ∀ a,Model summary a ↔ ∀ ns ∈ groups.map Prod.fst,
      ∃ w,Model (localState s ns) w ∧ ∀ v,border v → w v = a v) (a : Nat → Bool) :
    let erased := (groups.map Prod.fst).flatten
    Model (restAffine s erased ++ summary.1,summary.2 ++ outsideRows s.2 erased) a ↔
      ∃ b,Model s b ∧ ∀ v ∉ erased,b v = a v := by
  let erased := (groups.map Prod.fst).flatten
  change Model (restAffine s erased ++ summary.1,summary.2 ++ outsideRows s.2 erased) a ↔ _
  have exactness := projectRegions_by disjoint external affineScope ordinaryScope table a
  change (restAffine s erased).Holds a ∧ Model summary a ∧ (outsideRows s.2 erased).eval a = true ↔ _ at exactness
  simp only [Model,AffineRelativeBasis.holds_append,CNF.eval_append,Bool.and_eq_true] at exactness ⊢
  constructor
  · rintro ⟨⟨aff,extra⟩,ordinary,frame⟩
    exact exactness.mp ⟨aff,⟨extra,ordinary⟩,frame⟩
  · intro witness
    obtain ⟨aff,⟨extra,ordinary⟩,frame⟩ := exactness.mpr witness
    exact ⟨⟨aff,extra⟩,ordinary,frame⟩

theorem replace_exact {q : Query} {ps : List Entry} (ok : Valid q ps) (a : Nat → Bool) :
    Model (replace (q,ps)) a ↔ ∃ b,Model q.1 b ∧ ∀ v ∉ removed ps,b v = a v := by
  have listed (ns : Names) (used : ns ∈ ps.map Prod.fst) : ns ∈ regions (regionQuery q) := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact (ok e he).1
  refine projectRegions_exact (s := q.1) (groups := ps) (border := fun v => v = q.2)
    (summary := message q.2 ps) ?_ ?_ ?_ ?_ ?_ a
  · exact fun ns hn ms hm _ hv hw => regions_agree (listed ns hn) (listed ms hm) hv hw
  · intro ns hn v hv eq
    exact region_excludes (listed ns hn) (eq ▸ hv)
  · intro ns hn e he v hv
    by_cases eq : v = q.2
    · exact .inl eq
    · exact .inr (equation_closed (listed ns hn) he hv eq)
  · intro ns hn r hr l hl
    by_cases eq : l.1 = q.2
    · exact .inl eq
    · exact .inr (body_closed (listed ns hn) hr hl eq)
  · intro w
    rw [message_exact]
    constructor
    · intro allowed ns hn
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
      obtain ⟨b,holds,same⟩ := ((ok e he).2 _).mp (allowed e he)
      exact ⟨b,holds,fun _ eq => by simpa only [eq] using same⟩
    · intro allowed e he
      obtain ⟨b,holds,same⟩ := allowed e.1 (List.mem_map_of_mem he)
      exact ((ok e he).2 _).mpr ⟨b,holds,same _ rfl⟩

theorem contract_sat (cap : Nat) (q : Query) : Satisfiable (contract cap q) ↔ Satisfiable q.1 := by
  constructor
  · rintro ⟨a,aff,body⟩
    obtain ⟨b,model,_⟩ := (replace_exact (selected_valid cap q) a).mp ⟨aff,body⟩
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(replace_exact (selected_valid cap q) a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem replace_width {q : Query} (width : Small q.1.2) (ps : List Entry) :
    Small (replace (q,ps)).2 := by
  intro r hr
  rcases List.mem_append.mp hr with summary | old
  · change r ∈ boundaryRows _ _ _ at summary
    cases h₀ : ps.all (·.2.1) <;> cases h₁ : ps.all (·.2.2) <;> simp_all [boundaryRows]
  · exact width r (mem_outside.mp old).1

def candidates (s : State) : Names := (scaffold s).distinctVars

def budgetRows (s : State) : CNF Nat :=
  [] :: (candidates s).flatMap fun v => [[(v,false)],[(v,true)]]

theorem message_sublist {s : State} {v : Nat} (used : v ∈ candidates s) (ps : List Entry) :
    (message v ps).Sublist (budgetRows s) := by
  have left : [(v,false)] ∈ budgetRows s :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,used,by simp⟩)
  have right : [(v,true)] ∈ budgetRows s :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,used,by simp⟩)
  cases h₀ : ps.all (·.2.1) <;> cases h₁ : ps.all (·.2.2)
  · have empty : ([] : Clause Nat) ∈ budgetRows s := List.mem_cons_self
    simpa [message,boundaryRows,h₀,h₁] using empty
  · simpa [message,boundaryRows,h₀,h₁] using List.singleton_sublist.mpr right
  · simpa [message,boundaryRows,h₀,h₁] using List.singleton_sublist.mpr left
  · simp [message,boundaryRows,h₀,h₁]

def sweep (cap : Nat) (s : State) : State :=
  (candidates s).foldl (fun cur v => contract cap (cur,v)) s

theorem sweep_sat (cap : Nat) (s : State) : Satisfiable (sweep cap s) ↔ Satisfiable s := by
  have each (order : Names) (t : State) :
      Satisfiable (order.foldl (fun cur v => contract cap (cur,v)) t) ↔ Satisfiable t := by
    induction order generalizing t with
    | nil => rfl
    | cons v list ih => exact (ih (contract cap (t,v))).trans (contract_sat cap (t,v))
  exact each _ _

theorem sweep_width {s : State} (width : Small s.2) (cap : Nat) : Small (sweep cap s).2 := by
  have each (order : Names) (t : State) (base : Small t.2) :
      Small (order.foldl (fun cur v => contract cap (cur,v)) t).2 := by
    induction order generalizing t with
    | nil => exact base
    | cons v tail ih => exact ih (contract cap (t,v)) (replace_width base _)
  exact each _ _ width

def decideSwept (cap : Nat) (s : State) : Option Bool :=
  let result := sweep cap s
  ComponentRank.solveParts cap result (AffineFrameConsequences.hull result.2)

theorem decideSwept_exact {cap : Nat} {s : State} {b : Bool}
    (width : Small s.2) (out : decideSwept cap s = some b) : b = true ↔ Satisfiable s := by
  let t := sweep cap s
  change ComponentRank.solveParts cap t (AffineFrameConsequences.hull t.2) = some b at out
  have small : Small t.2 := sweep_width (s := s) width cap
  have verdict : b = true ↔ Satisfiable t :=
    ComponentRank.solveParts_exact (fun _ => AffineFrameConsequences.hull_holds small) out
  exact verdict.trans (sweep_sat cap s)

def decideGiven (cap : Nat) (s : State) (facts : XORSAT.System) : Option Bool :=
  (ComponentRank.decideGiven cap s facts).orElse (fun _ => decideSwept cap (ComponentRank.enriched s facts))

theorem decideGiven_exact {cap : Nat} {s : State} {b : Bool}
    (width : Small s.2) (scope : ∀ e ∈ s.1,e.vars ⊆ s.2.vars)
    (out : decideGiven cap s (AffineFrameConsequences.hull s.2) = some b) :
    b = true ↔ Satisfiable s := by
  let facts := AffineFrameConsequences.hull s.2
  let t := ComponentRank.enriched s facts
  have clean : Satisfiable t ↔ Satisfiable s :=
    ComponentRank.enriched_sat (fun _ => AffineFrameConsequences.hull_holds width)
  change (ComponentRank.decideGiven cap s facts).orElse (fun _ => decideSwept cap t) = some b at out
  exact BinaryTorsoPath.Mixed.orElse_sound (fun _ => ComponentRank.decideGiven_exact width scope)
    (fun _ h => (decideSwept_exact (s := t) width h).trans clean) out

def readClosed (cap : Nat) (s : State) : Option Bool :=
  decideGiven cap s (AffineFrameConsequences.hull s.2)

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then readClosed cap (FrameClosure.closedState s) else none

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at out
  split at out
  · rename_i on
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp on r hr)
    exact (decideGiven_exact (FrameClosure.closedState_width width) (FrameClosure.closedState_scope s) out).trans
      (FrameClosure.closedState_sat width)
  · contradiction

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : ComponentRank.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold ComponentRank.solveMixed at old
  split at old
  · rename_i enabled
    let closed := FrameClosure.closedState s
    let facts := AffineFrameConsequences.hull closed.2
    change ComponentRank.decideGiven cap closed facts = some b at old
    unfold solveMixed
    rw [ite_eq_left enabled]
    change (ComponentRank.decideGiven cap closed facts).orElse
      (fun _ => decideSwept cap (ComponentRank.enriched closed facts)) = some b
    rw [old]
    rfl
  · contradiction

#print axioms projectRegions_exact
#print axioms projectMixedRegions_exact
#print axioms pinned_sat
#print axioms selected_valid
#print axioms replace_exact
#print axioms sweep_sat
#print axioms sweep_width
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank
