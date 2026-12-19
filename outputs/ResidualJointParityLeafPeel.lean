import ResidualJointParityComponentsNative

/-! Eliminate the interior of a joint support branch while retaining its one-bit boundary exactly. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local outsideRows mem_outside)
open TwoTerminal.SignedIncidence
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_closed componentQuery)

abbrev Packet := (Nat × Scope) × Equations

def names (s : State) : Scope := (scaffold s).distinctVars

def erasedScaffold (s : State) (x : Nat) : CNF Nat :=
  (scaffold s).map fun r => r.filter fun l => l.1 != x

def attaches (s : State) (x : Nat) (ns : Scope) : Bool :=
  (scaffold (localState s ns)).vars.contains x

def sides (s : State) (x : Nat) : List Scope :=
  ((regions (erasedScaffold s x)).filter (attaches s x)).mergeSort fun a b => decide (a.length ≤ b.length)

def pin (s : State) (x : Nat) (b : Bool) : State := (⟨[x],b⟩ :: s.1,s.2)

def boundary (x : Nat) (left right : Bool) : Equations := admit ⟨[x],false⟩ left right

def offer (k : Nat) (s : State) (x : Nat) (ns : Scope) : Option Packet :=
  let local_ := localState s ns
  (solveBlock k (pin local_ x false)).bind fun left =>
    (solveBlock k (pin local_ x true)).map fun right => ((x,ns),boundary x left right)

def around (k : Nat) (s : State) (x : Nat) : Option Packet :=
  let choices := sides s x
  if 2 ≤ choices.length then choices.findSome? (offer k s x) else none

def pick (k : Nat) (s : State) : Option Packet := (names s).findSome? (around k s)

def retire (s : State) (ns : Scope) : State :=
  (s.1.filter (fun e => !(e.vars.any ns.contains)),outsideRows s.2 ns)

def replace (s : State) (p : Packet) : State :=
  let remaining := retire s p.1.2
  (remaining.1 ++ p.2,remaining.2)

def step (k : Nat) (s : State) : State := (pick k s).elim s (replace s)

def tick (k : Nat) (p : State × Bool) : State × Bool :=
  if p.2 then p else (pick k p.1).elim (p.1,true) (fun replacement => (replace p.1 replacement,false))

def close (k : Nat) (s : State) : State := ((tick k)^[((names s).length)] (s,false)).1

def attempt (k : Nat) (s : State) : Option Bool := solveDirect k (close k (BatchRepair.expose s))

private theorem region_names {f : CNF Nat} {ns : Scope} (h : ns ∈ regions f) :
    ns ⊆ f.vars ∧ ∃ v, v ∈ ns := by
  let q := componentQuery f
  have listed : ns ∈ Components.catalogue q := Components.discover_mem.mp h
  obtain ⟨root,found,eq⟩ := Cofactor.Blocks.block_cases listed
  exact ⟨fun v hv =>
    CNF.mem_distinctVars.mp ((Cofactor.Blocks.mem_active.mp (Cofactor.Blocks.block_scope listed hv)).1),
    ⟨root,eq ▸ Components.seed_hit found⟩⟩

private theorem omit_var {s : State} {x v : Nat} (used : v ∈ (erasedScaffold s x).vars) :
    v ∈ (scaffold s).vars ∧ v ≠ x := by
  obtain ⟨r,used,pol,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨source,where_,rfl⟩ := List.mem_map.mp used
  obtain ⟨member,different⟩ := List.mem_filter.mp lit
  exact ⟨CNF.mem_vars.mpr ⟨source,where_,pol,member⟩,by simpa using different⟩

private theorem side_region {s : State} {x : Nat} {ns : Scope} (listed : ns ∈ sides s x) :
    ns ∈ regions (erasedScaffold s x) := by
  have kept : ns ∈ (regions (erasedScaffold s x)).filter (attaches s x) := by
    simpa only [sides,List.mem_mergeSort] using listed
  exact (List.mem_filter.mp kept).1
theorem side_scope {s : State} {x : Nat} {ns : Scope} (listed : ns ∈ sides s x) :
    ns ⊆ names s ∧ x ∉ ns ∧ ∃ v, v ∈ ns := by
  have ⟨covers,nonempty⟩ := region_names (side_region listed)
  exact ⟨fun _ used => CNF.mem_distinctVars.mpr (omit_var (covers used)).1,
    fun used => (omit_var (covers used)).2 rfl,nonempty⟩

private theorem slice_closed {s : State} {x : Nat} {ns : Scope} (listed : ns ∈ sides s x)
    {r : Clause Nat} (source : r ∈ scaffold s) (touch : ∃ l ∈ r,l.1 ∈ ns)
    {m : Literal Nat} (u : m ∈ r) : m.1 ∈ ns ∨ m.1 = x := by
  obtain ⟨l,hl,inScope⟩ := touch
  have xOut := (side_scope listed).2.1
  have present : l ∈ r.filter (fun l => l.1 != x) := List.mem_filter.mpr
    ⟨hl,by simpa using (fun h : l.1 = x => xOut (h ▸ inScope))⟩
  have active : ns ∈ regions (erasedScaffold s x) := side_region listed
  have touched : r.filter (fun l => l.1 != x) ∈ localRows (erasedScaffold s x) ns :=
    mem_local.mpr ⟨List.mem_map_of_mem source,l,present,inScope⟩
  by_cases atBoundary : m.1 = x
  · exact .inr atBoundary
  · exact .inl (region_closed active touched (List.mem_filter.mpr ⟨u,by simpa using atBoundary⟩))

private theorem local_affine_closed {s : State} {x : Nat} {ns : Scope} (listed : ns ∈ sides s x)
    {e : Eqn} (used : e ∈ (localState s ns).1) {v : Nat} (hv : v ∈ e.vars) : v ∈ ns ∨ v = x := by
  obtain ⟨whole,touch⟩ := List.mem_filter.mp used
  obtain ⟨w,hw,inside⟩ := List.any_eq_true.mp touch
  exact slice_closed listed (List.mem_append_right _ (List.mem_map_of_mem (f := rowSupport) whole))
    ⟨(w,true),List.mem_map_of_mem hw,List.contains_iff_mem.mp inside⟩ (List.mem_map_of_mem (f := (·,true)) hv)

private theorem local_ordinary_closed {s : State} {x : Nat} {ns : Scope} (listed : ns ∈ sides s x)
    {r : Clause Nat} (used : r ∈ (localState s ns).2) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ ns ∨ l.1 = x :=
  slice_closed listed (List.mem_append_left _ (mem_local.mp used).1) (mem_local.mp used).2 hl

theorem pin_exact (s : State) (x : Nat) (b : Bool) :
    Satisfiable (pin s x b) ↔ ∃ a, s.1.Holds a ∧ s.2.eval a = true ∧ a x = b := by
  simp only [pin,Satisfiable,AffineSystem.Holds,List.forall_mem_cons,AffineEquation.Holds,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  tauto

private theorem boundary_exact (x : Nat) (left right : Bool) (a : Nat → Bool) :
    (boundary x left right).Holds a ↔ (if a x then right else left) = true := by
  cases left <;> cases right <;> cases h : a x <;>
    simp [boundary,admit,impossible,atBit,AffineSystem.Holds,AffineEquation.Holds,h,← Bool.zero_eq_false]

private theorem boundary_scope (x : Nat) (left right : Bool) :
    ∀ e ∈ boundary x left right,e.vars ⊆ [x] := by
  cases left <;> cases right <;> simp [boundary,admit,impossible,atBit]

theorem boundary_shape (x : Nat) (left right : Bool) :
    (boundary x left right).length ≤ 1 ∧
      ∀ e ∈ boundary x left right, e.vars = [] ∨ e.vars = [x] := by
  cases left <;> cases right <;> simp [boundary,admit,impossible,atBit]

theorem offer_exact {k : Nat} {s : State} {x : Nat} {ns : Scope} {p : Packet}
    (found : offer k s x ns = some p) :
    ∃ l r, p = ((x,ns),boundary x l r) ∧
      solveBlock k (pin (localState s ns) x false) = some l ∧
      solveBlock k (pin (localState s ns) x true) = some r := by
  obtain ⟨l,left,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r,right,rfl⟩ := Option.map_eq_some_iff.mp tail
  exact ⟨l,r,rfl,left,right⟩

theorem pick_exact {k : Nat} {s : State} {p : Packet} (found : pick k s = some p) :
    ∃ x ∈ names s, ∃ ns ∈ sides s x, ∃ l r, p = ((x,ns),boundary x l r) ∧
      solveBlock k (pin (localState s ns) x false) = some l ∧
      solveBlock k (pin (localState s ns) x true) = some r := by
  obtain ⟨x,live,row⟩ := List.exists_of_findSome?_eq_some found
  dsimp only [around] at row
  split at row
  · obtain ⟨ns,there,packet⟩ := List.exists_of_findSome?_eq_some row
    obtain ⟨l,r,eq,h0,h1⟩ := offer_exact packet
    exact ⟨x,live,ns,there,l,r,eq,h0,h1⟩
  · contradiction

theorem replace_exact {k : Nat} {s : State} {x : Nat} {ns : Scope} {l r : Bool}
    (listed : ns ∈ sides s x)
    (left : solveBlock k (pin (localState s ns) x false) = some l)
    (right : solveBlock k (pin (localState s ns) x true) = some r) :
    Satisfiable (replace s ((x,ns),boundary x l r)) ↔ Satisfiable s := by
  have phase (b : Bool) : (if b then r else l) = true ↔ Satisfiable (pin (localState s ns) x b) := by
    cases b
    · exact solve_block_exact left
    · exact solve_block_exact right
  constructor
  · rintro ⟨a,board,ordinary⟩
    obtain ⟨kept,signal⟩ := (AffineRelativeBasis.holds_append _ _ a).mp board
    have allowed := (boundary_exact x l r a).mp signal
    obtain ⟨b,localAff,localCNF,agrees⟩ := (pin_exact _ _ _).mp ((phase (a x)).mp allowed)
    let c := patch ns a b
    have inside {v : Nat} (vIn : v ∈ ns ∨ v = x) : c v = b v := by
      rcases vIn with here | rfl
      · exact ite_eq_left (List.contains_iff_mem.mpr here)
      · exact (ite_eq_right (fun seen => (side_scope listed).2.1 (List.contains_iff_mem.mp seen))).trans agrees.symm
    have outside {v : Nat} (off : v ∉ ns) : c v = a v :=
      ite_eq_right (fun seen => off (List.contains_iff_mem.mp seen))
    refine ⟨c,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e used
      by_cases touches : e.vars.any ns.contains = true
      · have here : e ∈ (localState s ns).1 := List.mem_filter.mpr ⟨used,touches⟩
        have eq : e.vars.map c = e.vars.map b := List.map_congr_left
          (fun _ hv => inside (local_affine_closed listed here hv))
        simpa only [AffineEquation.Holds,eq] using localAff e here
      · have here : e ∈ (retire s ns).1 := List.mem_filter.mpr ⟨used,by simp [Bool.eq_false_iff.mpr touches]⟩
        have eq : e.vars.map c = e.vars.map a := List.map_congr_left
          (fun v hv => outside (fun h => touches (List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr h⟩)))
        simpa only [AffineEquation.Holds,eq] using kept e here
    · intro clause used
      by_cases touches : TwoTerminal.touches ns clause = true
      · have here : clause ∈ (localState s ns).2 := List.mem_filter.mpr ⟨used,touches⟩
        exact (Clause.eval_congr (fun q hq => inside (local_ordinary_closed listed here hq))).trans
          ((CNF.eval_eq_true_iff ..).mp localCNF clause here)
      · have here : clause ∈ (retire s ns).2 := List.mem_filter.mpr ⟨used,by simp [Bool.eq_false_iff.mpr touches]⟩
        exact (Clause.eval_congr (fun q hq => outside ((mem_outside.mp here).2 q hq))).trans
          ((CNF.eval_eq_true_iff ..).mp ordinary clause here)
  · rintro ⟨a,board,ordinary⟩
    have pinned : Satisfiable (pin (localState s ns) x (a x)) := (pin_exact _ _ _).mpr
      ⟨a,fun e eIn => board e (List.mem_filter.mp eIn).1,
        (CNF.eval_eq_true_iff ..).mpr (fun clause h => (CNF.eval_eq_true_iff ..).mp ordinary clause (mem_local.mp h).1),rfl⟩
    have signal := (boundary_exact x l r a).mpr ((phase (a x)).mpr pinned)
    exact ⟨a,(AffineRelativeBasis.holds_append _ _ a).mpr
      ⟨fun e h => board e (List.mem_filter.mp h).1,signal⟩,
      (CNF.eval_eq_true_iff ..).mpr (fun clause h => (CNF.eval_eq_true_iff ..).mp ordinary clause (mem_outside.mp h).1)⟩

theorem step_exact (k : Nat) (s : State) : Satisfiable (step k s) ↔ Satisfiable s := by
  cases found : pick k s with
  | none => simp [step,found]
  | some p =>
    obtain ⟨x,_,ns,listed,l,r,rfl,left,right⟩ := pick_exact found
    simpa only [step,found,Option.elim_some] using replace_exact listed left right

theorem mem_names {s : State} {v : Nat} :
    v ∈ names s ↔ v ∈ s.2.vars ∨ v ∈ XORSAT.labels s.1 := by
  rw [names,CNF.mem_distinctVars]
  constructor
  · rintro seen
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp seen
    rcases List.mem_append.mp hr with clause | affine
    · exact .inl (CNF.mem_vars.mpr ⟨r,clause,b,lit⟩)
    · obtain ⟨e,used,rfl⟩ := List.mem_map.mp affine
      obtain ⟨w,hw,h⟩ := List.mem_map.mp lit
      have eq : w = v := congrArg Prod.fst h
      exact .inr (XORSAT.mem_labels.mpr ⟨e,used,eq ▸ hw⟩)
  · rintro (ordinary | affine)
    · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp ordinary
      exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,b,lit⟩
    · obtain ⟨e,used,hw⟩ := XORSAT.mem_labels.mp affine
      exact CNF.mem_vars.mpr ⟨rowSupport e,List.mem_append_right _ (List.mem_map_of_mem used),true,List.mem_map_of_mem hw⟩

private theorem replaced_names {s : State} {x : Nat} {ns : Scope} {l r : Bool} (xLive : x ∈ names s) :
    names (replace s ((x,ns),boundary x l r)) ⊆ names s := by
  intro v used
  rcases mem_names.mp used with ordinary | affine
  · obtain ⟨clause,kept,b,lit⟩ := CNF.mem_vars.mp ordinary
    exact mem_names.mpr (.inl (CNF.mem_vars.mpr ⟨clause,(mem_outside.mp kept).1,b,lit⟩))
  · obtain ⟨e,kept,inside⟩ := XORSAT.mem_labels.mp affine
    rcases List.mem_append.mp kept with old | added
    · exact mem_names.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,(List.mem_filter.mp old).1,inside⟩))
    · exact (List.mem_singleton.mp (boundary_scope x l r e added inside)).symm ▸ xLive

private theorem erased_names {s : State} {x : Nat} {ns : Scope} {l r : Bool} (xOut : x ∉ ns) :
    ∀ v ∈ ns,v ∉ names (replace s ((x,ns),boundary x l r)) := by
  intro v here used
  rcases mem_names.mp used with ordinary | affine
  · obtain ⟨r,kept,b,lit⟩ := CNF.mem_vars.mp ordinary
    exact (mem_outside.mp kept).2 (v,b) lit here
  · obtain ⟨e,used,inside⟩ := XORSAT.mem_labels.mp affine
    rcases List.mem_append.mp used with kept | added
    · have hit : e.vars.any ns.contains = true := List.any_eq_true.mpr ⟨v,inside,List.contains_iff_mem.mpr here⟩
      have miss := (List.mem_filter.mp kept).2
      rw [hit] at miss
      contradiction
    · exact xOut (List.mem_singleton.mp (boundary_scope x l r e added inside) ▸ here)

theorem step_names (k : Nat) (s : State) : names (step k s) ⊆ names s := by
  cases found : pick k s with
  | none => simp [step,found]
  | some p =>
    obtain ⟨x,xLive,ns,_,l,r,rfl,_,_⟩ := pick_exact found
    simpa only [step,found,Option.elim_some] using (replaced_names (ns := ns) (l := l) (r := r) xLive)

theorem chosen_progress {k : Nat} {s : State} {p : Packet} (found : pick k s = some p) :
    (names (step k s)).length < (names s).length := by
  obtain ⟨x,_,ns,listed,l,r,rfl,_,_⟩ := pick_exact found
  obtain ⟨subset,outside,v,hv⟩ := side_scope listed
  have erased : v ∉ names (step k s) := by
    simpa only [step,found,Option.elim_some] using erased_names (l := l) (r := r) outside v hv
  have freshList : (v :: names (step k s)).Nodup :=
    List.nodup_cons.mpr ⟨erased,CNF.nodup_distinctVars _⟩
  exact freshList.length_le_of_subset (fun w hw =>
    (List.mem_cons.mp hw).elim (fun same => same.symm ▸ subset hv) (fun later => step_names k s later))

theorem tick_refines (k : Nat) (p : State × Bool) (safe : p.2 = true → step k p.1 = p.1) :
    (tick k p).1 = step k p.1 ∧ ((tick k p).2 = true → step k (tick k p).1 = (tick k p).1) := by
  obtain ⟨s,done⟩ := p
  cases done
  · cases found : pick k s <;> simp [tick,step,found]
  · have eq := safe rfl
    exact ⟨eq.symm,fun _ => eq⟩

theorem close_eq_iterate (k : Nat) (s : State) : close k s = (step k)^[(names s).length] s := by
  have trace (n : Nat) : (((tick k)^[n]) (s,false)).1 = (step k)^[n] s ∧
      ((((tick k)^[n]) (s,false)).2 = true → step k (((tick k)^[n]) (s,false)).1 = (((tick k)^[n]) (s,false)).1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      obtain ⟨first,frozen⟩ := tick_refines k _ ih.2
      exact ⟨first.trans (congrArg (step k) ih.1),frozen⟩
  exact (trace _).1

theorem close_exact (k : Nat) (s : State) : Satisfiable (close k s) ↔ Satisfiable s := by
  rw [close_eq_iterate]
  have trace (n : Nat) : Satisfiable ((step k)^[n] s) ↔ Satisfiable s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact trace _

theorem close_fixed (k : Nat) (s : State) : pick k (close k s) = none := by
  have trace (n : Nat) (p : State) (enough : (names p).length ≤ n) : pick k ((step k)^[n] p) = none := by
    induction n generalizing p with
    | zero =>
      cases found : pick k p with
      | none => exact found
      | some move => have smaller := chosen_progress found; omega
    | succ n ih =>
      cases found : pick k p with
      | none =>
        have fixed : step k p = p := by simp [step,found]
        simpa only [Function.iterate_fixed fixed] using found
      | some move =>
        rw [Function.iterate_succ_apply]
        have smaller := chosen_progress found
        exact ih _ (by omega)
  rw [close_eq_iterate]
  exact trace _ s le_rfl

theorem attempt_exact {k : Nat} {s : State} {b : Bool} (hit : attempt k s = some b) :
    b = true ↔ Satisfiable s :=
  (solve_direct_exact hit).trans ((close_exact _ _).trans (BatchRepair.expose_sat s))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel
