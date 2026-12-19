import ResidualJointParityLeafPeelNative
import ResidualContextGroundSeparatorPairNative

/-! Project a closed mixed branch to its exact two-variable relation. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open LeafPeel (names mem_names retire)
open TwoTerminal (localRows mem_local mem_outside bits bits_complete)
open TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open BinaryTorsoPath
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator
namespace CutReports
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair
  (Admits emit deny deny_exact orderedPairs ordered_mem emit_poly ordered_pairs_poly)
end CutReports

abbrev Pins := Nat × Nat
abbrev Bits := Bool × Bool
abbrev Packet := Scope × CNF Nat

set_option maxHeartbeats 1600000

def cut (s : State) (p : Pins) : TwoCut.Query := (scaffold s,p)

def joinsBoth (s : State) (p : Pins) (ns : Scope) : Bool :=
  let used := (scaffold (localState s ns)).vars
  used.contains p.1 && used.contains p.2

def sides (s : State) (p : Pins) : List Scope :=
  ((TwoCut.regions (cut s p)).filter (joinsBoth s p)).mergeSort fun a b => decide (a.length ≤ b.length)

def pin (s : State) (p : Pins) (b : Bits) : State := (s.1,TwoCut.withBits (s.2,p) b)

def profile (k : Nat) (s : State) (p : Pins) : TwoCut.Profile :=
  TwoCut.tabulate fun b => solveBlock k (pin s p b)

def complete (q : TwoCut.Profile) : Bool :=
  bits.all fun b => (TwoCut.valueAt b q).isSome

def offer (k : Nat) (s : State) (p : Pins) (ns : Scope) : Option Packet :=
  let answers := profile k (localState s ns) p
  if complete answers then some (ns,CutReports.emit p answers) else none

def around (k : Nat) (s : State) (p : Pins) : Option Packet :=
  let choices := sides s p
  if 2 ≤ choices.length then choices.findSome? (offer k s p) else none

def pick (k : Nat) (s : State) : Option Packet :=
  (CutReports.orderedPairs (names s)).findSome? (around k s)

def replace (s : State) (p : Packet) : State :=
  let outside := retire s p.1
  (outside.1,outside.2 ++ p.2)

def step (k : Nat) (s : State) : State := (pick k s).elim s (replace s)

def tick (k : Nat) (p : State × Bool) : State × Bool :=
  if p.2 then p else (pick k p.1).elim (p.1,true) (fun next => (replace p.1 next,false))

def close (k : Nat) (s : State) : State := ((tick k)^[(names s).length] (s,false)).1

def ready (k : Nat) (s : State) : Bool :=
  decide (s.1.length ≤ k) && s.2.all fun r => decide (r.length ≤ 2)

def quick (k : Nat) (s : State) : Bool :=
  ready k s && s.1.isEmpty

def solveTick (k : Nat) (p : State × Bool) : State × Bool :=
  if quick k p.1 then (p.1,true) else tick k p

def reduceForSolve (k : Nat) (s : State) : State :=
  ((solveTick k)^[(names s).length] (s,false)).1

def attempt (k : Nat) (s : State) : Option Bool := solveDirect k (reduceForSolve k (BatchRepair.expose s))

private theorem side_region {s : State} {p : Pins} {ns : Scope} (listed : ns ∈ sides s p) :
    ns ∈ TwoCut.regions (cut s p) := by
  have kept : ns ∈ (TwoCut.regions (cut s p)).filter (joinsBoth s p) := by
    simpa only [sides,List.mem_mergeSort] using listed
  exact (List.mem_filter.mp kept).1

theorem side_scope {s : State} {p : Pins} {ns : Scope} (listed : ns ∈ sides s p) :
    ns ⊆ names s ∧ p.1 ∉ ns ∧ p.2 ∉ ns ∧ ∃ v, v ∈ ns := by
  have inBook := discover_mem.mp (side_region listed)
  have live {v : Nat} (used : v ∈ ns) := (TwoCut.hidden_exact (cut s p) v).mp
    (Blocks.mem_active.mp (Blocks.block_scope inBook used)).2
  obtain ⟨v,seed,same⟩ := Blocks.block_cases inBook
  exact ⟨fun _ used => (live used).1,fun used => (live used).2.1 rfl,
    fun used => (live used).2.2 rfl,⟨v,same ▸ seed_hit seed⟩⟩

private theorem closed {s : State} {p : Pins} {ns : Scope} (listed : ns ∈ sides s p)
    {r : Clause Nat} (used : r ∈ localRows (scaffold s) ns) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ ns ∨ l.1 = p.1 ∨ l.1 = p.2 := by
  by_cases x : l.1 = p.1
  · exact .inr (.inl x)
  by_cases y : l.1 = p.2
  · exact .inr (.inr y)
  exact .inl (TwoCut.region_closed (side_region listed) used hl ⟨x,y⟩)

private theorem affine_closed {s : State} {p : Pins} {ns : Scope} (listed : ns ∈ sides s p)
    {e : AffineEquation Nat} (used : e ∈ (localState s ns).1) {v : Nat} (hv : v ∈ e.vars) :
    v ∈ ns ∨ v = p.1 ∨ v = p.2 := by
  obtain ⟨prior,seen⟩ := List.mem_filter.mp used
  obtain ⟨w,hw,inside⟩ := List.any_eq_true.mp seen
  exact closed listed (mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem prior),
    (w,true),List.mem_map_of_mem hw,List.contains_iff_mem.mp inside⟩)
    (List.mem_map_of_mem (f := (·,true)) hv)

private theorem clause_closed {s : State} {p : Pins} {ns : Scope} (listed : ns ∈ sides s p)
    {r : Clause Nat} (used : r ∈ (localState s ns).2) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ ns ∨ l.1 = p.1 ∨ l.1 = p.2 := by
  obtain ⟨old,w,hw,inside⟩ := mem_local.mp used
  exact closed listed (mem_local.mpr ⟨List.mem_append_left _ old,w,hw,inside⟩) hl

theorem pin_exact (s : State) (p : Pins) (b : Bits) :
    Satisfiable (pin s p b) ↔ CutReports.Admits (s,p) b := by
  apply exists_congr
  intro a
  simp only [pin,TwoCut.withBits,Feedback.Units.Model,CNF.eval_cons,Bool.and_eq_true,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,beq_iff_eq]
  tauto

theorem summary_shape (p : Pins) (q : TwoCut.Profile) :
    (CutReports.emit p q).length ≤ 4 ∧
      ∀ r ∈ CutReports.emit p q,r.length = 2 ∧ ∀ l ∈ r,l.1 = p.1 ∨ l.1 = p.2 := by
  refine ⟨?_,?_⟩
  · simpa only [CutReports.emit,List.length_map,TwoTerminal.bits,List.length_cons,List.length_nil] using
      (List.length_filter_le (fun b => TwoCut.valueAt b q == some false) bits)
  · intro r used
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp used
    simp [CutReports.deny]

theorem summary_exact {k : Nat} {s : State} {p : Pins} (ready : complete (profile k s p) = true)
    (a : Nat → Bool) :
    (CutReports.emit p (profile k s p)).eval a = true ↔ Satisfiable (pin s p (a p.1,a p.2)) := by
  have full := (List.all_eq_true.mp ready) (a p.1,a p.2) (bits_complete _ _)
  simp only [profile,TwoCut.value_tabulate] at full
  obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp full
  rw [← solve_block_exact reply]
  constructor
  · intro accepts
    cases b with
    | true => rfl
    | false =>
      have row : CutReports.deny p (a p.1,a p.2) ∈ CutReports.emit p (profile k s p) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,by
          simp [profile,reply]⟩)
      exact ((CutReports.deny_exact ..).mp ((CNF.eval_eq_true_iff ..).mp accepts _ row) ⟨rfl,rfl⟩).elim
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨d,active,rfl⟩ := List.mem_map.mp used
    apply (CutReports.deny_exact ..).mpr
    rintro ⟨left,right⟩
    have eq : d = (a p.1,a p.2) := Prod.ext left.symm right.symm
    have forbidden := (List.mem_filter.mp active).2
    subst d
    simp [profile,reply,yes] at forbidden

theorem replace_project {k : Nat} {s : State} {p : Pins} {ns : Scope} (listed : ns ∈ sides s p)
    (ready : complete (profile k (localState s ns) p) = true) (a : Nat → Bool) :
    Feedback.Units.Model (replace s (ns,CutReports.emit p (profile k (localState s ns) p))) a ↔
      ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ Feedback.Units.Model s b := by
  have ⟨_,noLeft,noRight,_⟩ := side_scope listed
  constructor
  · rintro ⟨kept,accepts⟩
    have ⟨outer,table⟩ : (retire s ns).2.eval a = true ∧
        (CutReports.emit p (profile k (localState s ns) p)).eval a = true := by
      simpa only [replace,CNF.eval_append,Bool.and_eq_true] using accepts
    obtain ⟨w,⟨localAff,localCNF⟩,left,right⟩ :=
      (pin_exact ..).mp ((summary_exact ready a).mp table)
    let b := patch ns a w
    have same (v : Nat) (off : v ∉ ns) : b v = a v :=
      ite_eq_right (fun h => off (List.contains_iff_mem.mp h))
    have agrees (v : Nat) (used : v ∈ ns ∨ v = p.1 ∨ v = p.2) : b v = w v := by
      rcases used with inner | rfl | rfl
      · exact ite_eq_left (List.contains_iff_mem.mpr inner)
      · exact (same _ noLeft).trans left.symm
      · exact (same _ noRight).trans right.symm
    refine ⟨b,same,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e used
      cases hits : e.vars.any ns.contains with
      | false =>
        have member : e ∈ (retire s ns).1 := List.mem_filter.mpr ⟨used,by simp [hits]⟩
        have eq : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv =>
          same v fun h => Bool.false_ne_true (hits.symm.trans
            (List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr h⟩))
        simpa only [AffineEquation.Holds,eq] using kept e member
      | true =>
        have member : e ∈ (localState s ns).1 := List.mem_filter.mpr ⟨used,hits⟩
        have eq : e.vars.map b = e.vars.map w := List.map_congr_left fun v hv =>
          agrees v (affine_closed listed member hv)
        simpa only [AffineEquation.Holds,eq] using localAff e member
    · intro r used
      cases hits : TwoTerminal.touches ns r with
      | false =>
        have member : r ∈ (retire s ns).2 := List.mem_filter.mpr ⟨used,by simp [hits]⟩
        exact (Clause.eval_congr (fun l hl => same l.1 ((mem_outside.mp member).2 l hl))).trans
          ((CNF.eval_eq_true_iff ..).mp outer r member)
      | true =>
        have member : r ∈ (localState s ns).2 := List.mem_filter.mpr ⟨used,hits⟩
        exact (Clause.eval_congr (fun l hl => agrees l.1 (clause_closed listed member hl))).trans
          ((CNF.eval_eq_true_iff ..).mp localCNF r member)
  · rintro ⟨b,same,board,ordinary⟩
    have trace := (CNF.eval_eq_true_iff ..).mp ordinary
    have pinned : Satisfiable (pin (localState s ns) p (a p.1,a p.2)) := (pin_exact ..).mpr
      ⟨b,⟨fun e he => board e (List.mem_filter.mp he).1,
        (CNF.eval_eq_true_iff ..).mpr (fun r hr => trace r (mem_local.mp hr).1)⟩,same _ noLeft,same _ noRight⟩
    refine ⟨?_,?_⟩
    · intro e used
      obtain ⟨prior,miss⟩ := List.mem_filter.mp used
      have eq : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv =>
        same v fun h => by simp [List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr h⟩] at miss
      simpa only [AffineEquation.Holds,eq] using board e prior
    · change ((retire s ns).2 ++ CutReports.emit p (profile k (localState s ns) p)).eval a = true
      rw [CNF.eval_append,Bool.and_eq_true]
      refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,(summary_exact ready a).mpr pinned⟩
      intro r hr
      obtain ⟨prior,away⟩ := mem_outside.mp hr
      exact (Clause.eval_congr (fun l hl => (same l.1 (away l hl)).symm)).trans (trace r prior)

theorem pick_exact {k : Nat} {s : State} {out : Packet} (found : pick k s = some out) :
    ∃ p ∈ CutReports.orderedPairs (names s), ∃ ns ∈ sides s p,
      complete (profile k (localState s ns) p) = true ∧ out = (ns,CutReports.emit p (profile k (localState s ns) p)) := by
  obtain ⟨p,valid,selected⟩ := List.exists_of_findSome?_eq_some found
  dsimp only [around] at selected
  split at selected
  · obtain ⟨ns,listed,hit⟩ := List.exists_of_findSome?_eq_some selected
    dsimp only [offer] at hit
    split at hit
    · exact ⟨p,valid,ns,listed,by assumption,(Option.some.inj hit).symm⟩
    · contradiction
  · contradiction

theorem pick_exists_of_local_bound {k : Nat} {s : State} {p : Pins} {ns : Scope}
    (valid : p ∈ CutReports.orderedPairs (names s)) (branches : 2 ≤ (sides s p).length)
    (listed : ns ∈ sides s p) (rows : (localState s ns).1.length ≤ k)
    (thin : ∀ r ∈ (localState s ns).2,r.length ≤ 2) : (pick k s).isSome = true := by
  have known (b : Bits) : (solveBlock k (pin (localState s ns) p b)).isSome = true := by
    apply solve_block_total (s := pin (localState s ns) p b) rows
    intro r used
    simp only [pin,TwoCut.withBits,List.mem_cons] at used
    rcases used with rfl | rfl | old
    · simp
    · simp
    · exact thin r old
  have ready : complete (profile k (localState s ns) p) = true := by
    apply List.all_eq_true.mpr
    intro b _
    simpa only [profile,TwoCut.value_tabulate] using known b
  have present : offer k s p ns = some (ns,CutReports.emit p (profile k (localState s ns) p)) :=
    by simp [offer,ready]
  refine Option.isSome_iff_ne_none.mpr fun no => ?_
  have empty := (List.findSome?_eq_none_iff.mp no) p valid
  have failed : (sides s p).findSome? (offer k s p) = none := by simpa [around,branches] using empty
  have clash := (List.findSome?_eq_none_iff.mp failed) ns listed
  rw [present] at clash
  contradiction

theorem step_exact (k : Nat) (s : State) : Satisfiable (step k s) ↔ Satisfiable s := by
  cases found : pick k s with
  | none => simp [step,found]
  | some out =>
    obtain ⟨p,_,ns,listed,ready,rfl⟩ := pick_exact found
    rw [step,found,Option.elim_some]
    constructor
    · rintro ⟨a,proof⟩
      obtain ⟨b,_,model⟩ := (replace_project listed ready a).mp proof
      exact ⟨b,model⟩
    · rintro ⟨a,proof⟩
      exact ⟨a,(replace_project listed ready a).mpr ⟨a,fun _ _ => rfl,proof⟩⟩

private theorem replacement_names {s : State} {p : Pins} {ns : Scope} {q : TwoCut.Profile}
    (valid : p ∈ CutReports.orderedPairs (names s)) :
    names (replace s (ns,CutReports.emit p q)) ⊆ names s := by
  intro v used
  have ⟨left,right,_⟩ := CutReports.ordered_mem.mp valid
  rcases mem_names.mp used with ordinary | affine
  · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp ordinary
    rcases List.mem_append.mp hr with old | new
    · exact mem_names.mpr (.inl (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,b,lit⟩))
    · exact ((summary_shape p q).2 r new).2 (v,b) lit |>.elim (fun eq => (show v = p.1 from eq).symm ▸ left) (fun eq => (show v = p.2 from eq).symm ▸ right)
  · obtain ⟨e,keep,inside⟩ := XORSAT.mem_labels.mp affine
    exact mem_names.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,(List.mem_filter.mp keep).1,inside⟩))

private theorem erased_names {s : State} {p : Pins} {ns : Scope} {q : TwoCut.Profile}
    (left : p.1 ∉ ns) (right : p.2 ∉ ns) :
    ∀ v ∈ ns,v ∉ names (replace s (ns,CutReports.emit p q)) := by
  intro v here used
  rcases mem_names.mp used with ordinary | affine
  · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp ordinary
    rcases List.mem_append.mp hr with old | new
    · exact (mem_outside.mp old).2 (v,b) lit here
    · exact ((summary_shape p q).2 r new).2 (v,b) lit |>.elim (fun eq => left (eq ▸ here))
        (fun eq => right (eq ▸ here))
  · obtain ⟨e,kept,inside⟩ := XORSAT.mem_labels.mp affine
    have hit : e.vars.any ns.contains = true :=
      List.any_eq_true.mpr ⟨v,inside,List.contains_iff_mem.mpr here⟩
    have miss := (List.mem_filter.mp kept).2
    rw [hit] at miss
    contradiction

theorem step_names (k : Nat) (s : State) : names (step k s) ⊆ names s := by
  cases found : pick k s with
  | none => simp [step,found]
  | some out =>
    obtain ⟨p,valid,ns,_,_,rfl⟩ := pick_exact found
    simpa only [step,found,Option.elim_some] using replacement_names (ns := ns) (q := profile k (localState s ns) p) valid

theorem chosen_progress {k : Nat} {s : State} {out : Packet} (found : pick k s = some out) :
    (names (step k s)).length < (names s).length := by
  obtain ⟨p,_,ns,listed,_,rfl⟩ := pick_exact found
  obtain ⟨subset,left,right,v,hv⟩ := side_scope listed
  have erased : v ∉ names (step k s) := by
    simpa only [step,found,Option.elim_some] using erased_names (q := profile k (localState s ns) p) left right v hv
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

theorem ready_total {k : Nat} {s : State} (yes : ready k s = true) : (solveDirect k s).isSome = true := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  apply solve_direct_total_of_local_bound _ yes.2
  intro ns _
  change (s.1.filter (fun e => e.vars.any ns.contains)).length ≤ k
  exact (List.length_filter_le ..).trans yes.1

theorem tick_moves (k : Nat) (p : State × Bool) :
    (tick k p).1 = p.1 ∨ (tick k p).1 = step k p.1 := by
  by_cases frozen : p.2 = true
  · exact .inl (by simp [tick,frozen])
  · right
    cases found : pick k p.1 <;> simp [tick,step,frozen,found]

theorem solve_tick_moves (k : Nat) (p : State × Bool) :
    (solveTick k p).1 = p.1 ∨ (solveTick k p).1 = step k p.1 := by
  by_cases fit : quick k p.1 = true
  · exact .inl (by simp [solveTick,fit])
  · simpa [solveTick,fit] using tick_moves k p

theorem reduce_exact (k : Nat) (s : State) : Satisfiable (reduceForSolve k s) ↔ Satisfiable s := by
  have preserves (p : State × Bool) : Satisfiable (solveTick k p).1 ↔ Satisfiable p.1 := by
    rcases solve_tick_moves k p with fixed | moved
    · rw [fixed]
    · rw [moved,step_exact]
  have trace (n : Nat) : Satisfiable (((solveTick k)^[n] (s,false)).1) ↔ Satisfiable s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',preserves,ih]
  exact trace _

theorem attempt_exact {k : Nat} {s : State} {b : Bool} (hit : attempt k s = some b) :
    b = true ↔ Satisfiable s :=
  (solve_direct_exact hit).trans ((reduce_exact _ _).trans (BatchRepair.expose_sat s))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel
