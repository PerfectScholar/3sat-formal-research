import ResidualJointParityTripleProfileNative

/-! Contract mixed branches with an exactly representable three-name interface. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineScopedShortening (labels)
open LeafPeel (names mem_names retire)
open TripleProfile (Ports Model)
open TwoTerminal (localRows mem_local mem_outside)
open TwoTerminal.SignedIncidence.Components (discover discover_mem seed_hit catalogue_closed)
open TernaryMixedRelation (pointOf)

abbrev Packet := Scope × State

set_option maxHeartbeats 1900000

def cut (s : State) (p : Ports) : Trim.Query :=
  (scaffold s,(names s).filter fun v => !(labels p).contains v)

def joins (s : State) (p : Ports) (ns : Scope) : Bool :=
  let used := (scaffold (localState s ns)).vars
  (labels p).all used.contains

def sides (s : State) (p : Ports) : List Scope :=
  ((discover (cut s p)).filter (joins s p)).mergeSort fun a b => decide (a.length ≤ b.length)

def candidates (vs : Scope) : List Ports :=
  let pairs := PairPeel.CutReports.orderedPairs vs
  vs.flatMap fun v => (pairs.filter fun q => decide (v < q.1)).map (v,·)

def offer (k : Nat) (s : State) (p : Ports) (ns : Scope) : Option Packet :=
  (TripleProfile.summarize k (localState s ns) p).map (ns,·)

def around (k : Nat) (s : State) (p : Ports) : Option Packet :=
  let choices := sides s p
  if 2 ≤ choices.length then choices.findSome? (offer k s p) else none

def pick (k : Nat) (s : State) : Option Packet := (candidates (names s)).findSome? (around k s)

def replace (s : State) (packet : Packet) : State :=
  let outside := retire s packet.1
  (outside.1 ++ packet.2.1,outside.2 ++ packet.2.2)

def step (k : Nat) (s : State) : State := (pick k s).elim s (replace s)

def attempt (k : Nat) (s : State) : Option Bool :=
  let start := BatchRepair.expose s
  (pick k start).bind fun packet => PairPeel.attempt k (replace start packet)

theorem candidates_mem {vs : Scope} {p : Ports} : p ∈ candidates vs ↔
    p.1 ∈ vs ∧ p.2.1 ∈ vs ∧ p.2.2 ∈ vs ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 := by
  rcases p with ⟨a,b,c⟩
  constructor
  · intro seen
    obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp seen
    obtain ⟨q,ok,h⟩ := List.mem_map.mp inside
    cases h
    obtain ⟨pair,order⟩ := List.mem_filter.mp ok
    obtain ⟨hb,hc,bc⟩ := PairPeel.CutReports.ordered_mem.mp pair
    exact ⟨hv,hb,hc,of_decide_eq_true order,bc⟩
  · rintro ⟨ha,hb,hc,ab,bc⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨(b,c),
      List.mem_filter.mpr ⟨PairPeel.CutReports.ordered_mem.mpr ⟨hb,hc,bc⟩,decide_eq_true ab⟩,rfl⟩⟩

private theorem side_region {s : State} {p : Ports} {ns : Scope} (listed : ns ∈ sides s p) :
    ns ∈ discover (cut s p) := by
  have kept : ns ∈ (discover (cut s p)).filter (joins s p) := by
    simpa only [sides,List.mem_mergeSort] using listed
  exact (List.mem_filter.mp kept).1

theorem side_scope {s : State} {p : Ports} {ns : Scope} (listed : ns ∈ sides s p) :
    ns ⊆ names s ∧ (∀ v ∈ labels p,v ∉ ns) ∧ ∃ v,v ∈ ns := by
  have inBook := discover_mem.mp (side_region listed)
  have live {v : Nat} (used : v ∈ ns) :=
    (List.mem_filter.mp (Blocks.mem_active.mp (Blocks.block_scope inBook used)).2)
  obtain ⟨v,seed,same⟩ := Blocks.block_cases inBook
  refine ⟨fun _ used => (live used).1,?_,⟨v,same ▸ seed_hit seed⟩⟩
  intro w port inside
  exact (by simpa using (live inside).2 : w ∉ labels p) port

private theorem row_closed {s : State} {p : Ports} {ns : Scope} (listed : ns ∈ sides s p)
    {r : Clause Nat} (used : r ∈ localRows (scaffold s) ns) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ ns ∨ l.1 ∈ labels p := by
  by_cases port : l.1 ∈ labels p
  · exact .inr port
  have visible : l.1 ∈ names s := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,(mem_local.mp used).1,l.2,hl⟩)
  have allowed : l.1 ∈ (cut s p).2 := List.mem_filter.mpr ⟨visible,by simpa using port⟩
  exact .inl (catalogue_closed (discover_mem.mp (side_region listed)) r used l hl allowed)

private theorem affine_closed {s : State} {p : Ports} {ns : Scope} (listed : ns ∈ sides s p)
    {e : AffineEquation Nat} (used : e ∈ (localState s ns).1) {v : Nat} (hv : v ∈ e.vars) :
    v ∈ ns ∨ v ∈ labels p := by
  obtain ⟨prior,seen⟩ := List.mem_filter.mp used
  obtain ⟨w,hw,inside⟩ := List.any_eq_true.mp seen
  exact row_closed listed (mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem prior),
    (w,true),List.mem_map_of_mem hw,List.contains_iff_mem.mp inside⟩)
    (List.mem_map_of_mem (f := (·,true)) hv)

private theorem clause_closed {s : State} {p : Ports} {ns : Scope} (listed : ns ∈ sides s p)
    {r : Clause Nat} (used : r ∈ (localState s ns).2) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ ns ∨ l.1 ∈ labels p := by
  obtain ⟨old,w,hw,inside⟩ := mem_local.mp used
  exact row_closed listed (mem_local.mpr ⟨List.mem_append_left _ old,w,hw,inside⟩) hl

private theorem port_agrees {p : Ports} {a b : Nat → Bool} (agree : pointOf p b = pointOf p a) :
    ∀ v ∈ labels p,b v = a v := by
  intro v used
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact congrArg Prod.fst agree
  · exact congrArg (fun q => q.2.1) agree
  · exact congrArg (fun q => q.2.2) agree

private theorem point_eq {p : Ports} {a b : Nat → Bool} (agree : ∀ v ∈ labels p,b v = a v) :
    pointOf p b = pointOf p a := by
  exact Prod.ext (agree _ (by simp [labels]))
    (Prod.ext (agree _ (by simp [labels])) (agree _ (by simp [labels])))

theorem replace_project_if {s : State} {p : Ports} {ns : Scope} {q : State}
    (listed : ns ∈ sides s p)
    (meaning : ∀ a : Nat → Bool, Model (retire s ns) a →
      (Model q a ↔ ∃ b,Model (localState s ns) b ∧ pointOf p b = pointOf p a)) (a : Nat → Bool) :
    Model (replace s (ns,q)) a ↔ ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ Model s b := by
  obtain ⟨_,separate,_⟩ := side_scope listed
  change (AffineSystem.Holds ((retire s ns).1 ++ q.1) a ∧
    ((retire s ns).2 ++ q.2).eval a = true) ↔ _
  rw [AffineRelativeBasis.holds_append,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨kept,info⟩,outer,table⟩
    obtain ⟨w,⟨localAff,localCNF⟩,ports⟩ := (meaning a ⟨kept,outer⟩).mp ⟨info,table⟩
    let b := patch ns a w
    have same (v : Nat) (off : v ∉ ns) : b v = a v :=
      ite_eq_right (fun h => off (List.contains_iff_mem.mp h))
    have agrees (v : Nat) (used : v ∈ ns ∨ v ∈ labels p) : b v = w v := by
      rcases used with inner | port
      · exact ite_eq_left (List.contains_iff_mem.mpr inner)
      · exact (same v (separate v port)).trans (port_agrees ports v port).symm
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
    have local_ : Model (localState s ns) b := ⟨fun e he => board e (List.mem_filter.mp he).1,
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => trace r (mem_local.mp hr).1)⟩
    have exterior : Model (retire s ns) a := by
      refine ⟨?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      · intro e used
        obtain ⟨prior,miss⟩ := List.mem_filter.mp used
        have eq : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv =>
          same v fun h => by simp [List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr h⟩] at miss
        simpa only [AffineEquation.Holds,eq] using board e prior
      · intro r hr
        obtain ⟨prior,away⟩ := mem_outside.mp hr
        exact (Clause.eval_congr (fun l hl => (same l.1 (away l hl)).symm)).trans (trace r prior)
    have ⟨info,table⟩ := (meaning a exterior).mpr
      ⟨b,local_,point_eq (fun v hv => same v (separate v hv))⟩
    exact ⟨⟨exterior.1,info⟩,exterior.2,table⟩

theorem replace_project {k : Nat} {s : State} {p : Ports} {ns : Scope} {q : State}
    (listed : ns ∈ sides s p) (found : TripleProfile.summarize k (localState s ns) p = some q) (a : Nat → Bool) :
    Model (replace s (ns,q)) a ↔ ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ Model s b :=
  replace_project_if listed (fun b _ => TripleProfile.summarize_exact found b) a

theorem pick_exact {k : Nat} {s : State} {out : Packet} (found : pick k s = some out) :
    ∃ p ∈ candidates (names s), ∃ ns ∈ sides s p, ∃ summary,
      TripleProfile.summarize k (localState s ns) p = some summary ∧ out = (ns,summary) := by
  obtain ⟨p,valid,selected⟩ := List.exists_of_findSome?_eq_some found
  dsimp only [around] at selected
  split at selected
  · obtain ⟨ns,listed,hit⟩ := List.exists_of_findSome?_eq_some selected
    obtain ⟨summary,ready,shape⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨p,valid,ns,listed,summary,ready,shape.symm⟩
  · contradiction

theorem picks_accepted_side {k : Nat} {s : State} {p : Ports} {ns : Scope} {summary : State}
    (valid : p ∈ candidates (names s)) (many : 2 ≤ (sides s p).length) (listed : ns ∈ sides s p)
    (found : TripleProfile.summarize k (localState s ns) p = some summary) : (pick k s).isSome = true := by
  refine Option.isSome_iff_ne_none.mpr fun no => ?_
  have failure := (List.findSome?_eq_none_iff.mp no) p valid
  have empty : (sides s p).findSome? (offer k s p) = none := by simpa [around,many] using failure
  have missed := (List.findSome?_eq_none_iff.mp empty) ns listed
  simp [offer,found] at missed

theorem replace_exact {k : Nat} {s : State} {packet : Packet} (found : pick k s = some packet) :
    Satisfiable (replace s packet) ↔ Satisfiable s := by
  obtain ⟨p,_,ns,listed,q,ready,rfl⟩ := pick_exact found
  constructor
  · rintro ⟨a,proof⟩
    obtain ⟨b,_,model⟩ := (replace_project listed ready a).mp proof
    exact ⟨b,model⟩
  · rintro ⟨a,proof⟩
    exact ⟨a,(replace_project listed ready a).mpr ⟨a,fun _ _ => rfl,proof⟩⟩

theorem step_exact (k : Nat) (s : State) : Satisfiable (step k s) ↔ Satisfiable s := by
  cases found : pick k s with
  | none => simp [step,found]
  | some packet => simpa only [step,found,Option.elim_some] using replace_exact found

theorem replace_progress {s : State} {p : Ports} {ns : Scope} {q : State}
    (valid : p ∈ candidates (names s)) (listed : ns ∈ sides s p)
    (equations : ∀ e ∈ q.1,e.vars ⊆ labels p)
    (clauses : ∀ r ∈ q.2,∀ l ∈ r,l.1 ∈ labels p) :
    (names (replace s (ns,q))).length < (names s).length := by
  obtain ⟨space,off,v,here⟩ := side_scope listed
  obtain ⟨a,b,c,_,_⟩ := candidates_mem.mp valid
  have port (w : Nat) (used : w ∈ labels p) : w ∈ names s := by
    simpa only [labels,List.mem_cons,List.not_mem_nil,or_false] using
      (show w = p.1 ∨ w = p.2.1 ∨ w = p.2.2 → w ∈ names s by
        rintro (rfl | rfl | rfl) <;> assumption) (by simpa [labels] using used)
  have survives {w : Nat} (used : w ∈ names (replace s (ns,q))) : w ∈ names s ∧ w ∉ ns := by
    rcases mem_names.mp used with ordinary | affine
    · obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp ordinary
      rcases List.mem_append.mp hr with old | new
      · exact ⟨mem_names.mpr (.inl (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,bit,lit⟩)),
          (mem_outside.mp old).2 (w,bit) lit⟩
      · exact ⟨port w (clauses r new (w,bit) lit),off w (clauses r new (w,bit) lit)⟩
    · obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp affine
      rcases List.mem_append.mp he with old | new
      · exact ⟨mem_names.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,(List.mem_filter.mp old).1,used⟩)),
          fun inside => by
            have hit : e.vars.any ns.contains = true :=
              List.any_eq_true.mpr ⟨w,used,List.contains_iff_mem.mpr inside⟩
            have misses := (List.mem_filter.mp old).2
            rw [hit] at misses
            contradiction⟩
      · have label : w ∈ labels p := equations e new used
        exact ⟨port w label,off w label⟩
  have erased : v ∉ names (replace s (ns,q)) := fun used => (survives used).2 here
  have distinct : (v :: names (replace s (ns,q))).Nodup := List.nodup_cons.mpr ⟨erased,CNF.nodup_distinctVars _⟩
  exact distinct.length_le_of_subset (fun w hw =>
    (List.mem_cons.mp hw).elim (fun eq => eq.symm ▸ space here) (fun later => (survives later).1))

theorem chosen_progress {k : Nat} {s : State} {out : Packet} (found : pick k s = some out) :
    (names (step k s)).length < (names s).length := by
  obtain ⟨p,valid,ns,listed,q,accepted,rfl⟩ := pick_exact found
  obtain ⟨_,equations,clauses⟩ := TripleProfile.compile_shape (TripleProfile.summarize_data accepted).2
  simpa only [step,found,Option.elim_some] using replace_progress valid listed
    (fun e he => by rw [equations e he]) (fun r hr => (clauses r hr).2)

theorem attempt_exact {k : Nat} {s : State} {b : Bool} (hit : attempt k s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨packet,found,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (PairPeel.attempt_exact decided).trans ((replace_exact found).trans (BatchRepair.expose_sat s))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel

