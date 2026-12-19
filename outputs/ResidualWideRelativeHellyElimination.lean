import ResidualWideRelativeHellySupport

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly

open Cslib.Logic.PL
open CompatibilityClosure (Domains Feasible)
open Entry.Exterior (Batch Ready)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
  renaming check -> checkPins

def supports (s : Board) (v : Vertex) (p : Clause Nat) (e : Endpoint) : Bool :=
  allowed s (v.1,p) e

def supportFamily (s : Board) (v : Vertex) : List Endpoint :=
  (endpoints (neighbors s v)).filter fun e => allowed s e e

def recognizable (s : Board) (v : Vertex) : Bool :=
  scan (liveRows s v) (supportFamily s v) (supports s v)

def keepPair (s : Board) (v : Vertex) (near : List Nat) (pq : Pair) : Bool :=
  if near.contains pq.1.1 && near.contains pq.2.1
  then through s v near pq.1 pq.2
  else true

def retire (s : Board) (v : Vertex) : Board :=
  restrict s v (keepPair s v ((neighbors s v).map Prod.fst))

def candidate (s : Board) (v : Vertex) : Bool :=
  eligible s v || recognizable s v

def project (s : Board) (v : Vertex) : Board :=
  if eligible s v then PairCompatibility.retire s v else retire s v

def step (s : Board) : Option Board :=
  if dead s then none else (s.1.find? (candidate s)).map (project s)

def close := closeWith step

def fromBoard (s : Board) : Option Bool :=
  let core := PairCompatibility.close s
  (inspect core).orElse fun _ => inspect (close core)

def decideDomains (o : Oracle) (ds : Domains) : Option Bool :=
  if checkPins o [] then fromBoard (prepare o ds) else some false

def decide (batch : Batch) : Option Bool :=
  let o := build batch.1
  let ds := CompatibilityClosure.close o (batch.2.map fun r => r.2.2)
  (CompatibilityClosure.inspect o ds).orElse fun _ => decideDomains o ds

set_option maxHeartbeats 1800000

private theorem chosen_in_family {s : Board} {v t : Vertex} {p : Clause Nat}
    (neighbor : t ∈ neighbors s v) (live : p ∈ liveRows s t) : (t.1,p) ∈ supportFamily s v :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨t,neighbor,List.mem_map_of_mem (live_exact.mp live).1⟩,(live_exact.mp live).2⟩

private theorem keep_pair_exact {s : Board} {v : Vertex} {near : List Nat} {x y : Endpoint}
    (left : x.1 ∈ near) (right : y.1 ∈ near) :
    keepPair s v near (x,y) = true ↔
      ∃ p ∈ liveRows s v,supports s v p x = true ∧ supports s v p y = true := by
  simp [keepPair,through,left,right,supports,List.any_eq_true]

theorem retire_exact {s : Board} {v : Vertex} (unique : Unique s) (seen : v ∈ s.1)
    (live : liveRows s v ≠ []) (pass : recognizable s v = true) :
    Model (retire s v) ↔ Model s := by
  apply restrict_exact unique seen
  · intro pick livePick edges
    let selected := (neighbors s v).map fun t => (t.1,pick t.1)
    have inFamily : ∀ e ∈ selected,e ∈ supportFamily s v := by
      intro e he
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
      exact chosen_in_family ht (livePick t (neighbor_exact.mp ht).1)
    have pairs : PairwiseSupport (liveRows s v) (supports s v) selected := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      have kept := (restrict_pair.mp (edges a (neighbor_exact.mp ha).1 b (neighbor_exact.mp hb).1)).2
      have aNear : a.1 ∈ (neighbors s v).map Prod.fst := List.mem_map_of_mem ha
      have bNear : b.1 ∈ (neighbors s v).map Prod.fst := List.mem_map_of_mem hb
      obtain ⟨p,hp,left,right⟩ := (keep_pair_exact aNear bNear).mp kept
      refine ⟨p,hp,fun e he => ?_⟩
      rcases List.mem_pair.mp he with rfl | rfl <;> assumption
    obtain ⟨p,hp,cover⟩ := common_of_scan live pass selected inFamily pairs
    exact ⟨p,hp,fun t ht => cover (t.1,pick t.1) (List.mem_map_of_mem ht)⟩
  · intro p hp x y hx hy
    unfold keepPair
    split
    · exact List.any_eq_true.mpr ⟨p,hp,by simp [hx,hy]⟩
    · rfl

private theorem step_view {s out : Board} (hit : step s = some out) :
    ∃ v ∈ s.1,liveRows s v ≠ [] ∧ candidate s v = true ∧ project s v = out := by
  unfold step at hit
  split at hit
  · contradiction
  · rename_i notDead
    obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have hv := List.mem_of_find?_eq_some found
    refine ⟨v,hv,?_,List.find?_some found,rfl⟩
    intro nil
    exact notDead (List.any_eq_true.mpr ⟨v,hv,by simp [nil]⟩)

theorem step_exact {s out : Board} (unique : Unique s) (hit : step s = some out) :
    Unique out ∧ (Model out ↔ Model s) := by
  obtain ⟨v,hv,live,pass,rfl⟩ := step_view hit
  cases degree : eligible s v with
  | true =>
    simpa only [project,degree,ite_true] using
      And.intro (retire_unique unique v) (PairCompatibility.retire_exact unique hv degree live)
  | false =>
    have recognize : recognizable s v = true := by simpa [candidate,degree] using pass
    have uniqueRetired : Unique (retire s v) := restrict_unique unique
    simpa only [project,degree,Bool.false_eq_true,ite_false] using
      And.intro uniqueRetired (retire_exact unique hv live recognize)

theorem step_sublist {s out : Board} (hit : step s = some out) :
    out.1.Sublist s.1 ∧ out.2.Sublist s.2 := by
  obtain ⟨v,_,_,_,rfl⟩ := step_view hit
  unfold project
  split
  · exact retire_sublist s v
  · exact restrict_sublist ..

theorem step_decreases {s out : Board} (hit : step s = some out) : out.1.length < s.1.length := by
  obtain ⟨v,hv,_,_,rfl⟩ := step_view hit
  unfold project
  split <;> exact restrict_decreases hv _

theorem close_exact {s : Board} (unique : Unique s) : Model (close s) ↔ Model s :=
  (closeWith_exact step_exact unique).2

theorem close_fixed (s : Board) : step (close s) = none := closeWith_fixed step_decreases s

theorem unknown_core {s : Board} (hit : inspect (close s) = none) :
    (close s).1 ≠ [] ∧ dead (close s) = false ∧
    ∀ v ∈ (close s).1,2 < (neighbors (close s) v).length ∧ recognizable (close s) v = false := by
  have live : dead (close s) = false := Bool.eq_false_iff.mpr (fun h => by simp [inspect,h] at hit)
  have notNil : (close s).1 ≠ [] := fun nil => by simp [inspect,live,nil] at hit
  have fixed := close_fixed s
  simp only [step,live,Bool.false_eq_true,ite_false,Option.map_eq_none_iff] at fixed
  refine ⟨notNil,live,fun v hv => ?_⟩
  have skipped : candidate (close s) v = false := by
    cases h : candidate (close s) v
    · rfl
    · exact ((List.find?_eq_none.mp fixed v hv) h).elim
  have reasons : eligible (close s) v = false ∧ recognizable (close s) v = false := by
    simpa only [candidate,Bool.or_eq_false_iff] using skipped
  exact ⟨Nat.lt_of_not_ge (fun h => by simp [eligible,h] at reasons),reasons.2⟩

theorem from_board_exact {s : Board} {b : Bool} (unique : Unique s)
    (hit : fromBoard s = some b) : b = true ↔ Model s := by
  have core : Unique (PairCompatibility.close s) ∧ (Model (PairCompatibility.close s) ↔ Model s) :=
    closeWith_exact PairCompatibility.step_exact unique
  change (inspect (PairCompatibility.close s)).orElse (fun _ => inspect (close (PairCompatibility.close s))) =
    some b at hit
  cases prior : inspect (PairCompatibility.close s) with
  | some a =>
    have eq : a = b := by simpa only [prior,Option.orElse_some,Option.some.injEq] using hit
    subst a
    exact (inspect_exact prior).trans core.2
  | none =>
    have later : inspect (close (PairCompatibility.close s)) = some b := by
      simpa only [prior,Option.orElse_none] using hit
    exact (inspect_exact later).trans ((close_exact core.1).trans core.2)

theorem decide_domains_exact {o : Oracle} {ds : Domains} {b : Bool}
    (hit : decideDomains o ds = some b) : b = true ↔ Feasible o ds := by
  unfold decideDomains at hit
  split at hit
  · rename_i live
    exact (from_board_exact (prepare_unique o ds) hit).trans (prepare_exact live ds)
  · rename_i notLive
    exact PairCompatibility.decide_domains_exact (by simpa [PairCompatibility.decideDomains,notLive] using hit)

theorem decide_retains {batch : Batch} {b : Bool} (before : PairCompatibility.decide batch = some b) :
    decide batch = some b := by
  let o := build batch.1
  let ds := CompatibilityClosure.close o (batch.2.map fun r => r.2.2)
  change (CompatibilityClosure.inspect o ds).orElse (fun _ => PairCompatibility.decideDomains o ds) = some b at before
  change (CompatibilityClosure.inspect o ds).orElse (fun _ => decideDomains o ds) = some b
  cases prior : CompatibilityClosure.inspect o ds with
  | some a => simpa only [prior,Option.orElse_some] using before
  | none =>
    simp only [prior,Option.orElse_none] at before ⊢
    by_cases live : checkPins o [] = true
    · have known : inspect (PairCompatibility.close (prepare o ds)) = some b := by
        simpa only [PairCompatibility.decideDomains,live,ite_true] using before
      simp only [decideDomains,live,ite_true,fromBoard,known,Option.orElse_some]
    · simpa [decideDomains,live,PairCompatibility.decideDomains] using before

theorem decide_exact {batch : Batch} {b : Bool} (ready : Ready batch)
    (hit : decide batch = some b) : b = true ↔ ∃ a,Entry.Exterior.Model batch a := by
  let o := build batch.1
  let ds := CompatibilityClosure.close o (batch.2.map fun r => r.2.2)
  have cover : Feasible o ds ↔ ∃ a,Entry.Exterior.Model batch a :=
    (CompatibilityClosure.close_exact ..).trans (CompatibilityClosure.domains_model ready)
  change (CompatibilityClosure.inspect o ds).orElse (fun _ => decideDomains o ds) = some b at hit
  cases prior : CompatibilityClosure.inspect o ds with
  | none => exact (decide_domains_exact (by simpa only [prior,Option.orElse_none] using hit)).trans cover
  | some a =>
    have eq : a = b := by simpa only [prior,Option.orElse_some,Option.some.injEq] using hit
    subst a
    exact (CompatibilityClosure.inspect_exact prior).trans cover

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly
