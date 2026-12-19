import ResidualSeedAutarkyCompactSymbolicBoundaryPacket

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open GuardedRegions (collectAll collected)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (check_model)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 23500
set_option maxHeartbeats 7200000

abbrev Entry := Nat × CNF Nat
abbrev Region := CNF Nat × List Entry
abbrev Route := Names × CNF Nat × List Entry

def observe (f : CNF Nat) (p : Names) (v : Nat) : Option Entry :=
  (packet ([(v,true)] :: f) p).map fun g => (v,g)

def region (q : Query) (s : Names) : Option Region :=
  let f := localRows q.1 s
  (packet f q.2).bind fun base =>
    (collectAll (s.map (observe f q.2))).map fun queries => (base,queries)

def assembled (q : Query) (rs : List Region) : Route :=
  (q.2,guard q ++ rs.flatMap Prod.fst,rs.flatMap Prod.snd)

def compile (q : Query) : Option Route :=
  if (guard q).all (fun r => decide (r.length ≤ 2)) then
    (collectAll ((regions q).map (region q))).map (assembled q)
  else none

def extra (plan : Route) (v : Nat) : CNF Nat :=
  match plan.2.2.find? (fun e => e.1 == v) with
  | some e => e.2
  | none => if plan.1.contains v then [[(v,true)]] else []

def formula (plan : Route) (v : Nat) : CNF Nat := plan.2.1 ++ extra plan v

def reach (plan : Route) (v : Nat) : Bool :=
  ProjectedPins.Shared.check (GuardImplicationTable.build (formula plan v)) []

private theorem region_installed {q : Query} {rs : List Region}
    (all : collectAll ((regions q).map (region q)) = some rs) (s : Names) (hs : s ∈ regions q) :
    ∃ b ∈ rs,region q s = some b := by
  have seen := (collected all).1 _ (List.mem_map_of_mem hs)
  cases h : region q s with
  | none => simp [h] at seen
  | some b => exact ⟨b,(collected all).2 b |>.mpr (List.mem_map.mpr ⟨s,hs,h⟩),rfl⟩

private theorem region_located {q : Query} {rs : List Region}
    (all : collectAll ((regions q).map (region q)) = some rs) (b : Region) (found : b ∈ rs) :
    ∃ s ∈ regions q,region q s = some b :=
  List.mem_map.mp ((collected all).2 b |>.mp found)

theorem piece_exact {q : Query} {s : Names} {b : Region} (h : region q s = some b) :
    packet (localRows q.1 s) q.2 = some b.1 ∧
      collectAll (s.map (observe (localRows q.1 s) q.2)) = some b.2 := by
  obtain ⟨base,chosen,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨items,found,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨chosen,found⟩

theorem entry_exact {q : Query} {s : Names} {b : Region} (h : region q s = some b)
    {e : Entry} (used : e ∈ b.2) :
    e.1 ∈ s ∧ packet ([(e.1,true)] :: localRows q.1 s) q.2 = some e.2 := by
  obtain ⟨v,hv,ok⟩ := List.mem_map.mp ((collected (piece_exact h).2).2 e |>.mp used)
  obtain ⟨g,got,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨hv,got⟩

theorem entry_installed {q : Query} {s : Names} {b : Region} (h : region q s = some b)
    {v : Nat} (present : v ∈ s) :
    ∃ e ∈ b.2, e.1 = v := by
  have installed := (collected (piece_exact h).2).1 _ (List.mem_map_of_mem present)
  cases ask : observe (localRows q.1 s) q.2 v with
  | none => simp [ask] at installed
  | some e =>
    have inside := (collected (piece_exact h).2).2 e |>.mpr (List.mem_map.mpr ⟨v,present,ask⟩)
    obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp ask
    exact ⟨(v,g),inside,rfl⟩

private theorem unpack {q : Query} {plan : Route} (ready : compile q = some plan) :
    ∃ rs : List Region,collectAll ((regions q).map (region q)) = some rs ∧
      plan = assembled q rs ∧ ∀ r ∈ guard q,r.length ≤ 2 := by
  unfold compile at ready
  split at ready
  · rename_i narrow
    obtain ⟨rs,built,rfl⟩ := Option.map_eq_some_iff.mp ready
    exact ⟨rs,built,rfl,fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr)⟩
  · contradiction

theorem compiled_binary {q : Query} {plan : Route} (ready : compile q = some plan) (v : Nat) :
    ∀ r ∈ formula plan v,r.length ≤ 2 := by
  obtain ⟨rs,packed,rfl,guardWidth⟩ := unpack ready
  intro r hr
  simp only [formula,assembled,List.mem_append] at hr
  rcases hr with (base | other) | asked
  · exact guardWidth r base
  · obtain ⟨b,hb,known⟩ := List.mem_flatMap.mp other
    obtain ⟨s,_,ok⟩ := region_located packed b hb
    exact (packet_exact (piece_exact ok).1).1 r known
  · unfold extra at asked
    cases h : (rs.flatMap Prod.snd).find? (fun e => e.1 == v) with
    | none =>
      simp only [h] at asked
      split at asked
      · obtain rfl := List.mem_singleton.mp asked
        change 1 ≤ 2
        decide
      · contradiction
    | some e =>
      have used := List.mem_of_find?_eq_some h
      obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp used
      obtain ⟨s,_,ok⟩ := region_located packed b hb
      exact (packet_exact (entry_exact ok he).2).1 r (by simpa only [h] using asked)

theorem formula_exact {q : Query} {plan : Route} (ready : compile q = some plan) (v : Nat) :
    (formula plan v).Satisfiable ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  obtain ⟨rs,packed,rfl,_⟩ := unpack ready
  have base (a : Nat → Bool) :
      (assembled q rs).2.1.eval a = true ↔ (guard q).eval a = true ∧
        ∀ s ∈ regions q,∃ b : Nat → Bool,Fits (localRows q.1 s) q.2 a b := by
    simp only [assembled,CNF.eval_append,Bool.and_eq_true]
    apply and_congr_right
    intro _
    constructor
    · intro model s hs
      obtain ⟨b,hb,ok⟩ := region_installed packed s hs
      have fitted := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r (List.mem_flatMap.mpr ⟨b,hb,hr⟩)
      exact (packet_exact (piece_exact ok).1).2 a |>.mp fitted
    · intro localModels
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨b,hb,on⟩ := List.mem_flatMap.mp hr
      obtain ⟨s,hs,ok⟩ := region_located packed b hb
      exact (CNF.eval_eq_true_iff ..).mp
        ((packet_exact (piece_exact ok).1).2 a |>.mpr (localModels s hs)) r on
  have fit (a : Nat → Bool) :
      (formula (assembled q rs) v).eval a = true ↔
        (guard q).eval a = true ∧ (v ∈ q.2 → a v = true) ∧
          ∀ s ∈ regions q,∃ b : Nat → Bool,Fits (localRows q.1 s) q.2 a b ∧ (v ∈ s → b v = true) := by
    rw [formula,CNF.eval_append,Bool.and_eq_true,base a]
    cases chosen : (rs.flatMap Prod.snd).find? (fun e => e.1 == v) with
    | none =>
      have off (s : Names) (hs : s ∈ regions q) : v ∉ s := by
        intro present
        obtain ⟨b,hb,ok⟩ := region_installed packed s hs
        obtain ⟨e,he,name⟩ := entry_installed ok present
        exact List.find?_eq_none.mp chosen e (List.mem_flatMap.mpr ⟨b,hb,he⟩) (by simp [name])
      have unit : (extra (assembled q rs) v).eval a = true ↔ (v ∈ q.2 → a v = true) := by
        by_cases on : v ∈ q.2 <;>
          simp [extra,assembled,chosen,on,CNF.eval_cons,Clause.eval_cons,Literal.eval]
      rw [unit]
      constructor
      · rintro ⟨⟨guardOK,all⟩,bound⟩
        refine ⟨guardOK,bound,?_⟩
        intro s hs
        obtain ⟨m,fit⟩ := all s hs
        exact ⟨m,fit,fun h => (off s hs h).elim⟩
      · rintro ⟨guardOK,bound,all⟩
        exact ⟨⟨guardOK,fun s hs => let ⟨m,fit,_⟩ := all s hs; ⟨m,fit⟩⟩,bound⟩
    | some e =>
      have equal : e.1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : Entry => p.1 == v) chosen)
      obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some chosen)
      obtain ⟨s,hs,ok⟩ := region_located packed b hb
      obtain ⟨owned,compiled⟩ := entry_exact ok used
      have here : v ∈ s := equal ▸ owned
      have apart : v ∉ q.2 := excludes hs here
      have packetRead : (extra (assembled q rs) v).eval a = true ↔
          ∃ m : Nat → Bool,Fits (localRows q.1 s) q.2 a m ∧ m v = true := by
        simpa only [extra,assembled,chosen,equal] using observed_packet_exact compiled a
      simp only [packetRead,apart,false_implies,true_and]
      constructor
      · rintro ⟨⟨guardOK,all⟩,⟨m,model,on⟩⟩
        refine ⟨guardOK,?_⟩
        intro other hOther
        by_cases present : v ∈ other
        · obtain rfl := agree hOther hs present here
          exact ⟨m,model,fun _ => on⟩
        · obtain ⟨a',agrees⟩ := all other hOther
          exact ⟨a',agrees,fun no => (present no).elim⟩
      · rintro ⟨guardOK,all⟩
        refine ⟨⟨guardOK,?_⟩,?_⟩
        · intro other seen
          obtain ⟨m,model,_⟩ := all other seen
          exact ⟨m,model⟩
        · obtain ⟨m,model,on⟩ := all s hs
          exact ⟨m,model,on here⟩
  constructor
  · rintro ⟨mode,answer⟩
    have semantic := (fit mode).mp answer
    obtain ⟨a,model,on⟩ := (observed_iff q mode [v] (fun _ => true)).mpr
      (by simpa only [List.mem_singleton,forall_eq] using semantic)
    exact ⟨a,model.1,on v List.mem_cons_self⟩
  · rintro ⟨a,model,on⟩
    have semantic := (observed_iff q a [v] (fun _ => true)).mp
      ⟨a,⟨model,fun _ _ => rfl⟩,by simpa only [List.mem_singleton,forall_eq] using on⟩
    exact ⟨a,(fit a).mpr (by simpa only [List.mem_singleton,forall_eq] using semantic)⟩

theorem compile_exact {q : Query} {plan : Route} (ready : compile q = some plan) (v : Nat) :
    reach plan v = true ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  unfold reach
  rw [check_model (compiled_binary ready v) []]
  simpa only [CNF.Satisfiable,List.not_mem_nil,false_implies,implies_true,and_true] using formula_exact ready v

def repeated (f : CNF Nat) : Names :=
  let wide := f.filter fun r => r.length == 3
  let occurs (v : Nat) (b : Bool) := 2 ≤ (wide.filter fun r => r.contains (v,b)).length
  f.distinctVars.filter fun v => occurs v false || occurs v true

def attempt (f : CNF Nat) : Option Route := compile (f,repeated f)

theorem attempt_exact {f : CNF Nat} {plan : Route} (ready : attempt f = some plan) (v : Nat) :
    reach plan v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true :=
  compile_exact ready v

#print axioms compiled_binary
#print axioms formula_exact
#print axioms compile_exact
#print axioms attempt_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic
