import ResidualPositiveBoundaryNative
import ResidualWideRelativePairCutNative
import ResidualProjectedPinsSharedOracleNative

/-! Eliminate one exclusive observed report by the exterior units its rows require. -/
namespace CanonicalResidual.WideRelativeCompletion.ReportElimination

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open SameScopeTrim (Names)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open Entry.Exterior (Batch Report Ready Model stamp collect collect_spec)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build)

abbrev Edge := Literal Nat × Nat
abbrev SignedEdge := Literal Nat × Literal Nat

def touches (ns : Names) (c : Clause Nat) : Bool := c.any fun l => ns.contains l.1

def leaves (ns : Names) (c : Clause Nat) : Bool := c.any fun l => !ns.contains l.1

def outside (ns : Names) (base : CNF Nat) : CNF Nat := base.filter fun c => !(touches ns c)

def directed (ns : Names) (c : Clause Nat) : Option Edge :=
  match c with
  | [l,r] =>
    if ns.contains l.1 && !ns.contains r.1 && r.2 then some (l,r.1)
    else if ns.contains r.1 && !ns.contains l.1 && l.2 then some (r,l.1)
    else none
  | _ => none

def extract (ns : Names) (base : CNF Nat) : Option (List Edge) :=
  let cross := base.filter fun c => touches ns c && leaves ns c
  let outs := cross.map (directed ns)
  if outs.all Option.isSome then some (outs.filterMap id) else none

def packet (edges : List Edge) (pins : Clause Nat) : Names :=
  (edges.filter fun e => !pins.contains e.1).map Prod.snd

def packets (edges : List Edge) (r : Report) : PositiveBoundary.Packets :=
  r.2.2.map (packet edges)

def signedDirected (ns : Names) (c : Clause Nat) : Option SignedEdge :=
  match c with
  | [l,r] =>
    if ns.contains l.1 && !ns.contains r.1 then some (l,r)
    else if ns.contains r.1 && !ns.contains l.1 then some (r,l)
    else none
  | _ => none

def signedExtract (ns : Names) (base : CNF Nat) : Option (List SignedEdge) :=
  let cross := base.filter fun c => touches ns c && leaves ns c
  let outs := cross.map (signedDirected ns)
  if outs.all Option.isSome then some (outs.filterMap id) else none

def signedPacket (edges : List SignedEdge) (pins : Clause Nat) : Clause Nat :=
  (edges.filter fun e => !pins.contains e.1).map Prod.snd

def signedPackets (edges : List SignedEdge) (r : Report) : List (Clause Nat) :=
  r.2.2.map (signedPacket edges)

def others (batch : Batch) (r : Report) : List Report := batch.2.filter (· != r)

def separated (batch : Batch) (r : Report) : Bool :=
  (others batch r).all fun t => t.1.all fun v => !r.1.contains v

def trim (oracle : Oracle) (r : Report) : Report :=
  let feasible := r.2.1.filter (ProjectedPins.Shared.check oracle)
  (r.1,feasible,r.2.2.filter feasible.contains)

def finish (batch : Batch) (r : Report) (compiled : CNF Nat) : Batch :=
  let base := outside r.1 batch.1 ++ compiled
  let oracle := build base
  (base,(others batch r).map (trim oracle))

def eliminate (batch : Batch) (r : Report) : Option Batch :=
  if separated batch r then
    (extract r.1 batch.1).bind fun edges =>
      (PositiveBoundary.compile (packets edges r)).map (finish batch r)
  else none

def decideRebased (rankCap : Nat) (out : Batch) : Option Bool :=
  (SharedPivot.decide rankCap out).orElse fun _ => PairCut.decide rankCap out

def tryReport (rankCap : Nat) (batch : Batch) (r : Report) : Option Bool :=
  (eliminate batch r).bind (decideRebased rankCap)

def scan (rankCap : Nat) (batch : Batch) : Option Bool :=
  batch.2.findSome? (tryReport rankCap batch)

def decide (rankCap : Nat) (batch : Batch) : Option Bool :=
  (scan rankCap batch).orElse fun _ => PairCut.decide rankCap batch

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide rankCap)

set_option maxHeartbeats 1800000

private def Routed (ns : Names) (c : Clause Nat) (e : Edge) : Prop :=
  e.1.1 ∈ ns ∧ e.2 ∉ ns ∧ (c = [e.1,(e.2,true)] ∨ c = [(e.2,true),e.1])

private theorem directed_exact {ns : Names} {c : Clause Nat} {e : Edge}
    (hit : directed ns c = some e) : Routed ns c e := by
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩
  · contradiction
  · contradiction
  · simp only [directed] at hit
    split at hit
    · rename_i yes
      obtain rfl := Option.some.inj hit
      have ⟨⟨local_,out⟩,bit⟩ := Bool.and_eq_true_iff.mp yes
        |>.imp_left Bool.and_eq_true_iff.mp
      exact ⟨List.contains_iff_mem.mp local_,by simpa using out,Or.inl (congrArg (fun x => [l,x]) (Prod.ext rfl bit))⟩
    · split at hit
      · rename_i yes
        obtain rfl := Option.some.inj hit
        have ⟨⟨local_,out⟩,bit⟩ := Bool.and_eq_true_iff.mp yes
          |>.imp_left Bool.and_eq_true_iff.mp
        exact ⟨List.contains_iff_mem.mp local_,by simpa using out,Or.inr (congrArg (fun x => [x,r]) (Prod.ext rfl bit))⟩
      · contradiction
  · contradiction

private theorem extract_data {ns : Names} {base : CNF Nat} {es : List Edge}
    (hit : extract ns base = some es) :
    let opts := (base.filter fun c => touches ns c && leaves ns c).map (directed ns)
    opts.all Option.isSome = true ∧ es = opts.filterMap id := by
  dsimp only [extract] at hit
  split at hit
  · exact ⟨by assumption,(Option.some.inj hit).symm⟩
  · contradiction

private theorem routed_from {ns : Names} {base : CNF Nat} {es : List Edge}
    (hit : extract ns base = some es) {e : Edge} (used : e ∈ es) :
    ∃ c ∈ base, Routed ns c e := by
  obtain ⟨_,rfl⟩ := extract_data hit
  obtain ⟨o,seen,result⟩ := List.mem_filterMap.mp used
  obtain ⟨c,where_,eq⟩ := List.mem_map.mp seen
  exact ⟨c,(List.mem_filter.mp where_).1,directed_exact (eq.trans result)⟩

private theorem routed_for {ns : Names} {base : CNF Nat} {es : List Edge}
    (hit : extract ns base = some es) {c : Clause Nat} (used : c ∈ base)
    (a : touches ns c = true) (b : leaves ns c = true) : ∃ e ∈ es,Routed ns c e := by
  obtain ⟨all,rfl⟩ := extract_data hit
  have inside : c ∈ base.filter (fun row => touches ns row && leaves ns row) :=
    List.mem_filter.mpr ⟨used,Bool.and_eq_true_iff.mpr ⟨a,b⟩⟩
  have found := List.mem_map_of_mem (f := directed ns) inside
  obtain ⟨e,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ found)
  exact ⟨e,List.mem_filterMap.mpr ⟨_,found,reply⟩,directed_exact reply⟩

private theorem untouched {ns : Names} {c : Clause Nat} (no : touches ns c = false) :
    ∀ l ∈ c,l.1 ∉ ns :=
  fun l hl hm => (List.any_eq_false.mp no l hl) (List.contains_iff_mem.mpr hm)

private theorem no_leaves {ns : Names} {c : Clause Nat} (no : leaves ns c = false) :
    ∀ l ∈ c,l.1 ∈ ns := by
  intro l hl
  have h := List.any_eq_false.mp no l hl
  simpa using h

private theorem stored_literal {ns : Names} {a : Nat → Bool} {l : Literal Nat} (inside : l.1 ∈ ns) :
    l ∈ stamp ns a ↔ a l.1 = l.2 := by
  constructor
  · intro seen
    obtain ⟨v,_,eq⟩ := List.mem_map.mp seen
    have name : v = l.1 := congrArg Prod.fst eq
    subst v
    exact congrArg Prod.snd eq
  · intro bit
    exact List.mem_map.mpr ⟨l.1,inside,Prod.ext rfl bit⟩

private theorem clause_agrees (c : Clause Nat) (a b : Nat → Bool)
    (same : ∀ l ∈ c,a l.1 = b l.1) : c.eval a = c.eval b :=
  Clause.eval_congr same

private def SignedRouted (ns : Names) (c : Clause Nat) (e : SignedEdge) : Prop :=
  e.1.1 ∈ ns ∧ e.2.1 ∉ ns ∧ (c = [e.1,e.2] ∨ c = [e.2,e.1])

private theorem project_routes {batch : Batch} {r : Report} {edges : List SignedEdge}
    (ready : Ready batch) (seen : r ∈ batch.2)
    (routedFrom : ∀ e ∈ edges, ∃ c ∈ batch.1,SignedRouted r.1 c e)
    (routedFor : ∀ c ∈ batch.1, touches r.1 c = true → leaves r.1 c = true →
      ∃ e ∈ edges,SignedRouted r.1 c e) (a : Nat → Bool) :
    (outside r.1 batch.1).eval a = true ∧ (∃ p ∈ signedPackets edges r,BoundaryStates.Fits a p) ↔
      ∃ b : Nat → Bool, batch.1.eval b = true ∧ stamp r.1 b ∈ r.2.2 ∧
        ∀ v ∉ r.1,b v = a v := by
  constructor
  · rintro ⟨off,packs⟩
    obtain ⟨p,hp,demands⟩ := packs
    obtain ⟨pins,accepted,rfl⟩ := List.mem_map.mp hp
    have feasible := (ready.2 r seen).2 accepted
    obtain ⟨w,oldBase,rfl⟩ := (ProjectedPins.projection_exact ready.1 _ _).mp ((ready.2 r seen).1 _ |>.mp feasible)
    let b (v : Nat) := if v ∈ r.1 then w v else a v
    have stampEq : stamp r.1 b = stamp r.1 w :=
      List.map_congr_left fun v hv => congrArg (v,·) (ite_eq_left hv)
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,stampEq.symm ▸ accepted,fun v hv => ite_eq_right hv⟩
    intro c hc
    cases h : touches r.1 c
    · have kept : c ∈ outside r.1 batch.1 := List.mem_filter.mpr ⟨hc,by simp [h]⟩
      exact (clause_agrees c b a (fun l hl => ite_eq_right (untouched h l hl))).trans
        ((CNF.eval_eq_true_iff ..).mp off c kept)
    · cases k : leaves r.1 c
      · exact (clause_agrees c b w (fun l hl => ite_eq_left (no_leaves k l hl))).trans
          ((CNF.eval_eq_true_iff ..).mp oldBase c hc)
      · obtain ⟨e,inEdges,routed⟩ := routedFor c hc h k
        have clauseHas : e.1 ∈ c ∧ e.2 ∈ c := by
          rcases routed.2.2 with rfl | rfl <;> simp
        by_cases sat : w e.1.1 = e.1.2
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨e.1,clauseHas.1,(ite_eq_left routed.1).trans sat⟩
        · have missing : !((stamp r.1 w).contains e.1) = true := by
            simp only [Bool.not_eq_true',Bool.eq_false_iff]
            exact fun h => sat ((stored_literal routed.1).mp (List.contains_iff_mem.mp h))
          have required : e.2 ∈ signedPacket edges (stamp r.1 w) :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨inEdges,missing⟩)
          exact (Clause.eval_eq_true_iff ..).mpr
            ⟨e.2,clauseHas.2,(ite_eq_right routed.2.1).trans (demands _ required)⟩
  · rintro ⟨b,model,accepted,same⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c hc
      obtain ⟨old,no⟩ := List.mem_filter.mp hc
      have h : touches r.1 c = false := by simpa using no
      exact (clause_agrees c a b (fun l hl => (same _ (untouched h l hl)).symm)).trans
        ((CNF.eval_eq_true_iff ..).mp model c old)
    · refine ⟨_,List.mem_map_of_mem accepted,?_⟩
      intro v hv
      obtain ⟨e,used,rfl⟩ := List.mem_map.mp hv
      obtain ⟨inEdges,missing⟩ := List.mem_filter.mp used
      obtain ⟨c,hc,routed⟩ := routedFrom e inEdges
      have absent : e.1 ∉ stamp r.1 b := by simpa using missing
      have bad : b e.1.1 ≠ e.1.2 := fun yes => absent ((stored_literal routed.1).mpr yes)
      have one := (CNF.eval_eq_true_iff ..).mp model c hc
      have witness : b e.2.1 = e.2.2 := by
        rcases routed.2.2 with rfl | rfl <;>
          simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,bad] using one
      exact (same _ routed.2.1).symm.trans witness

private def positiveEdge (e : Edge) : SignedEdge := (e.1,(e.2,true))

private theorem positive_packet (edges : List Edge) (pins : Clause Nat) :
    signedPacket (edges.map positiveEdge) pins = (packet edges pins).map (·,true) := by
  simp only [signedPacket,packet,List.filter_map,List.map_map,Function.comp_def,positiveEdge]

theorem projected_packets_exact {batch : Batch} {r : Report} {edges : List Edge}
    (ready : Ready batch) (seen : r ∈ batch.2)
    (found : extract r.1 batch.1 = some edges) (a : Nat → Bool) :
    (outside r.1 batch.1).eval a = true ∧ PositiveBoundary.Holds (packets edges r) a ↔
      ∃ b : Nat → Bool, batch.1.eval b = true ∧ stamp r.1 b ∈ r.2.2 ∧
        ∀ v ∉ r.1,b v = a v := by
  have from_ (e : SignedEdge) (used : e ∈ edges.map positiveEdge) :
      ∃ c ∈ batch.1,SignedRouted r.1 c e := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp used
    exact routed_from found hu
  have for_ (c : Clause Nat) (used : c ∈ batch.1) (on : touches r.1 c = true) (off : leaves r.1 c = true) :
      ∃ e ∈ edges.map positiveEdge,SignedRouted r.1 c e := by
    obtain ⟨e,inside,routed⟩ := routed_for found used on off
    exact ⟨positiveEdge e,List.mem_map_of_mem inside,routed⟩
  have cover :
      PositiveBoundary.Holds (packets edges r) a ↔
        ∃ p ∈ signedPackets (edges.map positiveEdge) r,BoundaryStates.Fits a p := by
    constructor
    · rintro ⟨p,used,fits⟩
      obtain ⟨row,inside,rfl⟩ := List.mem_map.mp used
      refine ⟨_,List.mem_map_of_mem inside,?_⟩
      rw [positive_packet]
      intro l hl
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact fits v hv
    · rintro ⟨p,used,fits⟩
      obtain ⟨row,inside,rfl⟩ := List.mem_map.mp used
      refine ⟨_,List.mem_map_of_mem inside,fun v hv => ?_⟩
      exact fits (v,true) (by rw [positive_packet]; exact List.mem_map_of_mem hv)
  exact (and_congr_right (fun _ => cover)).trans (project_routes ready seen from_ for_ a)

private theorem signed_directed_exact {ns : Names} {c : Clause Nat} {e : SignedEdge}
    (hit : signedDirected ns c = some e) : SignedRouted ns c e := by
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩
  · contradiction
  · contradiction
  · simp only [signedDirected] at hit
    split at hit
    · rename_i test
      obtain rfl := Option.some.inj hit
      obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp test
      exact ⟨List.contains_iff_mem.mp on,by simpa using off,Or.inl rfl⟩
    · split at hit
      · rename_i test
        obtain rfl := Option.some.inj hit
        obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp test
        exact ⟨List.contains_iff_mem.mp on,by simpa using off,Or.inr rfl⟩
      · contradiction
  · contradiction

private theorem signed_extract_data {ns : Names} {base : CNF Nat} {es : List SignedEdge}
    (hit : signedExtract ns base = some es) :
    let opts := (base.filter fun c => touches ns c && leaves ns c).map (signedDirected ns)
    opts.all Option.isSome = true ∧ es = opts.filterMap id := by
  dsimp only [signedExtract] at hit
  split at hit
  · exact ⟨by assumption,(Option.some.inj hit).symm⟩
  · contradiction

theorem projected_signed_exact {batch : Batch} {r : Report} {es : List SignedEdge}
    (ready : Ready batch) (seen : r ∈ batch.2)
    (found : signedExtract r.1 batch.1 = some es) (a : Nat → Bool) :
    (outside r.1 batch.1).eval a = true ∧ (∃ p ∈ signedPackets es r,BoundaryStates.Fits a p) ↔
      ∃ b : Nat → Bool, batch.1.eval b = true ∧ stamp r.1 b ∈ r.2.2 ∧
        ∀ v ∉ r.1,b v = a v := by
  apply project_routes ready seen ?_ ?_ a
  · intro e used
    obtain ⟨_,rfl⟩ := signed_extract_data found
    obtain ⟨o,seen,result⟩ := List.mem_filterMap.mp used
    obtain ⟨c,where_,eq⟩ := List.mem_map.mp seen
    exact ⟨c,(List.mem_filter.mp where_).1,signed_directed_exact (eq.trans result)⟩
  · intro c used on off
    obtain ⟨all,rfl⟩ := signed_extract_data found
    have inside : c ∈ batch.1.filter (fun row => touches r.1 row && leaves r.1 row) :=
      List.mem_filter.mpr ⟨used,Bool.and_eq_true_iff.mpr ⟨on,off⟩⟩
    have name := List.mem_map_of_mem (f := signedDirected r.1) inside
    obtain ⟨e,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ name)
    exact ⟨e,List.mem_filterMap.mpr ⟨_,name,reply⟩,signed_directed_exact reply⟩

theorem projected_exact {batch : Batch} {r : Report} {edges : List Edge} {g : CNF Nat}
    (ready : Ready batch) (seen : r ∈ batch.2)
    (found : extract r.1 batch.1 = some edges)
    (comp : PositiveBoundary.compile (packets edges r) = some g) (a : Nat → Bool) :
    (outside r.1 batch.1 ++ g).eval a = true ↔
      ∃ b : Nat → Bool, batch.1.eval b = true ∧ stamp r.1 b ∈ r.2.2 ∧
        ∀ v ∉ r.1,b v = a v := by
  simpa only [CNF.eval_append,Bool.and_eq_true,(PositiveBoundary.compile_exact comp).2.2]
    using (projected_packets_exact ready seen found a :
      _ ↔ ∃ b : Nat → Bool, batch.1.eval b = true ∧ stamp r.1 b ∈ r.2.2 ∧
        ∀ v ∉ r.1,b v = a v)

theorem rebase_ready {old base : CNF Nat} {r : Report} (thin : ProjectedPins.Binary old)
    (short : ProjectedPins.Binary base)
    (table : ∀ p,p ∈ r.2.1 ↔ p ∈ ProjectedPins.projection old r.1)
    (moves : ∀ a,base.eval a = true → ∃ b,old.eval b = true ∧ stamp r.1 b = stamp r.1 a) :
    (∀ pins,pins ∈ (trim (build base) r).2.1 ↔ pins ∈ ProjectedPins.projection base r.1) ∧
      (trim (build base) r).2.2 ⊆ (trim (build base) r).2.1 := by
  refine ⟨fun p => ?_,fun p hp => List.contains_iff_mem.mp (List.mem_filter.mp hp).2⟩
  change p ∈ r.2.1.filter (ProjectedPins.Shared.check (build base)) ↔ p ∈ ProjectedPins.projection base r.1
  rw [List.mem_filter,ProjectedPins.Shared.pairwise_extend short,
    ProjectedPins.projection_exact short,ProjectedPins.viable_exact short]
  constructor
  · rintro ⟨old,⟨a,model,uses⟩⟩
    obtain ⟨b,_,rfl⟩ := (ProjectedPins.projection_exact thin _ _).mp ((table _).mp old)
    refine ⟨a,model,?_⟩
    exact List.map_congr_left (fun v hv => congrArg (v,·) (uses (v,b v) (List.mem_map_of_mem hv)).symm)
  · rintro ⟨a,model,rfl⟩
    obtain ⟨b,old,same⟩ := moves a model
    refine ⟨(table _).mpr ((ProjectedPins.projection_exact thin _ _).mpr ⟨b,old,same.symm⟩),
      a,model,?_⟩
    intro l used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    rfl

private theorem rebase_positive {base : CNF Nat} {r : Report} (thin : ProjectedPins.Binary base)
    (table : ∀ pins,pins ∈ (trim (build base) r).2.1 ↔ pins ∈ ProjectedPins.projection base r.1)
    {a : Nat → Bool} (model : base.eval a = true) :
    stamp r.1 a ∈ (trim (build base) r).2.2 ↔ stamp r.1 a ∈ r.2.2 := by
  change stamp r.1 a ∈ r.2.2.filter ((trim (build base) r).2.1.contains) ↔ _
  rw [List.mem_filter,List.contains_iff_mem,table]
  have fits := (ProjectedPins.projection_exact thin r.1 (stamp r.1 a)).mpr ⟨a,model,rfl⟩
  exact and_iff_left fits

private theorem eliminate_data {batch out : Batch} {r : Report} (hit : eliminate batch r = some out) :
    separated batch r = true ∧ ∃ edges g,extract r.1 batch.1 = some edges ∧
      PositiveBoundary.compile (packets edges r) = some g ∧
      out = finish batch r g := by
  unfold eliminate at hit
  split at hit
  · rename_i safe
    obtain ⟨es,wrote,after⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨g,derived,eq⟩ := Option.map_eq_some_iff.mp after
    exact ⟨safe,es,g,wrote,derived,eq.symm⟩
  · contradiction

theorem finish_with_projection {batch : Batch} {r : Report} {g : CNF Nat}
    (ready : Ready batch) (seen : r ∈ batch.2) (safe : separated batch r = true)
    (width : ProjectedPins.Binary g)
    (lifts : ∀ a,(outside r.1 batch.1 ++ g).eval a = true ↔
      ∃ b : Nat → Bool, batch.1.eval b = true ∧ stamp r.1 b ∈ r.2.2 ∧
        ∀ v ∉ r.1,b v = a v) :
    Ready (finish batch r g) ∧ ∀ a : Nat → Bool,Model (finish batch r g) a ↔
      ∃ b : Nat → Bool,Model batch b ∧ ∀ v ∉ r.1,b v = a v := by
  let base := outside r.1 batch.1 ++ g
  have thin : ProjectedPins.Binary base := by
    intro c used
    rcases List.mem_append.mp used with old | new_
    · exact ready.1 c (List.mem_filter.mp old).1
    · exact width c new_
  have off {t : Report} (used : t ∈ others batch r) : ∀ v ∈ t.1,v ∉ r.1 := by
    intro v hv
    have safe := List.all_eq_true.mp (List.all_eq_true.mp safe t used) v hv
    simpa using safe
  have preserved {t : Report} (used : t ∈ others batch r) :
      (∀ p,p ∈ (trim (build base) t).2.1 ↔ p ∈ ProjectedPins.projection base t.1) ∧
      (trim (build base) t).2.2 ⊆ (trim (build base) t).2.1 := by
    apply rebase_ready ready.1 thin (ready.2 t (List.mem_filter.mp used).1).1
    intro a model
    obtain ⟨b,old,_,same⟩ := (lifts a).mp model
    exact ⟨b,old,List.map_congr_left fun v hv => congrArg (v,·) (same v (off used v hv))⟩
  refine ⟨⟨thin,?_⟩,?_⟩
  · intro t ht
    obtain ⟨w,used,rfl⟩ := List.mem_map.mp ht
    exact preserved used
  · intro a
    constructor
    · rintro ⟨new_,reports⟩
      obtain ⟨b,old,selected,same⟩ := (lifts a).mp new_
      refine ⟨b,⟨old,?_⟩,same⟩
      intro t ht
      by_cases focus : t = r
      · simpa [focus] using selected
      · have ht' : t ∈ others batch r := List.mem_filter.mpr ⟨ht,by simpa using focus⟩
        have stampSame : stamp t.1 b = stamp t.1 a :=
          List.map_congr_left fun v hv => congrArg (v,·) (same v (off ht' v hv))
        rw [stampSame]
        apply (rebase_positive thin (preserved ht').1 new_).mp
        exact reports _ (List.mem_map_of_mem ht')
    · rintro ⟨b,model,same⟩
      have new_ : base.eval a = true := (lifts a).mpr ⟨b,model.1,model.2 r seen,same⟩
      refine ⟨new_,?_⟩
      intro t ht
      obtain ⟨w,used,rfl⟩ := List.mem_map.mp ht
      apply (rebase_positive thin (preserved used).1 new_).mpr
      have stampSame : stamp w.1 b = stamp w.1 a :=
        List.map_congr_left fun v hv => congrArg (v,·) (same v (off used v hv))
      exact stampSame ▸ model.2 w (List.mem_filter.mp used).1

theorem finish_exact {batch : Batch} {r : Report} {es : List Edge} {g : CNF Nat}
    (ready : Ready batch) (seen : r ∈ batch.2) (safe : separated batch r = true)
    (ex : extract r.1 batch.1 = some es) (width : ProjectedPins.Binary g)
    (compiled : ∀ a, (outside r.1 batch.1).eval a = true →
      (g.eval a = true ↔ PositiveBoundary.Holds (packets es r) a)) :
    Ready (finish batch r g) ∧ ∀ a : Nat → Bool,Model (finish batch r g) a ↔
      ∃ b : Nat → Bool,Model batch b ∧ ∀ v ∉ r.1,b v = a v := by
  apply finish_with_projection ready seen safe width
  intro a
  rw [CNF.eval_append,Bool.and_eq_true]
  exact (and_congr_right (compiled a)).trans (projected_packets_exact ready seen ex a)

theorem eliminate_exact {batch out : Batch} {r : Report}
    (ready : Ready batch) (seen : r ∈ batch.2) (hit : eliminate batch r = some out) :
    Ready out ∧ ∀ a : Nat → Bool,Model out a ↔
      ∃ b : Nat → Bool,Model batch b ∧ ∀ v ∉ r.1,b v = a v := by
  obtain ⟨safe,es,g,ex,compiled,rfl⟩ := eliminate_data hit
  obtain ⟨width,_,exactOn⟩ := PositiveBoundary.compile_exact compiled
  exact finish_exact ready seen safe ex width (fun a _ => exactOn a)

theorem decide_rebased_exact {out : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready out) (reply : decideRebased rankCap out = some b) :
    b = true ↔ ∃ a,Model out a := by
  cases direct : SharedPivot.decide rankCap out with
  | none => exact PairCut.decide_exact ready (by simpa [decideRebased,direct] using reply)
  | some e =>
    have result : SharedPivot.decide rankCap out = some b := by
      simpa [decideRebased,direct] using reply
    exact SharedPivot.decide_exact ready result

theorem transport_exact {batch out : Batch} {ns : Names} {rankCap : Nat} {b : Bool}
    (next : Ready out) (projection : ∀ a : Nat → Bool,Model out a ↔
      ∃ c : Nat → Bool,Model batch c ∧ ∀ v ∉ ns,c v = a v)
    (reply : decideRebased rankCap out = some b) : b = true ↔ ∃ a,Model batch a := by
  refine (decide_rebased_exact next reply).trans ?_
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,orig,_⟩ := (projection a).mp good
    exact ⟨b,orig⟩
  · rintro ⟨a,good⟩
    exact ⟨a,(projection a).mpr ⟨a,good,fun _ _ => rfl⟩⟩

theorem try_report_exact {batch : Batch} {r : Report} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (seen : r ∈ batch.2) (hit : tryReport rankCap batch r = some b) :
    b = true ↔ ∃ a,Model batch a := by
  obtain ⟨out,replaced,reply⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨next,projection⟩ := eliminate_exact ready seen replaced
  exact transport_exact next projection reply

theorem scan_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : scan rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  obtain ⟨r,seen,reply⟩ := List.exists_of_findSome?_eq_some hit
  exact try_report_exact ready seen reply

theorem decide_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : decide rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  cases early : scan rankCap batch with
  | none => exact PairCut.decide_exact ready (by simpa only [decide,early,Option.orElse_none] using hit)
  | some r =>
    have eq : r = b := by simpa only [decide,early,Option.orElse_some,Option.some.injEq] using hit
    subst r
    exact scan_exact ready early

theorem decide_preserves {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (before : PairCut.decide rankCap batch = some b) :
    decide rankCap batch = some b := by
  cases early : scan rankCap batch with
  | none => simpa only [decide,early,Option.orElse_none] using before
  | some r =>
    have eq := Bool.eq_iff_iff.mpr ((scan_exact ready early).trans (PairCut.decide_exact ready before).symm)
    simp only [decide,early,Option.orElse_some,eq]

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,seen,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ready,models⟩ := collect_spec seen
  exact (decide_exact ready result).trans models

theorem preserves {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (before : PairCut.attempt rankCap phaseCap s = some b) :
    attempt rankCap phaseCap s = some b := by
  obtain ⟨batch,seen,result⟩ := Option.bind_eq_some_iff.mp before
  exact Option.bind_eq_some_iff.mpr ⟨batch,seen,decide_preserves (collect_spec seen).1 result⟩

end CanonicalResidual.WideRelativeCompletion.ReportElimination
