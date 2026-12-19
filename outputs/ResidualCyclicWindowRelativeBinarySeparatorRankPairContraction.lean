import ResidualCyclicWindowRelativeBinarySeparatorRankSaturationNative
import ResidualContextGroundSeparatorPairNative

/-! Eliminate decided mixed regions at a two-name separator. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.PairContraction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names bits bits_complete localRows outsideRows mem_local)
open BinaryTorsoPath.TwoCut (Bits Pins Profile tabulate valueAt value_tabulate withBits)
open BinaryTorsoPath.Mixed (orElse_sound)
open TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair
  (deny deny_exact orderedPairs)
local notation "emitDeny" => Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.emit
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold localState rowSupport)

set_option maxRecDepth 13500
set_option maxHeartbeats 2800000

abbrev PairQuery := State × Pins
abbrev Group := Names × Profile
abbrev Plan := PairQuery × List Group

def regionQuery (q : PairQuery) : BinaryTorsoPath.TwoCut.Query := (scaffold q.1,q.2)

def onPins (p : Pins) (v : Nat) : Prop := v = p.1 ∨ v = p.2

def pinned (q : PairQuery) (b : Bits) : State := (q.1.1,withBits (q.1.2,q.2) b)

def Admits (q : PairQuery) (b : Bits) : Prop :=
  ∃ a,Model q.1 a ∧ a q.2.1 = b.1 ∧ a q.2.2 = b.2

theorem pinned_exact (q : PairQuery) (b : Bits) : Satisfiable (pinned q b) ↔ Admits q b := by
  simp only [pinned,withBits,Admits,Model,Satisfiable,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,
    Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff]
  exact exists_congr fun _ => by tauto

def profile (cap : Nat) (q : PairQuery) : Profile :=
  tabulate (fun b => AffineRelativeBasis.solveRank cap (pinned q b))

theorem profile_exact {cap : Nat} {q : PairQuery} {b : Bits} {answer : Bool}
    (out : valueAt b (profile cap q) = some answer) : answer = true ↔ Admits q b := by
  rw [profile,value_tabulate] at out
  exact (AffineRelativeBasis.solveRank_exact out).trans (pinned_exact q b)

def pack (ns : Names) (p : Profile) : Option Group :=
  if bits.all (fun b => (valueAt b p).isSome) then some (ns,p) else none

def selected (cap : Nat) (q : PairQuery) : List Group :=
  (BinaryTorsoPath.TwoCut.regions (regionQuery q)).filterMap
    fun ns => pack ns (profile cap (localState q.1 ns,q.2))

def Valid (q : PairQuery) (gs : List Group) : Prop :=
  ∀ g ∈ gs,g.1 ∈ BinaryTorsoPath.TwoCut.regions (regionQuery q) ∧
    ∀ b, ∃ answer, valueAt b g.2 = some answer ∧ (answer = true ↔ Admits (localState q.1 g.1,q.2) b)

theorem selected_valid (cap : Nat) (q : PairQuery) : Valid q (selected cap q) := by
  intro g used
  obtain ⟨ns,listed,hit⟩ := List.mem_filterMap.mp used
  let p := profile cap (localState q.1 ns,q.2)
  change pack ns p = some g at hit
  by_cases all : bits.all (fun b => (valueAt b p).isSome) = true
  · have same : (ns,p) = g := by simpa [pack,all] using hit
    subst g
    refine ⟨listed,?_⟩
    intro b
    have cell := List.all_eq_true.mp all b (bits_complete b.1 b.2)
    obtain ⟨answer,reply⟩ := Option.isSome_iff_exists.mp cell
    exact ⟨answer,reply,profile_exact reply⟩
  · simp [pack,all] at hit

def erased (gs : List Group) : Names := (gs.map Prod.fst).flatten

def combined (gs : List Group) : Profile :=
  tabulate (fun b => some (gs.all (fun g => valueAt b g.2 == some true)))

def message (p : Pins) (gs : List Group) : CNF Nat := emitDeny p (combined gs)

def replace (p : Plan) : State :=
  (restAffine p.1.1 (erased p.2),message p.1.2 p.2 ++ outsideRows p.1.1.2 (erased p.2))

def contract (cap : Nat) (q : PairQuery) : State := replace (q,selected cap q)

private theorem emit_exact (p : Pins) (r : Profile) (a : Nat → Bool) :
    (emitDeny p r).eval a = true ↔ valueAt (a p.1,a p.2) r ≠ some false := by
  constructor
  · intro sat rejected
    let b : Bits := (a p.1,a p.2)
    have used : deny p b ∈ emitDeny p r :=
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨bits_complete b.1 b.2,beq_iff_eq.mpr rejected⟩,rfl⟩
    exact (deny_exact ..).mp ((CNF.eval_eq_true_iff ..).mp sat _ used) ⟨rfl,rfl⟩
  · intro okay
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row used
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp used
    have rejected := beq_iff_eq.mp (List.mem_filter.mp h).2
    refine (deny_exact ..).mpr fun ⟨l,r⟩ => okay ?_
    have same : (a p.1,a p.2) = b := Prod.ext l r
    exact same.symm ▸ rejected

theorem message_exact (p : Pins) (gs : List Group) (a : Nat → Bool) :
    (message p gs).eval a = true ↔ ∀ g ∈ gs,valueAt (a p.1,a p.2) g.2 = some true := by
  unfold message
  rw [emit_exact,combined,value_tabulate]
  simp

private theorem listed {q : PairQuery} {gs : List Group} (ok : Valid q gs)
    {ns : Names} (used : ns ∈ gs.map Prod.fst) : ns ∈ BinaryTorsoPath.TwoCut.regions (regionQuery q) := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp used
  exact (ok g hg).1

private theorem border_off {q : PairQuery} {ns : Names}
    (found : ns ∈ BinaryTorsoPath.TwoCut.regions (regionQuery q)) {v : Nat}
    (used : v ∈ ns) : ¬ onPins q.2 v := by
  have live := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp found) used)
  obtain ⟨_,left,right⟩ := (BinaryTorsoPath.TwoCut.hidden_exact (regionQuery q) v).mp live.2
  exact fun on => on.elim left right

private theorem row_closed {q : PairQuery} {ns : Names}
    (found : ns ∈ BinaryTorsoPath.TwoCut.regions (regionQuery q)) {r : Clause Nat}
    (source : r ∈ scaffold q.1) (hit : ∃ l ∈ r,l.1 ∈ ns) {t : Literal Nat} (used : t ∈ r) :
    onPins q.2 t.1 ∨ t.1 ∈ ns := by
  by_cases on : onPins q.2 t.1
  · exact .inl on
  · obtain ⟨l,hl,hns⟩ := hit
    exact .inr (BinaryTorsoPath.TwoCut.region_closed found (mem_local.mpr ⟨source,l,hl,hns⟩) used
      ⟨fun h => on (.inl h),fun h => on (.inr h)⟩)

theorem replace_exact {q : PairQuery} {gs : List Group} (ok : Valid q gs) (a : Nat → Bool) :
    Model (replace (q,gs)) a ↔ ∃ b,Model q.1 b ∧ ∀ v ∉ erased gs,b v = a v := by
  refine projectRegions_exact (s := q.1) (groups := gs) (border := onPins q.2)
    (summary := message q.2 gs) ?_ ?_ ?_ ?_ ?_ a
  · intro ns hn ms hm v hv hw
    exact Blocks.overlap_equal (catalogue_ready (BinaryTorsoPath.TwoCut.hidden (regionQuery q)))
      (discover_mem.mp (listed ok hn)) (discover_mem.mp (listed ok hm)) hv hw
  · exact fun ns hn v hv => border_off (listed ok hn) hv
  · intro ns hn e he v hv
    obtain ⟨source,touch⟩ := List.mem_filter.mp he
    obtain ⟨t,ht,near⟩ := List.any_eq_true.mp touch
    exact row_closed (listed ok hn)
      (List.mem_append_right _ (List.mem_map_of_mem (f := rowSupport) source))
      ⟨(t,true),List.mem_map_of_mem ht,List.contains_iff_mem.mp near⟩
      (List.mem_map_of_mem (f := fun u => (u,true)) hv)
  · intro ns hn r hr l hl
    have here := mem_local.mp hr
    exact row_closed (listed ok hn) (List.mem_append_left _ here.1) here.2 hl
  · intro w
    rw [message_exact]
    constructor
    · intro allows ns hn
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
      obtain ⟨answer,reply,truth⟩ := (ok g hg).2 (w q.2.1,w q.2.2)
      have yes : answer = true := Option.some.inj (reply.symm.trans (allows g hg))
      obtain ⟨b,holds,left,right⟩ := truth.mp yes
      refine ⟨b,holds,?_⟩
      rintro _ (rfl | rfl)
      · exact left
      · exact right
    · intro allows g hg
      obtain ⟨b,holds,same⟩ := allows g.1 (List.mem_map_of_mem hg)
      obtain ⟨answer,reply,truth⟩ := (ok g hg).2 (w q.2.1,w q.2.2)
      have yes := truth.mpr ⟨b,holds,same _ (.inl rfl),same _ (.inr rfl)⟩
      exact reply.trans (congrArg some yes)

theorem replace_sat {q : PairQuery} {gs : List Group} (ok : Valid q gs) :
    Satisfiable (replace (q,gs)) ↔ Satisfiable q.1 := by
  exact ⟨fun ⟨a,holds⟩ => let ⟨b,yes,_⟩ := (replace_exact ok a).mp holds; ⟨b,yes⟩,
    fun ⟨a,holds⟩ => ⟨a,(replace_exact ok a).mpr ⟨a,holds,fun _ _ => rfl⟩⟩⟩

theorem message_width {p : Pins} {gs : List Group} {r : Clause Nat} (used : r ∈ message p gs) :
    r.length = 2 := by
  change r ∈ emitDeny p (combined gs) at used
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem message_count (p : Pins) (gs : List Group) : (message p gs).length ≤ 4 := by
  change ((bits.filter fun b => valueAt b (combined gs) == some false).map (deny p)).length ≤ 4
  rw [List.length_map]
  exact (List.length_filter_le ..).trans (by decide)

theorem replace_width {q : PairQuery} {gs : List Group} (small : Small q.1.2) :
    Small (replace (q,gs)).2 := by
  intro r used
  rcases List.mem_append.mp used with h | h
  · exact (message_width h).le
  · exact small r (TwoTerminal.mem_outside.mp h).1

def tryPins (cap : Nat) (q : PairQuery) : Option Bool :=
  let groups := selected cap q
  if groups.isEmpty then none else Saturation.decideReduced cap (replace (q,groups))

theorem tryPins_exact {cap : Nat} {q : PairQuery} {b : Bool} (small : Small q.1.2)
    (out : tryPins cap q = some b) : b = true ↔ Satisfiable q.1 := by
  dsimp only [tryPins] at out
  split at out
  · contradiction
  · exact (Saturation.decideReduced_exact (replace_width small) out).trans (replace_sat (selected_valid cap q))

def tryPairs (cap : Nat) (s : State) : Option Bool :=
  (orderedPairs (candidates s)).findSome? fun p => tryPins cap (s,p)

theorem tryPairs_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : tryPairs cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryPins_exact (q := (s,p)) small hit

def decideResidual (cap : Nat) (s : State) : Option Bool :=
  let u := Saturation.run cap s
  (ComponentRank.solveParts cap u (AffineFrameConsequences.hull u.2)).orElse (fun _ => tryPairs cap u)

theorem decideResidual_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : decideResidual cap s = some b) : b = true ↔ Satisfiable s := by
  let u := Saturation.run cap s
  have narrow : Small u.2 := Saturation.run_width (cap := cap) small
  change (Saturation.decideReduced cap s).orElse (fun _ => tryPairs cap u) = some b at out
  exact orElse_sound (fun _ => Saturation.decideReduced_exact small)
    (fun _ hit => (tryPairs_exact narrow hit).trans (Saturation.run_sat cap s)) out

theorem decideResidual_retains {cap : Nat} {s : State} {b : Bool} (old : Saturation.decideReduced cap s = some b) :
    decideResidual cap s = some b := by
  change (Saturation.decideReduced cap s).orElse (fun _ => tryPairs cap (Saturation.run cap s)) = some b
  rw [old]
  rfl

#print axioms selected_valid
#print axioms replace_exact
#print axioms message_width
#print axioms message_count
#print axioms decideResidual_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.PairContraction
