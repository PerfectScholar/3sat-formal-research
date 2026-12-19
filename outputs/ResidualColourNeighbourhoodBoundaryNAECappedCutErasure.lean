import ResidualColourNeighbourhoodBoundaryNAECappedCutPadding
import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins mem_candidates)
open RetainedBoundary (Boundary merge)
open TwoTerminal (localRows outsideRows localRows_poly outsideRows_poly)

set_option maxRecDepth 20800
set_option maxHeartbeats 5700000
attribute [local irreducible] ComputableInPolyTime

def pairScope (p : Pins) : List Nat := [p.1,p.2]

def pairProject (p : Pins) (r : Row) : Row := r.filter (fun l => (pairScope p).contains l.1)

def pairValue (p : Pins) (bit : Bool) (x : Nat) : Bool := (x == p.2) && bit

def pairTest (f : Formula) (p : Pins) (bit : Bool) : Bool :=
  CNF.evalNAE (pairValue p bit) ((localRows f (pairScope p)).map (pairProject p))

def pairAccepts (f : Formula) (p : Pins) : Bool := pairTest f p false || pairTest f p true

def pairAccepted (f : Formula) : List Pins := (TwoBoundary.pairs f).filter (pairAccepts f)

def pairMask (f : Formula) : List Nat := ((pairAccepted f).map pairScope).flatten

def pairReduce (f : Formula) : Formula := outsideRows f (pairMask f)

theorem pairTest_neutral {f : Formula} {p : Pins} {bit : Bool} (pass : pairTest f p bit = true) :
    PrefixAutarky.Neutral f (pairScope p) := by
  refine ⟨pairValue p bit,fun a => (models_iff ..).mpr ?_⟩
  intro r used
  unfold pairTest at pass
  have good := (models_iff ..).mp pass _ (List.mem_map_of_mem (f := pairProject p) used)
  have agrees (l : Lit) (hl : l ∈ pairProject p r) :
      merge (pairScope p) a (pairValue p bit) l.1 = pairValue p bit l.1 := by
    have inside := List.contains_iff_mem.mp (List.mem_filter.mp hl).2
    simp [merge,inside]
  have mixed := (PrefixAutarky.mix_congr agrees).mpr good
  obtain ⟨⟨l,hl,yes⟩,⟨k,hk,no⟩⟩ := (AffineSubsumption.mix_literals ..).mp mixed
  exact (AffineSubsumption.mix_literals ..).mpr
    ⟨⟨l,(List.mem_filter.mp hl).1,yes⟩,⟨k,(List.mem_filter.mp hk).1,no⟩⟩

theorem pairMask_neutral (f : Formula) : PrefixAutarky.Neutral f (pairMask f) := by
  have combine (ps : List Pins) (ok : ∀ p ∈ ps, pairAccepts f p = true) :
      PrefixAutarky.Neutral f (ps.map pairScope).flatten := by
    induction ps with
    | nil => exact PrefixAutarky.empty_neutral f
    | cons p ps ih =>
      have accepted := ok p List.mem_cons_self
      simp only [pairAccepts,Bool.or_eq_true] at accepted
      rcases accepted with same | different
      · exact PrefixAutarky.neutral_append (pairTest_neutral same)
          (ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)))
      · exact PrefixAutarky.neutral_append (pairTest_neutral different)
          (ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)))
  exact combine _ (fun p hp => (List.mem_filter.mp hp).2)

theorem pairReduce_exact (f : Formula) (a : Nat → Bool) :
    (pairReduce f).evalNAE a = true ↔ Boundary f (pairMask f) a :=
  PrefixAutarky.erase_projects (pairMask_neutral f) a

theorem pairReduce_sat (f : Formula) : (pairReduce f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,yes,_⟩ := (pairReduce_exact f a).mp good
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(pairReduce_exact f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

private def hubPair (i : Nat) : Pins := (2*i,2*i+1)

private theorem hubPair_touched {pins cap : Nat} {f : Formula} {i : Nat} (small : i < pairCount pins)
    {r : Row} (touch : r ∈ localRows (pad pins cap f) (pairScope (hubPair i))) :
    ∃ x, r = spoke x i := by
  obtain ⟨listed,l,live,inside⟩ := TwoTerminal.mem_local.mp touch
  have near : l.1 < hubCount pins := by
    simp only [pairScope,hubPair,List.mem_cons,List.not_mem_nil,or_false] at inside
    unfold hubCount
    omega
  rcases List.mem_append.mp listed with source | paddingRow
  · have worker : l.1 ∈ workers pins cap f := List.mem_append_right _
        (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,source,l.2,l.eta ▸ live⟩))
    exact (Nat.not_lt_of_ge (worker_floor worker) near).elim
  · obtain ⟨x,seen,pair⟩ := List.mem_flatMap.mp paddingRow
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp pair
    have floor := worker_floor seen
    have coords := List.mem_map_of_mem (f := Prod.fst) live
    simp only [spoke,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at coords
    simp only [pairScope,hubPair,List.mem_cons,List.not_mem_nil,or_false] at inside
    have equal : j = i := by omega
    exact ⟨x,congrArg (spoke x) equal⟩

private theorem hubPair_passes (pins cap : Nat) (f : Formula) {i : Nat} (small : i < pairCount pins) :
    pairTest (pad pins cap f) (hubPair i) true = true := by
  unfold pairTest
  apply (models_iff ..).mpr
  intro q used
  obtain ⟨r,atPad,rfl⟩ := List.mem_map.mp used
  obtain ⟨x,rfl⟩ := hubPair_touched small atPad
  have firstIn : (2*i,true) ∈ pairProject (hubPair i) (spoke x i) := by
    apply List.mem_filter.mpr
    simp [spoke,pairScope,hubPair]
  have secondIn : (2*i+1,true) ∈ pairProject (hubPair i) (spoke x i) := by
    apply List.mem_filter.mpr
    simp [spoke,pairScope,hubPair]
  apply (AffineSubsumption.mix_literals ..).mpr
  exact ⟨⟨_,secondIn,by simp [Literal.eval,pairValue,hubPair]⟩,⟨_,firstIn,by simp [Literal.eval,pairValue,hubPair]⟩⟩

theorem padding_hubs_recognized (pins cap : Nat) (f : Formula) {h : Nat} (near : h < hubCount pins) :
    h ∈ pairMask (pad pins cap f) := by
  let i := h/2
  have small : i < pairCount pins := by unfold i hubCount at *; omega
  have enough : 2*i+1 < offset pins cap := by
    unfold offset hubCount
    omega
  have offered : hubPair i ∈ TwoBoundary.pairs (pad pins cap f) := List.mem_filter.mpr
    ⟨mem_candidates.mpr ⟨CNF.mem_distinctVars.mpr (ground_live pins cap f (x := 2*i) (by omega)),
       CNF.mem_distinctVars.mpr (ground_live pins cap f enough)⟩,
     by simp [TwoBoundary.ordered,hubPair]⟩
  have pass : hubPair i ∈ pairAccepted (pad pins cap f) := List.mem_filter.mpr
    ⟨offered,by simp [pairAccepts,hubPair_passes pins cap f small]⟩
  apply List.mem_flatten.mpr
  exact ⟨pairScope (hubPair i),List.mem_map_of_mem pass,by
    simp only [pairScope,hubPair,List.mem_cons,List.not_mem_nil,or_false]
    unfold i
    omega⟩

theorem pairReduce_eliminates_padding (pins cap : Nat) (f : Formula) :
    (pairReduce (pad pins cap f)).Sublist (shifted pins cap f) := by
  unfold pairReduce outsideRows
  change ((shifted pins cap f ++ padding pins cap f).filter
    (fun r => !(TwoTerminal.touches (pairMask (pad pins cap f)) r))).Sublist _
  rw [List.filter_append]
  have removed : (padding pins cap f).filter
      (fun r => !(TwoTerminal.touches (pairMask (pad pins cap f)) r)) = [] := by
    cases bad : (padding pins cap f).filter (fun r => !(TwoTerminal.touches (pairMask (pad pins cap f)) r)) with
    | nil => rfl
    | cons r rest =>
      have kept : r ∈ (padding pins cap f).filter
          (fun r => !(TwoTerminal.touches (pairMask (pad pins cap f)) r)) := bad ▸ List.mem_cons_self
      obtain ⟨used,off⟩ := List.mem_filter.mp kept
      obtain ⟨x,_,pair⟩ := List.mem_flatMap.mp used
      obtain ⟨i,small,rfl⟩ := List.mem_map.mp pair
      have near : 2*i < hubCount pins := by
        have bound := List.mem_range.mp small
        unfold hubCount
        omega
      have hit : TwoTerminal.touches (pairMask (pad pins cap f)) (spoke x i) = true :=
        PrefixAutarky.touches_iff.mpr ⟨(2*i,true),by simp [spoke],padding_hubs_recognized pins cap f near⟩
      simp [hit] at off
  rw [removed,List.append_nil]
  exact List.filter_sublist

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := encClause N
private abbrev L := encPair N B
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev K := encList N
private abbrev Q := encPair C E

private theorem pairScope_poly : ComputableInPolyTime pairScope E K :=
  cons' (fst N N) (cons' (snd N N) (const []))

private theorem pairProject_poly : ComputableInPolyTime (fun q : Pins × Row => pairProject q.1 q.2)
      (encPair E R) R :=
  filterWithInput (snd E R) (contains
    (pairScope_poly.comp (fst (encPair E R) L).fst') (snd (encPair E R) L).fst')

private theorem pairTest_poly (bit : Bool) :
    ComputableInPolyTime (fun q : Formula × Pins => pairTest q.1 q.2 bit) Q B := by
  let localF := localRows_poly.comp ((fst C E).prod (pairScope_poly.comp (snd C E)))
  let rows := mapWithInput (f := fun (q : Formula × Pins) r => pairProject q.2 r) localF
    (pairProject_poly.comp ((fst Q R).snd'.prod (snd Q R)))
  let read := bool_and' (beq (snd Q N) (fst Q N).snd'.snd') (const bit)
  have pos := CNF.computableInPolyTime_eval
    (σ := fun q : Formula × Pins => pairValue q.2 bit) rows read
  have neg := CNF.computableInPolyTime_eval
    (σ := fun q : Formula × Pins => fun x => !(pairValue q.2 bit x)) rows (bool_not.comp read)
  exact bool_and' pos neg

theorem pairReduce_poly : ComputableInPolyTime pairReduce C C := by
  have accepts : ComputableInPolyTime (fun q : Formula × Pins => pairAccepts q.1 q.2) Q B :=
    bool_or' (pairTest_poly false) (pairTest_poly true)
  have chosen : ComputableInPolyTime pairAccepted C Es := filterWithInput TwoBoundary.pairs_poly accepts
  have mask : ComputableInPolyTime pairMask C K := ((flatten N).comp (map pairScope_poly)).comp chosen
  exact outsideRows_poly.comp (id'.prod mask)

#print axioms pairReduce_exact
#print axioms pairReduce_sat
#print axioms padding_hubs_recognized
#print axioms pairReduce_eliminates_padding
#print axioms pairReduce_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
