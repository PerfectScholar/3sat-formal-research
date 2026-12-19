import ResidualHornSharedProductFactoredTransversalTriangleForestProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read read_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime

def edgeOkay (s : Plan) (ps : Pins) (e : Nat × Nat) : Bool :=
  !(outside s e.1 && outside s e.2 && read ps e.1 && read ps e.2)

def parityOkay (s : Plan) (ps : Pins) (i : Nat) : Bool :=
  (groups s).contains i || (read ps (slot i 0) ^^ (read ps (slot i 1) ^^ read ps (slot i 2)))

def exteriorOkay (p : Request) (ps : Pins) : Bool :=
  p.1.2.all (edgeOkay p.2 ps) && (List.range (p.1.1.length+1)).all (parityOkay p.2 ps)

def decide (p : Request) (ps : Pins) : Option Bool :=
  (attempt p ps).map fun b => exteriorOkay p ps && b

def decideSource (f : CNF Nat) (s : Plan) (ps : Pins) : Option Bool :=
  decide ((f,graph f),s) ps

theorem exterior_okay_exact (p : Request) (ps : Pins) :
    exteriorOkay p ps = true ↔
      (remainingEdges p.1.2 p.2).eval (read ps) = true ∧ (remainingBoard p.1.1 p.2).Holds (read ps) := by
  rw [exteriorOkay,Bool.and_eq_true]
  apply and_congr
  · rw [List.all_eq_true,CNF.eval_eq_true_iff]
    constructor
    · intro ok c hc
      obtain ⟨⟨u,v⟩,kept,rfl⟩ := List.mem_map.mp hc
      obtain ⟨original,vis⟩ := List.mem_filter.mp kept
      obtain ⟨uOut,vOut⟩ := Bool.and_eq_true_iff.mp vis
      exact (edge_exact ..).mpr (fun ⟨hu,hv⟩ => by
        have blocked := ok _ original
        simp [edgeOkay,uOut,vOut,hu,hv] at blocked)
    · rintro good ⟨u,v⟩ used
      by_cases uOut : outside p.2 u = true
      · by_cases vOut : outside p.2 v = true
        · have kept : (u,v) ∈ p.1.2.filter (fun e => outside p.2 e.1 && outside p.2 e.2) :=
            List.mem_filter.mpr ⟨used, Bool.and_eq_true_iff.mpr ⟨uOut,vOut⟩⟩
          have on := (edge_exact ..).mp (good (edge u v) (List.mem_map_of_mem kept))
          by_cases uOn : read ps u = true <;> by_cases vOn : read ps v = true
          · exact (on ⟨uOn,vOn⟩).elim
          · simp [edgeOkay,uOut,vOut,uOn,vOn]
          · simp [edgeOkay,uOut,vOut,uOn,vOn]
          · simp [edgeOkay,uOut,vOut,uOn,vOn]
        · simp [edgeOkay,uOut,vOut]
      · simp [edgeOkay,uOut]
  · rw [List.all_eq_true]
    constructor
    · intro h row here
      obtain ⟨i,placed,rfl⟩ := List.mem_map.mp here
      obtain ⟨atIndex,off⟩ := List.mem_filter.mp placed
      have keep : (groups p.2).contains i = false := by simpa using off
      apply (row_exact ..).mpr
      have casesOk := Bool.or_eq_true_iff.mp (h i atIndex)
      exact casesOk.resolve_left (fun hp => Bool.false_ne_true (keep.symm.trans hp))
    · intro h i here
      by_cases inward : (groups p.2).contains i = true
      · exact Bool.or_eq_true_iff.mpr (.inl inward)
      · have kept : row i ∈ remainingBoard p.1.1 p.2 :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨here,by rw [Bool.eq_false_of_not_eq_true inward]; rfl⟩)
        exact Bool.or_eq_true_iff.mpr (.inr ((row_exact ..).mp (h _ kept)))

theorem decide_exact {p : Request} (shape : Fans.Shaped p.1.1 p.1.2) {ps : Pins} {b : Bool}
    (hit : decide p ps = some b) :
    b = true ↔ ∃ a,Agrees p.2 a (read ps) ∧ (edgeRows p.1.2).eval a = true ∧ (board p.1.1).Holds a := by
  by_cases good : check p = true
  · have value : (exteriorOkay p ps && run p.1.2 p.2 (start p.1.2 p.2 ps)) = b := by
      simpa [decide,attempt,good] using hit
    rw [← value,Bool.and_eq_true,exterior_okay_exact]
    exact (show _ ↔ _ from and_assoc).trans (forest_projection_exact ((check_exact _).mp good) shape ps)
  · simp [decide,attempt,good] at hit

theorem decide_source_exact {f : CNF Nat} {s : Plan} {ps : Pins} {b : Bool}
    (hit : decideSource f s ps = some b) :
    b = true ↔ ∃ a,Agrees s a (read ps) ∧ (encode f).1.eval a = true ∧ (board f).Holds a :=
  decide_exact (p := ((f,graph f),s)) (graph_shaped f) hit

theorem decide_complete_scope {f : CNF Nat} {s : Plan} {ps : Pins} {b : Bool}
    (scope : ∀ i < f.length+1,i ∈ groups s) (hit : decideSource f s ps = some b) :
    b = true ↔ SharedJoinHardness.Joint (encode f) := by
  rw [decide_source_exact hit]
  constructor
  · rintro ⟨a,_,ord,aff⟩
    exact ⟨a,ord,aff⟩
  · rintro ⟨a,ord,aff⟩
    let model (v : Nat) := if v/3 ∈ groups s then a v else read ps v
    have keeps (v : Nat) (small : v/3 < f.length+1) : model v = a v :=
      ite_eq_left (scope _ small)
    refine ⟨model,fun v off => ite_eq_right off,?_,?_⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      obtain ⟨⟨u,v⟩,linked,rfl⟩ := List.mem_map.mp used
      have shaped := graph_shaped f (u,v) linked
      have legal := (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp ord _ (List.mem_map_of_mem linked))
      rw [edge_exact,keeps u shaped.2.1,keeps v shaped.2.2]
      exact legal
    · intro row_ used
      obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp used
      have small := List.mem_range.mp inRange
      have view (j : Nat) (hj : j < 3) : model (slot i j) = a (slot i j) :=
        keeps _ (by rwa [Fans.slot_block i hj])
      rw [row_exact,view 0 (by decide),view 1 (by decide),view 2 (by decide)]
      exact (row_exact ..).mp (aff (row i) used)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev S := encPlan
private abbrev E := encPair N N
private abbrev G := encGraph
private abbrev Q := encPair (encPair C G) S
private abbrev Input := encPair Q R
private abbrev O := encOption B
private abbrev Check := encPair S R

private theorem edge_okay_poly :
    ComputableInPolyTime (fun z : (Plan × Pins) × (Nat × Nat) => edgeOkay z.1.1 z.1.2 z.2)
      (encPair Check E) B := by
  let p := fst Check E
  let v := snd Check E
  let a := forest_outside_poly.comp (p.fst'.prod v.fst')
  let b := forest_outside_poly.comp (p.fst'.prod v.snd')
  let x := read_poly.comp (p.snd'.prod v.fst')
  let y := read_poly.comp (p.snd'.prod v.snd')
  exact bool_not.comp (bool_and' (bool_and' (bool_and' a b) x) y)

private theorem parity_okay_poly :
    ComputableInPolyTime (fun z : (Plan × Pins) × Nat => parityOkay z.1.1 z.1.2 z.2)
      (encPair Check U) B := by
  let t := fst Check U
  let i := unary_to_binary.comp (snd Check U)
  let atSlot (j : Nat) := read_poly.comp (t.snd'.prod ((slot_binary_poly j).comp i))
  let odd := bool_xor.comp ((atSlot 0).prod (bool_xor.comp ((atSlot 1).prod (atSlot 2))))
  exact bool_or' (contains (groups_poly.comp t.fst') i) odd

theorem exterior_okay_poly :
    ComputableInPolyTime (fun p : Request × Pins => exteriorOkay p.1 p.2) Input B := by
  let p := fst Q R
  let gr := p.fst'.snd'
  let ctx := p.snd'.prod (snd Q R)
  let edges := allWithInput (test := fun (p : Request × Pins) (e : Nat × Nat) => edgeOkay p.1.2 p.2 e)
    gr (edge_okay_poly.comp ((ctx.comp (fst Input E)).prod (snd Input E)))
  let indices := unary_range' (unary_succ.comp ((length_list R).comp p.fst'.fst'))
  let parity := allWithInput (test := fun (p : Request × Pins) i => parityOkay p.1.2 p.2 i)
    indices (parity_okay_poly.comp ((ctx.comp (fst Input U)).prod (snd Input U)))
  exact bool_and' edges parity

theorem decide_poly : ComputableInPolyTime (fun p : Request × Pins => decide p.1 p.2) Input O := by
  let yes := exterior_okay_poly.comp (fst Input B)
  exact optionMapWithInput (f := fun (p : Request × Pins) b => exteriorOkay p.1 p.2 && b)
    attempt_poly (bool_and' yes (snd Input B))

theorem decide_source_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Plan) × Pins => decideSource p.1.1 p.1.2 p.2)
      (encPair (encPair C S) R) O := by
  let p := fst (encPair C S) R
  let f := p.fst'
  let program := (f.prod (source_graph_poly.comp f)).prod p.snd'
  exact decide_poly.comp (program.prod (snd (encPair C S) R))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest
