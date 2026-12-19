import ResidualProbeSharedSeedPairSaturationCloneFixed

/-! Compile the amplification and transfer cover hardness to the joint fixed points. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Leaves.Closure.Joint
open DoubleCover.Tie.FixedPoint (tag)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N

private def offsets : List Nat := (List.finRange 7).map Fin.val

set_option maxHeartbeats 450000

theorem copies_poly : ComputableInPolyTime copies E Es := by
  let input := encPair E N
  let data := fst input N
  let j := snd input N
  let u := data.fst'.fst'
  let v := data.fst'.snd'
  let i := data.snd'
  let a := binary_add' (binary_mul' (const (encIn := encPair input N) 8) u) i
  let b := binary_add' (binary_mul' (const (encIn := encPair input N) 8) v) j
  have inner := mapWithInput (f := fun (p : (Nat × Nat) × Nat) j =>
    (8*p.1.1+p.2,8*p.1.2+j)) (const (encIn := input) (encOut := Ns) offsets) (a.prod b)
  have run := flatMapWithInput (f := fun (e : Nat × Nat) i =>
    offsets.map (fun j => (8*e.1+i,8*e.2+j))) (const (encIn := E) (encOut := Ns) offsets) inner
  exact run.of_enc_eq (fun e => by
    simp only [copies,offsets,tag,List.flatMap_map,List.map_map]
    rfl)

theorem blow_poly : ComputableInPolyTime blow Es Es :=
  flatMapWithInput (f := fun (_ : Edges) e => copies e) (id' (encIn := Es))
    (copies_poly.comp (snd Es E))

abbrev Query := Edges × Nat
abbrev encQuery := encPair Es N

def amplify (q : Query) : Query := (blow q.1,7*q.2)

theorem amplify_poly : ComputableInPolyTime amplify encQuery encQuery :=
  (blow_poly.comp (fst Es N)).prod (binary_mul' (const (encIn := encQuery) 7) (snd Es N))

def reduce (q : VertexCoverInstance) : Query := amplify (DoubleCover.Tie.FixedPoint.reduce q)

theorem reduce_poly : ComputableInPolyTime reduce encVertexCoverInstance encQuery :=
  amplify_poly.comp DoubleCover.Tie.FixedPoint.reduce_poly

theorem reduce_exact (q : VertexCoverInstance) :
    DoubleCover.Tie.FixedPoint.within (reduce q) ↔ q ∈ VertexCover :=
  (blow_budget _ _).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)

theorem reduce_fixed (q : VertexCoverInstance) : TwoBoundary.Saturation.simplify (reduce q).1 = none := by
  unfold reduce DoubleCover.Tie.FixedPoint.reduce
  split
  · exact saturated_fixed (DoubleCover.Tie.FixedPoint.clean_loopless _)
  · apply saturated_fixed
    intro x hit
    have eq : (x,x) = (0,1) := List.mem_singleton.mp hit
    have first := congrArg Prod.fst eq
    have last := congrArg Prod.snd eq
    omega

theorem reduce_closes (q : VertexCoverInstance) :
    TwoBoundary.Saturation.close (reduce q).1 = ((reduce q).1,0) := by
  let g := (reduce q).1
  have first : Neighborhood.step TwoBoundary.Saturation.simplify ((g,0),false) = ((g,0),true) := by
    have h : TwoBoundary.Saturation.simplify g = none := reduce_fixed q
    simp [Neighborhood.step,h]
  have frozen : Neighborhood.step TwoBoundary.Saturation.simplify ((g,0),true) = ((g,0),true) := rfl
  change Neighborhood.run TwoBoundary.Saturation.simplify g = (g,0)
  rw [Neighborhood.run,iterate_succ_apply,first,iterate_fixed frozen]

def FixedCover : Set Query := {q |
  TwoBoundary.Saturation.simplify q.1 = none ∧ DoubleCover.Tie.FixedPoint.within q}

theorem vertex_cover_to_fixed : PolyTimeReducible encVertexCoverInstance encQuery VertexCover FixedCover :=
  ⟨reduce,reduce_poly,fun q => by
    change q ∈ VertexCover ↔ TwoBoundary.Saturation.simplify (reduce q).1 = none ∧
      DoubleCover.Tie.FixedPoint.within (reduce q)
    exact (reduce_exact q).symm.trans ⟨fun h => ⟨reduce_fixed q,h⟩,And.right⟩⟩

theorem fixed_cover_npHard : NPHard encQuery FixedCover :=
  VertexCover_npComplete.2.trans vertex_cover_to_fixed

theorem P_eq_NP_of_fixed_solver (solve : Query → Bool) (time : ComputableInPolyTime solve encQuery encBool)
    (correct : ∀ q,TwoBoundary.Saturation.simplify q.1 = none →
      (solve q = true ↔ DoubleCover.Tie.FixedPoint.within q))
    {α : Type} (encoding : α ↪ List Bool) : P encoding = NP encoding := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ encoding
  exact ⟨solve ∘ reduce,time.comp reduce_poly,fun q =>
    ((correct (reduce q) (reduce_fixed q)).trans (reduce_exact q)).symm⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones
