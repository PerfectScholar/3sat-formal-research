import ResidualCNFParityEliminationIsolatedTrianglesImage
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import Mathlib.Data.List.Count

/-! Track every observed singleton across the isolated-triangle reduction and recompilation. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)
open PhaseJoin.AffinePropagationBarrier (admissible)
open PhaseJoin.GuardedParityPath.Cut.Streams.Barrier (prepare)

private def singletonNames (names : List Nat) : List Nat := if names.length = 1 then names else []

def sourceReads (f : ParityCNF) : List Nat := f.flatMap fun r => r.flatMap fun l => singletonNames l.1

private theorem singletonNames_transport {source result : List Nat} (perm : result.Perm (source.map freeName)) :
    singletonNames result = (singletonNames source).map freeName := by
  have equal : result.length = source.length := by simpa only [List.length_map] using perm.length_eq
  by_cases one : source.length = 1
  · obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp (equal.trans one)
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp one
    subst result
    subst source
    have key : w = freeName v := by
      simpa only [List.mem_singleton,List.map_cons,List.map_nil] using perm.subset (List.mem_singleton_self w)
    simp [singletonNames,key]
  · simp [singletonNames,equal,one]

theorem sourceReads_recompile {f : ParityCNF} (shape : Shape f) :
    sourceReads (recompile f) = (sourceReads f).map freeName := by
  unfold sourceReads
  rw [recompile_eq shape,materialize_compiled_rows shape,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro row used
  simp only [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro l seen
  exact singletonNames_transport (materialize_support_perm shape used seen)

private theorem sourceReads_emit (p : Clause Nat × Nat) :
    sourceReads (emit p) = p.1.map (sourceName ∘ Prod.fst) := by
  rcases p with ⟨c,i⟩
  by_cases three : c.length = 3
  · have shape : ∃ x y z, c = [x,y,z] := by
      match c with
      | [x,y,z] => exact ⟨x,y,z,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at three
    obtain ⟨x,y,z,rfl⟩ := shape
    change sourceReads (triple i x y z) = _
    simp [sourceReads,triple,single,singletonNames,Function.comp_def]
  · rw [show emit (c,i) = [c.map single] by simp [emit,three]]
    simp [sourceReads,List.flatMap_map,Function.comp_def,single,singletonNames]
    clear three
    induction c with
    | nil => rfl
    | cons l ls ih => simp [ih]

theorem sourceReads_encode (f : CNF Nat) : sourceReads (encode f) = f.vars.map sourceName := by
  have tagged : sourceReads (encode f) = f.zipIdx.flatMap (fun p => p.1.map (sourceName ∘ Prod.fst)) := by
    unfold sourceReads encode
    rw [List.flatMap_assoc]
    exact List.flatMap_congr (fun p _ => sourceReads_emit p)
  rw [tagged]
  have bare : f.zipIdx.map Prod.fst = f := by rw [List.zipIdx_map_fst]
  have same := congrArg (List.flatMap (fun row : Clause Nat => row.map (sourceName ∘ Prod.fst))) bare
  rw [List.flatMap_map] at same
  rw [same]
  simp only [CNF.vars,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]

private theorem sourceName_injective : Function.Injective sourceName := by
  intro x y equal
  unfold sourceName at equal
  omega

theorem sourceReads_recompile_encode_count (f : CNF Nat) (wide : ∀ c ∈ f, c.length ≤ 3) (v : Nat) :
    (sourceReads (recompile (encode f))).count (freeName (sourceName v)) = f.vars.count v := by
  rw [sourceReads_recompile (encode_shape f wide),sourceReads_encode,List.map_map]
  exact List.count_map_of_injective f.vars _ (freeName_injective.comp sourceName_injective) v

theorem sourceReads_recompile_encode_cap (f : CNF Nat) (wide : ∀ c ∈ f, c.length ≤ 3)
    (k : Nat) (bound : ∀ v, f.vars.count v ≤ k) :
    ∀ v, (sourceReads (recompile (encode f))).count v ≤ k := by
  intro v
  by_cases used : v ∈ sourceReads (recompile (encode f))
  · rw [sourceReads_recompile (encode_shape f wide),sourceReads_encode,List.map_map] at used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
    change (sourceReads (recompile (encode f))).count (freeName (sourceName x)) ≤ k
    rw [sourceReads_recompile_encode_count f wide x]
    exact bound x
  · simp only [List.count_eq_zero.mpr used,Nat.zero_le]

private theorem bounded_split (f : CNF Nat) :
    (∀ c ∈ toThreeSATThree f, c.length ≤ 3) ∧ (∀ v, (toThreeSATThree f).vars.count v ≤ 3) := by
  unfold toThreeSATThree
  split
  · rename_i width
    have narrow : ∀ c ∈ f, c.length ≤ 3 := by simpa using width
    constructor
    · intro c used
      obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
      simpa using CNF.width_toThreeOccurrence (by decide : 2 ≤ 3) narrow r seen
    · exact CNF.count_vars_relabel_le_of_injOn _ _ ThreeSATThree.numberCopy_injective.injOn
        (CNF.count_vars_toThreeOccurrence_le f)
  · constructor
    · simp
    · intro v
      exact (List.count_le_length).trans (by decide : (CNF.vars ([[]] : CNF Nat)).length ≤ 3)

private theorem prepare_cap (f : CNF Nat) (uses : ∀ v, f.vars.count v ≤ 3) :
    ∀ v, (prepare f).vars.count v ≤ 3 := by
  by_cases accepted : admissible f = true
  · simpa only [prepare,ite_eq_left accepted] using uses
  · rw [prepare,ite_eq_right accepted]
    intro v
    exact (List.count_le_length).trans (by decide : (CNF.vars ([[(0,true)],[(0,false)]] : CNF Nat)).length ≤ 3)

def reduceWithThreeReads (f : CNF Nat) : ParityCNF := reduceToImage (toThreeSATThree f)

theorem reduceWithThreeReads_poly : ComputableInPolyTime reduceWithThreeReads encCNF encParityCNF :=
  reduceToImage_poly.comp computableInPolyTime_toThreeSATThree

theorem reduceWithThreeReads_cap (f : CNF Nat) : ∀ v, (sourceReads (reduceWithThreeReads f)).count v ≤ 3 := by
  have shape := bounded_split f
  exact sourceReads_recompile_encode_cap (prepare (toThreeSATThree f))
    (fun c used => (PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.prepare_valid _ c used).2) 3
    (prepare_cap _ shape.2)

theorem reduceWithThreeReads_sat (f : CNF Nat) :
    (∃ a : Assignment, parityEval (reduceWithThreeReads f) a = true) ↔ f ∈ ThreeSAT := by
  have occ := (bounded_split f).2
  have bounded : toThreeSATThree f ∈ ThreeSAT ↔ toThreeSATThree f ∈ ThreeSATThree :=
    ⟨fun h => ⟨h.1,occ,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  exact (reduceToImage_sat _).trans (bounded.trans (mem_ThreeSATThree_toThreeSATThree_iff f))

def CompiledThreeReadSAT : Set ParityCNF := {g | ReachedIsolated g ∧
  (∀ v, (sourceReads g).count v ≤ 3) ∧ ∃ a : Assignment, parityEval g a = true}

theorem compiledThreeReadSAT_hard : NPHard encParityCNF CompiledThreeReadSAT :=
  ThreeSAT_npHard.trans ⟨reduceWithThreeReads,reduceWithThreeReads_poly,fun f =>
    ⟨fun sat => ⟨reduceToImage_isolated _,reduceWithThreeReads_cap f,(reduceWithThreeReads_sat f).mpr sat⟩,
      fun sat => (reduceWithThreeReads_sat f).mp sat.2.2⟩⟩

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.sourceReads_recompile_encode_count
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.compiledThreeReadSAT_hard
