import ModThreeMixedDemandFixedImage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFixedImage

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Vertex encVertex)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Cl := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev E := encPair encVertex encVertex
private abbrev Es := encList E
private abbrev BlockCode := encList encVertex

abbrev encJob : Job ↪ List Bool := encPair C D

theorem label_poly : ComputableInPolyTime label encVertex N :=
  binary_pair.comp ((unary_to_binary.comp (fst U U)).prod (unary_to_binary.comp (snd U U)))

theorem within_poly : ComputableInPolyTime within BlockCode Es := by
  let q := encPair BlockCode encVertex
  let v := fst q encVertex
  let u := snd q encVertex
  let test := bool_not.comp (beq v.snd' u)
  let possible := filterWithInput (test := fun (p : List Vertex × Vertex) w => p.2 != w)
    (fst BlockCode encVertex) test
  let layer := mapWithInput (f := fun (p : List Vertex × Vertex) w => (p.2,w))
    possible (v.snd'.prod u)
  exact flatMapWithInput (f := fun (xs : List Vertex) v => (xs.filter (v != ·)).map (v,·))
    (id' (encIn := BlockCode)) layer

theorem edges_poly : ComputableInPolyTime edges C Es := by
  let original := ConflictTransversal.encode_poly.snd'
  let groups := ConflictTransversal.computableInPolyTime_blocks
  let localEdges := flatMapWithInput (f := fun (_ : CNF Nat) xs => within xs) groups
    (within_poly.comp (snd C BlockCode))
  exact listAppend' original localEdges

theorem frame_poly : ComputableInPolyTime frame C C := by
  let left := (label_poly.comp (fst encVertex encVertex)).prod (const (encOut := B) false)
  let right := (label_poly.comp (snd encVertex encVertex)).prod (const (encOut := B) false)
  have forbid : ComputableInPolyTime forbids E Cl := cons' left (cons' right (const []))
  exact (map forbid).comp edges_poly

theorem demands_poly : ComputableInPolyTime demands C D :=
  (map (map label_poly)).comp ConflictTransversal.computableInPolyTime_blocks

theorem encode_poly : ComputableInPolyTime encode C encJob := frame_poly.prod demands_poly

theorem reduce_poly : ComputableInPolyTime reduce C encJob :=
  encode_poly.comp SupportBlindReduction.reduceThreeSAT_poly

abbrev FixedJob := {q : Job // Fixed q}

def encFixed : FixedJob ↪ List Bool := (Function.Embedding.subtype _).trans encJob

def FixedSAT : Set FixedJob := {q | Satisfiable q.1}

def toFixed (f : CNF Nat) : FixedJob := ⟨reduce f,reduce_fixed f⟩

theorem toFixed_poly : ComputableInPolyTime toFixed C encFixed := reduce_poly.of_enc_eq (fun _ => rfl)

theorem fixed_reduction : PolyTimeReducible C encFixed ThreeSAT FixedSAT :=
  ⟨toFixed,toFixed_poly,fun f => (reduce_exact f).symm⟩

def asCNF (q : Job) : CNF Nat := q.1 ++ q.2.map ExclusiveRows.positive

theorem asCNF_exact (q : Job) : (asCNF q).Satisfiable ↔ Satisfiable q := by
  unfold CNF.Satisfiable Satisfiable Models asCNF
  apply exists_congr
  intro a
  rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_map_eq_true_iff]
  exact and_congr_right (fun _ => forall₂_congr fun xs _ => DemandSupport.positive_exact xs a)

theorem asCNF_width (q : FixedJob) : ∀ c ∈ asCNF q.1,c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with old | new
  · exact (q.2.1 c old).trans (by decide)
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp new
    simpa only [ExclusiveRows.positive,List.length_map] using (q.2.2.1 xs hx).1.le

theorem asCNF_poly : ComputableInPolyTime asCNF encJob C := by
  have row : ComputableInPolyTime ExclusiveRows.positive V Cl :=
    map ((id' (encIn := N)).prod (const (encOut := B) true))
  exact listAppend' (fst C D) ((map row).comp (snd C D))

theorem fixed_complete : NPComplete encFixed FixedSAT := by
  have read : ComputableInPolyTime (fun q : FixedJob => q.1) encFixed encJob := by
    obtain ⟨d,b,program⟩ := (id' (encIn := encJob)).exists_degree
    exact (program.restrict _).computableInPolyTime
  have back : PolyTimeReducible encFixed C FixedSAT ThreeSAT := by
    refine ⟨fun q => asCNF q.1,asCNF_poly.comp read,fun q => ?_⟩
    change Satisfiable q.1 ↔ (∀ c ∈ asCNF q.1,c.length ≤ 3) ∧ (asCNF q.1).Satisfiable
    exact ⟨fun h => ⟨asCNF_width q,(asCNF_exact q.1).mpr h⟩,fun h => (asCNF_exact q.1).mp h.2⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans fixed_reduction⟩

theorem P_eq_NP_of_fixed_solver (ask : FixedJob → Bool) (time : ComputableInPolyTime ask encFixed B)
    (correct : ∀ q,ask q = true ↔ Satisfiable q.1) {Input : Type} (enc : Input ↪ List Bool) :
    P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ toFixed) (time.comp toFixed_poly)
    (fun f => (correct (toFixed f)).trans (reduce_exact f)) enc

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFixedImage
