import ResidualChoiceBundleOrdinalCapacityNative
import ResidualChoiceBundleCompiledPigeonCheck

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Ordinal

open ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open CompiledPigeon (source main partition prepared_eq)
open Interface (Cell)

private def traceIndices : List (Nat × Nat × Nat) :=
  [(69,12,7),(10,13,71),(69,10,6),(11,8,50),(52,11,4),(69,52,5),(62,36,19),
   (34,37,84),(62,34,18),(35,32,92),(53,33,27),(53,35,16),(62,53,17),(62,69,26),
   (70,22,35),(70,20,11),(21,18,73),(16,19,52),(16,21,9),(70,16,10),(63,46,32),
   (63,44,23),(45,42,80),(40,43,90),(40,45,21),(63,40,22),(41,57,29),(17,41,28),
   (63,17,20),(63,70,8),(71,6,33),(71,4,3),(5,2,69),(0,3,48),(0,5,1),
   (71,0,2),(64,30,30),(64,28,15),(29,26,88),(24,27,94),(24,29,13),(64,24,14),
   (25,49,25),(1,25,24),(64,1,12),(64,71,0),(112,86,43),(84,87,82),(112,84,42),
   (85,189,93),(35,85,92),(112,35,41),(62,112,17),(42,45,80),(63,42,22),(113,96,56),
   (160,97,46),(113,160,47),(161,186,45),(43,187,90),(43,161,91),(113,43,78),(63,113,21),
   (26,29,88),(64,26,14),(114,80,54),(176,81,38),(114,176,39),(177,194,37),(27,195,94),
   (27,177,95),(114,27,86),(64,114,13),(155,129,64),(127,130,83),(155,127,63),(128,173,85),
   (37,128,84),(155,37,62),(62,155,18),(156,139,77),(162,140,67),(156,162,68),(163,166,66),
   (45,167,80),(45,163,81),(156,45,79),(63,156,22),(157,123,75),(178,124,59),(157,178,60),
   (179,182,58),(29,183,88),(29,179,89),(157,29,87),(64,157,14),(69,62,26),(70,63,8),
   (71,64,0),(82,85,93),(112,82,41),(83,103,51),(83,11,50),(69,83,5),(69,112,40),
   (113,94,47),(95,92,78),(90,93,91),(90,95,45),(113,90,46),(149,23,10),(70,149,11),
   (150,106,9),(91,107,53),(91,150,52),(70,91,73),(70,113,44),(114,78,39),(79,76,86),
   (74,77,95),(74,79,37),(114,74,38),(141,7,2),(71,141,3),(142,98,1),(75,99,49),
   (75,142,48),(71,75,69),(71,114,36),(125,128,85),(155,125,62),(126,146,72),(126,13,71),
   (69,126,6),(69,155,61),(156,137,68),(138,135,79),(133,136,81),(133,138,66),(156,133,67),
   (134,150,74),(134,21,73),(70,134,10),(70,156,65),(157,121,60),(122,119,87),(117,120,89),
   (117,122,58),(157,117,59),(118,142,70),(118,5,69),(71,118,2),(71,157,57),(112,62,17),
   (113,63,21),(114,64,13),(112,69,40),(113,70,44),(114,71,36),(112,168,42),(169,130,83),
   (155,169,63),(112,155,82),(138,161,79),(95,138,78),(156,95,67),(113,156,46),(122,177,87),
   (79,122,86),(157,79,59),(114,157,38),(155,62,18),(156,63,22),(157,64,14),(155,69,61),
   (156,70,65),(157,71,57),(155,112,82),(156,113,46),(157,114,38)]

private def defaultOffer : Offer := ((0,none),[])

private def defaultCell : Cell := ((0,none),[])

def trace : List Rule :=
  let catalogue := (main.flatMap offers).toArray
  let cells := main.toArray
  traceIndices.map (fun i =>
    ((catalogue.getD i.1 defaultOffer,catalogue.getD i.2.1 defaultOffer),cells.getD i.2.2 defaultCell))

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 29000 in
theorem trace_verified : checkTrace main trace = true := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private theorem collision_table_verified : restrict main 3 (trace.map Prod.fst) true = true := by
  decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 20000 in
theorem three_offer_groups_have_disjoint_original_palettes :
    (widthCells main 3).all (fun a => (widthCells main 3).all (fun b =>
      (a.1 == b.1) || Support.compatible a.2.flatten b.2.flatten)) = true := by
  decide +kernel

theorem compiled_main_rejected : reject 3 (close main) = true :=
  traced_reject trace_verified collision_table_verified

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem compiled_pigeon_rejected : rejectThreeSAT source = true := by
  have same : (close main).1 = main := iterate_fst (main,initial main) _
  have widthSeen : 3 ∈ (close main).1.map (fun a => a.2.length) := by
    rw [same]
    decide +kernel
  have trigger : rejectAny (close main) = true :=
    List.any_eq_true.mpr ⟨3,widthSeen,compiled_main_rejected⟩
  unfold rejectThreeSAT
  rw [prepared_eq]
  have listed : main ∈ partition := by simp [partition]
  exact List.any_eq_true.mpr ⟨close main,List.mem_map_of_mem listed,trigger⟩

theorem compiled_pigeon_separates_tests :
    (prepare (family (HallProbe.Induced.fromThreeSAT source))).all passes = true ∧
      rejectThreeSAT source = true :=
  ⟨CompiledPigeon.compiled_pigeon_false_acceptance.2,compiled_pigeon_rejected⟩

def twoCopies (choices : List (Bundle × Bundle)) : List Bundle :=
  choices.flatMap (fun p => [p.1,p.2])

def load (choices : List (Bundle × Bundle)) (c : Color) : Nat :=
  ((twoCopies choices).filter (fun b => b.contains c)).length

def HalfIntegral (cells : Family) : Prop :=
  ∃ choices : List (Bundle × Bundle),
    choices.length = cells.length ∧
    (∀ p ∈ cells.zip choices, p.2.1 ∈ p.1.2 ∧ p.2.2 ∈ p.1.2) ∧
    ∀ c : Color, load choices c ≤ 2

private def halfIndices : List (Nat × Nat) :=
  [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]

private def halfChoices : List (Bundle × Bundle) :=
  (main.zip halfIndices).map (fun (a,ij) => (a.2.getD ij.1 [],a.2.getD ij.2 []))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem original_colors_have_half_integral_packing : HalfIntegral main := by
  have size : halfChoices.length = main.length := by decide +kernel
  have menus : (main.zip halfChoices).all (fun p =>
      p.1.2.contains p.2.1 && p.1.2.contains p.2.2) = true := by decide +kernel
  have bounds : ((twoCopies halfChoices).flatten.dedup).all
      (fun c => decide (load halfChoices c ≤ 2)) = true := by decide +kernel
  refine ⟨halfChoices,size,?_,?_⟩
  · intro p listed
    simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp menus p listed
  · intro c
    by_cases contained : c ∈ (twoCopies halfChoices).flatten
    · exact of_decide_eq_true (List.all_eq_true.mp bounds c (List.mem_dedup.mpr contained))
    · have none : (twoCopies halfChoices).filter (fun b => b.contains c) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb yes
        exact contained (List.mem_flatten.mpr ⟨b,hb,List.contains_iff_mem.mp yes⟩)
      rw [load,none]
      decide

def demoPalette : List Bundle := [[Sum.inl 1],[Sum.inl 2],[Sum.inl 3]]

def reversedFirstPair : List Bundle := [[Sum.inl 2],[Sum.inl 1],[Sum.inl 3]]

def demo (last : List Bundle) : Family :=
  [((0,none),demoPalette),((1,none),demoPalette),((2,none),demoPalette)] ++ [((3,none),last)]

private theorem demo_permutation {a b : List Bundle} (same : a.Perm b) (ls : Links) :
    Satisfies (demo a) ls → Satisfies (demo b) ls := by
  rintro ⟨pick,offered,connected⟩
  have locate (new : Cell) (live : new ∈ demo b) :
      ∃ old ∈ demo a, old.1 = new.1 ∧ old.2.Perm new.2 := by
    simp only [demo,List.mem_append,List.mem_singleton] at live
    rcases live with common | last
    · exact ⟨new,List.mem_append_left _ common,rfl,List.Perm.refl _⟩
    · subst new
      exact ⟨((3,none),a),by simp [demo],rfl,same⟩
  refine ⟨pick,?_,?_⟩
  · intro new seen
    obtain ⟨old,prior,key,perm⟩ := locate new seen
    exact perm.subset (key ▸ offered old prior)
  · intro x seen y found distinct
    obtain ⟨oldX,priorX,keyX,_⟩ := locate x seen
    obtain ⟨oldY,priorY,keyY,_⟩ := locate y found
    have different : oldX.1 ≠ oldY.1 := by simpa only [keyX,keyY] using distinct
    simpa only [keyX,keyY] using connected oldX priorX oldY priorY different

theorem ordinal_test_is_order_sensitive :
    let ls := initial (demo demoPalette)
    rejectAny (demo demoPalette,ls) = true ∧
      rejectAny (demo reversedFirstPair,ls) = false ∧
      ¬ Satisfies (demo reversedFirstPair) ls := by
  let ls := initial (demo demoPalette)
  have first : rejectAny (demo demoPalette,ls) = true := by decide +kernel
  have second : rejectAny (demo reversedFirstPair,ls) = false := by decide +kernel
  have same : reversedFirstPair.Perm demoPalette := by
    exact List.Perm.swap _ _ _
  exact ⟨first,second,fun sat => rejectAny_sound first (demo_permutation same ls sat)⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Ordinal
