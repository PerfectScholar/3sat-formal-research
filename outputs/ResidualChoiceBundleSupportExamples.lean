import ResidualChoiceBundleSupportNative
import ResidualChoiceBundleInterfaceExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Support

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair Cslib.Logic.PL
open Interface (Cell)
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch_exact)

set_option maxRecDepth 8192 in
private theorem old_nine_empty :
    (normalize (family Interface.escapeInput)).any (fun a => a.2.isEmpty) = true := by
  have fixed : normalize (family Interface.escapeInput) = step^[2] (family Interface.escapeInput) := by
    rw [Interface.table_escape,normalize]
    apply Interface.normalizeBy_eq_fixed (n := 2)
    · rfl
    · decide +kernel
    · decide +kernel
  rw [fixed,Interface.table_escape]
  decide +kernel

set_option maxRecDepth 8192 in
theorem earlier_obstructions_have_empty_menu :
    (normalize (family failInput)).any (fun a => a.2.isEmpty) = true ∧
      (normalize (family Interface.escapeInput)).any (fun a => a.2.isEmpty) = true := by
  refine ⟨?_,old_nine_empty⟩
  have reached : normalize (family failInput) = step^[2] (family failInput) := by
    unfold normalize
    apply Interface.normalizeBy_eq_fixed (n := 2)
    · rfl
    · decide +kernel
    · decide +kernel
  rw [reached]
  decide +kernel

private def c (n : Nat) : Color := Sum.inl n

private def escapeCNF : CNF Nat :=
  [[(2,false),(3,true)],
   [(2,false),(9,true)],
   [(9,false),(8,true)],
   [(4,false),(5,false)],
   [(3,false),(6,true)],
   [(2,true),(1,false)],
   [(1,true),(4,true)],
   [(3,false),(8,false),(6,false)],
   [(4,false),(10,true)],
   [(10,false),(7,false),(5,true)],
   [(1,true),(7,true)]]

def escapeInput : Input := labeled escapeCNF

private theorem escape_shape : Shape escapeInput := by
  apply labeled_shape
  · simp [escapeCNF]
  · intro v
    by_cases small : v < 11
    · interval_cases v <;> decide +kernel
    · have vars : escapeCNF.vars = [2,3,2,9,9,8,4,5,3,6,2,1,1,4,3,8,6,4,10,10,7,5,1,7] := by decide +kernel
      rw [vars]
      have absent : v ∉ ([2,3,2,9,9,8,4,5,3,6,2,1,1,4,3,8,6,4,10,10,7,5,1,7] : List Nat) := by
        intro present
        simp only [List.mem_cons,List.not_mem_nil,or_false] at present
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

private theorem escape_separated : SeparateRows.Separated escapeInput := by
  have once : ((Coverage.endpoints escapeInput).map Prod.fst).Nodup := by decide +kernel
  intro v w eq first second
  exact List.inj_on_of_nodup_map once ((Coverage.endpoints_exact v).mpr first)
    ((Coverage.endpoints_exact w).mpr second) eq

private def witness : Targets OptionLabel :=
  [(0,((0,0),c 2)),(7,((7,0),c 3)),(1,((1,1),c 9)),(6,((6,1),c 4)),(2,((2,1),c 8)),(4,((4,1),c 6)),(5,((5,1),c 1)),(3,((3,1),c 5)),(8,((8,1),c 10)),(9,((9,1),c 7))]

private theorem measured : measure escapeInput 11 = some 1 := by
  have valid : verifyTargets escapeInput witness = true := by decide +kernel
  obtain ⟨m,_,size⟩ := decoded_matching escape_shape valid
  have count : m.colors.card = 10 := size
  let colors := (escapeInput.2.map Prod.snd).toFinset
  have palette : colors.card = 10 := by decide +kernel
  have largest (other : Matching (system escapeInput escape_shape)) : other.colors.card ≤ m.colors.card := by
    have subset : other.colors ⊆ colors := by
      intro t used
      let key : {t // t ∈ other.colors} := ⟨t,used⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨other.option key,(other.offered key).2.1,other.correct key⟩)
    simpa only [palette,count] using Finset.card_le_card subset
  rw [measure_exact escape_shape m largest 11,count]
  rfl

def checkMatch (board : Lists) (picked : List Choice) : Bool :=
  (picked.length == board.length) && distinctList picked &&
    (board.zip picked).all (fun a => a.1.contains a.2)

theorem checkMatch_sound {board : Lists} {picked : List Choice}
    (ok : checkMatch board picked = true) : Matchable board := by
  have passes : (picked.length = board.length ∧ picked.Nodup) ∧
      ∀ a ∈ board.zip picked, a.2 ∈ a.1 := by
    simpa only [checkMatch,Bool.and_eq_true,beq_iff_eq,distinctList,List.nodup_iff_length_dedup_eq,
      List.all_eq_true,List.contains_iff_mem] using ok
  let pick (i : Fin board.length) := picked[i.val]'(passes.1.1.symm ▸ i.isLt)
  refine ⟨pick,fun i j eq => Fin.ext (passes.1.2.eq_of_getElem_eq _ _ eq),?_⟩
  intro i
  have valid : i.val < (board.zip picked).length := by simp [List.length_zip,passes.1.1,i.isLt]
  exact passes.2 _ (by simpa only [List.getElem_zip] using (List.getElem_mem (l := board.zip picked) valid))

private def label (n : Nat) : Choice := if n = 0 then ticket 0 else code (c n)

private def deletionWitnesses : List (List Nat) :=
  [[0,9,8,5,6,2,4,3,10,7,1],
   [3,0,9,5,6,2,4,8,10,7,1],
   [3,9,0,5,6,2,4,8,10,7,1],
   [2,9,8,0,6,1,4,3,10,5,7],
   [3,9,8,5,0,2,4,6,10,7,1],
   [2,9,8,5,6,0,4,3,10,7,1],
   [2,9,8,5,6,1,0,3,4,10,7],
   [3,9,8,5,6,2,4,0,10,7,1],
   [2,9,8,5,6,1,4,3,0,10,7],
   [2,9,8,5,6,1,4,3,10,0,7],
   [2,9,8,5,6,1,4,3,10,7,0]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12288 in
private theorem escape_core : HallProbe.Induced.CoreOnly escapeInput := by
  have validates : ((List.range 11).zip deletionWitnesses).all (fun p =>
      checkMatch (HallProbe.replaced escapeInput 0 p.1) (p.2.map label)) = true := by decide +kernel
  have indices : (((List.range 11).zip deletionWitnesses).map Prod.fst) = List.range 11 := by
    decide +kernel
  intro i
  have member : i.val ∈ List.range 11 := List.mem_range.mpr i.isLt
  obtain ⟨p,listed,key⟩ := List.mem_map.mp (indices.symm ▸ member)
  have matchFor := checkMatch_sound (List.all_eq_true.mp validates p listed)
  unfold HallProbe.fullCore
  have value : measure escapeInput escapeInput.1.1.length = some 1 := measured
  rw [value]
  change i.val ∈ HallProbe.core escapeInput 1
  simp only [HallProbe.core,Nat.one_ne_zero,ite_false,List.mem_filter,Nat.sub_self]
  exact ⟨member,(decideMatch_exact _).mpr (key ▸ matchFor)⟩

private def raw : Family :=
  [((0,some 1),[[c 2],[c 9,c 2],[c 2,c 3],[c 9,c 3]]),
   ((3,some 8),[[c 4],[c 4,c 10],[c 4,c 5],[c 10,c 5]]),
   ((4,some 7),[[c 3],[c 3,c 8],[c 3,c 6],[c 8,c 6]]),
   ((6,some 10),[[c 1],[c 1,c 7],[c 4,c 1],[c 4,c 7]]),
   ((2,none),[[c 9],[c 8]]),
   ((5,none),[[c 2],[c 1]]),
   ((9,none),[[c 10],[c 7],[c 5]])]

private def a : Cell := ((0,some 1),[[c 2],[c 9,c 3]])
private def b : Cell := ((3,some 8),[[c 4],[c 10,c 5]])
private def d : Cell := ((4,some 7),[[c 3],[c 8]])
private def e : Cell := ((6,some 10),[[c 1],[c 4,c 7]])
private def x : Cell := ((2,none),[[c 9],[c 8]])
private def y : Cell := ((5,none),[[c 2],[c 1]])
private def z : Cell := ((9,none),[[c 10],[c 7],[c 5]])

def settled : Family := [a,b,d,e,x,y,z]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
private theorem table : family escapeInput = raw := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem fixed_table : normalize (family escapeInput) = settled := by
  rw [table,normalize]
  apply Interface.normalizeBy_eq_fixed (n := 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem settled_rejects : ¬ Packable settled := by
  rintro ⟨pick,chosen,apart⟩
  have avoid (u v : Cell) (hu : u ∈ settled) (hv : v ∈ settled) (distinct : u.1 ≠ v.1)
      (color : Color) (used : color ∈ pick u.1) (other : color ∈ pick v.1) : False :=
    (List.disjoint_left.mp (apart u hu v hv distinct)) used other
  have pa : pick a.1 = [c 2] ∨ pick a.1 = [c 9,c 3] := by
    have h : pick a.1 ∈ [[c 2],[c 9,c 3]] := chosen a (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have pb : pick b.1 = [c 4] ∨ pick b.1 = [c 10,c 5] := by
    have h : pick b.1 ∈ [[c 4],[c 10,c 5]] := chosen b (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have pd : pick d.1 = [c 3] ∨ pick d.1 = [c 8] := by
    have h : pick d.1 ∈ [[c 3],[c 8]] := chosen d (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have pe : pick e.1 = [c 1] ∨ pick e.1 = [c 4,c 7] := by
    have h : pick e.1 ∈ [[c 1],[c 4,c 7]] := chosen e (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have px : pick x.1 = [c 9] ∨ pick x.1 = [c 8] := by
    have h : pick x.1 ∈ [[c 9],[c 8]] := chosen x (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have py : pick y.1 = [c 2] ∨ pick y.1 = [c 1] := by
    have h : pick y.1 ∈ [[c 2],[c 1]] := chosen y (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have pz : pick z.1 = [c 10] ∨ pick z.1 = [c 7] ∨ pick z.1 = [c 5] := by
    have h : pick z.1 ∈ [[c 10],[c 7],[c 5]] := chosen z (by simp [settled])
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  have two : pick a.1 = [c 2] := by
    rcases pa with yes | large
    · exact yes
    · rcases pd with third | eighth
      · exact (avoid a d (by simp [settled]) (by simp [settled]) (by decide) (c 3)
          (by rw [large]; decide) (by rw [third]; decide)).elim
      · rcases px with ninth | eighth'
        · exact (avoid a x (by simp [settled]) (by simp [settled]) (by decide) (c 9)
            (by rw [large]; decide) (by rw [ninth]; decide)).elim
        · exact (avoid x d (by simp [settled]) (by simp [settled]) (by decide) (c 8)
            (by rw [eighth']; decide) (by rw [eighth]; decide)).elim
  have one : pick e.1 = [c 1] := by
    rcases pe with yes | large
    · exact yes
    · rcases pb with fourth | other
      · exact (avoid e b (by simp [settled]) (by simp [settled]) (by decide) (c 4)
          (by rw [large]; decide) (by rw [fourth]; decide)).elim
      · rcases pz with tenth | seventh | fifth
        · exact (avoid b z (by simp [settled]) (by simp [settled]) (by decide) (c 10)
            (by rw [other]; decide) (by rw [tenth]; decide)).elim
        · exact (avoid e z (by simp [settled]) (by simp [settled]) (by decide) (c 7)
            (by rw [large]; decide) (by rw [seventh]; decide)).elim
        · exact (avoid b z (by simp [settled]) (by simp [settled]) (by decide) (c 5)
            (by rw [other]; decide) (by rw [fifth]; decide)).elim
  rcases py with usesTwo | usesOne
  · exact avoid a y (by simp [settled]) (by simp [settled]) (by decide) (c 2)
      (by rw [two]; decide) (by rw [usesTwo]; decide)
  · exact avoid e y (by simp [settled]) (by simp [settled]) (by decide) (c 1)
      (by rw [one]; decide) (by rw [usesOne]; decide)

theorem pairwise_support_is_incomplete_on_full_core :
    Shape escapeInput ∧ SeparateRows.Separated escapeInput ∧ HallProbe.Induced.CoreOnly escapeInput ∧
      (split (family escapeInput)).length = 1 ∧
      (normalize (family escapeInput)).all (fun a => !a.2.isEmpty) = true ∧
      (normalize (family escapeInput)).any (fun a => decide (3 ≤ a.2.length)) = true ∧
      prune (normalize (family escapeInput)) = normalize (family escapeInput) ∧
      ¬ HasTransversal escapeInput.1 := by
  have unique : ((family escapeInput).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup escapeInput
  have grouped := wellGrouped_aligned escape_shape (labeled_aligned _) escape_separated
  have rejects (yes : HasTransversal escapeInput.1) : False := by
    have packed := (family_exact escape_shape grouped).mpr yes
    exact settled_rejects (fixed_table ▸ (normalize_exact unique).mpr packed)
  refine ⟨escape_shape,escape_separated,escape_core,?_,?_,?_,(normalize_support _).2,rejects⟩
  · rw [split,fixed_table]
    decide +kernel
  · rw [fixed_table]
    decide +kernel
  · rw [fixed_table]
    decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Support
