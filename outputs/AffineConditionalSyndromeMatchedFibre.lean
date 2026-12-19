import AffineConditionalSyndromeOccurrence
import ResidualSemanticSupportChoiceMatchingLayout

/-! A matching of clause positions to different variables supplies every occurrence syndrome. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre

open Cslib Cslib.BitString Cslib.Logic.PL
open Occurrence
open CanonicalResidual.SemanticSupport

def key (m : Mark) : Nat × Nat := (m.1,m.2.1)

def keyAt (f : CNF Nat) (i : Fin (marks f).length) : Nat × Nat := key (marks f)[i.val]

theorem keys_nodup (f : CNF Nat) : ((marks f).map key).Nodup := by
  have form : (marks f).map key = f.zipIdx.flatMap (fun p =>
      (p.1.zipIdx.map Prod.snd).map (Prod.mk p.2)) := by
    simp only [marks,key,List.map_flatMap,List.map_map,Function.comp_def]
  rw [form,List.nodup_flatMap]
  constructor
  · intro p _
    apply (List.nodup_zipIdx_map_snd p.1).map
    intro a b h
    exact congrArg Prod.snd h
  · have sep := List.nodup_zipIdx_map_snd f
    change ((f.zipIdx.map Prod.snd).Pairwise (· ≠ ·)) at sep
    rw [List.pairwise_map] at sep
    apply sep.imp
    intro a b diff
    apply List.disjoint_left.mpr
    intro row ha hb
    obtain ⟨i,_,hi⟩ := List.mem_map.mp ha
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hb
    exact diff (congrArg Prod.fst (hi.trans hj.symm))

theorem keyAt_injective (f : CNF Nat) : Function.Injective (keyAt f) := by
  intro i j same
  have hi : i.val < ((marks f).map key).length := by simp
  have hj : j.val < ((marks f).map key).length := by simp
  have equal : ((marks f).map key)[i.val] = ((marks f).map key)[j.val] := by
    simpa only [List.getElem_map,keyAt] using same
  exact Fin.ext ((keys_nodup f).getElem_inj_iff.mp equal)

abbrev Shift := Nat × Nat → Bool

theorem offsets_cover (f : CNF Nat) (z : Word (marks f).length) :
    ∃ offset : Shift, ∀ i : Fin (marks f).length, offset (keyAt f i) = z i := by
  classical
  let d (j : Nat × Nat) := if h : ∃ i, keyAt f i = j then z (Classical.choose h) else false
  refine ⟨d,fun i => ?_⟩
  have existsI : ∃ j, keyAt f j = keyAt f i := ⟨i,rfl⟩
  change (if h : ∃ j, keyAt f j = keyAt f i then z (Classical.choose h) else false) = z i
  rw [dite_eq_left existsI]
  exact congrArg z (keyAt_injective f (Classical.choose_spec existsI))

private def readSlot (offset : Shift) (a : Nat → Bool) (c : Clause Nat) (j k : Nat) : Bool :=
  ((c[k]?.map (fun l => a l.1 + offset (j,k))).getD false)

private def assignmentMask (offset : Shift) (a : Nat → Bool) (c : Clause Nat) (j : Nat) : Bits :=
  [readSlot offset a c j 0,readSlot offset a c j 1,readSlot offset a c j 2]

private theorem mask_listed (d : Shift) (a : Nat → Bool) (c : Clause Nat) (j : Nat) :
    assignmentMask d a c j ∈ patterns := by
  unfold assignmentMask
  cases readSlot d a c j 0 <;> cases readSlot d a c j 1 <;> cases readSlot d a c j 2 <;> decide +kernel

private theorem mask_read {d : Shift} {a : Nat → Bool} {c : Clause Nat} {j k : Nat}
    {l : Literal Nat} (width : c.length ≤ 3) (used : (l,k) ∈ c.zipIdx) :
    (assignmentMask d a c j).getD k false = a l.1 + d (j,k) := by
  have where_ := List.mk_mem_zipIdx_iff_getElem?.mp used
  have small : k < 3 := ((List.getElem?_eq_some_iff.mp where_).choose).trans_le width
  have read : readSlot d a c j k = a l.1 + d (j,k) := by simp [readSlot,where_]
  rw [← read]
  interval_cases k <;> rfl

private theorem cancel_left (x y : Bool) : x + (x+y) = y := by cases x <;> cases y <;> rfl
private theorem cancel_right (x y : Bool) : (x+y)+y = x := by cases x <;> cases y <;> rfl

theorem offset_assignment_realizes (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3)
    (d : Shift) (a : Nat → Bool)
    (satisfies : ∀ c j, (c,j) ∈ f.zipIdx → ∃ l k, (l,k) ∈ c.zipIdx ∧ a l.1 + d (j,k) = l.2) :
    (fun i => d (keyAt f i)) ∈ choices (marks f).length (variableBlocks f ++ clauseBlocks f) := by
  let m := (marks f).length
  let pick (j : Nat) := assignmentMask d a (f[j]?.getD []) j
  let x : Word m := fun i => a (marks f)[i.val].2.2.1
  let y : Word m := fun i => clauseRead (marks f)[i.val] (pick (marks f)[i.val].1)
  have onRow (c : Clause Nat) (j : Nat) (hc : (c,j) ∈ f.zipIdx) :
      pick j = assignmentMask d a c j := by simp [pick,List.mk_mem_zipIdx_iff_getElem?.mp hc]
  have inFormula (c : Clause Nat) (j : Nat) (hc : (c,j) ∈ f.zipIdx) : c ∈ f :=
    List.mem_iff_getElem?.mpr ⟨j,List.mk_mem_zipIdx_iff_getElem?.mp hc⟩
  rw [choices_append]
  refine ⟨x,(variables_exact f x).mpr ⟨a,fun _ => rfl⟩, y, (clauses_exact f y).mpr ⟨pick,?_,fun _ => rfl⟩,?_⟩
  · intro c j used
    obtain ⟨l,k,onClause,success⟩ := satisfies c j used
    rw [onRow c j used]
    exact List.mem_filter.mpr ⟨mask_listed d a c j,legal_witness.mpr
      ⟨l,k,onClause,(mask_read (width c (inFormula c j used)) onClause).trans success⟩⟩
  · funext i
    have used : (marks f)[i.val] ∈ marks f := List.getElem_mem i.isLt
    rcases read : (marks f)[i.val] with ⟨j,k,l⟩
    rw [read] at used
    obtain ⟨c,hc,hl⟩ := mark_iff.mp used
    change a (marks f)[i.val].2.2.1 + clauseRead (marks f)[i.val] (pick (marks f)[i.val].1) =
      d (key (marks f)[i.val])
    rw [read,onRow c j hc]
    change a l.1 + (assignmentMask d a c j).getD k false = d (j,k)
    rw [mask_read (width c (inFormula c j hc)) hl,cancel_left]

def HasRepresentatives (f : CNF Nat) : Prop :=
  ∃ select : Fin f.length → Nat, Function.Injective select ∧
    ∀ i, select i ∈ f[i.val].map Prod.fst

theorem representatives_realize_all {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3)
    (matched : HasRepresentatives f) (z : Word (marks f).length) :
    z ∈ choices (marks f).length (variableBlocks f ++ clauseBlocks f) := by
  classical
  obtain ⟨d,agrees⟩ := offsets_cover f z
  obtain ⟨select,unique,listed⟩ := matched
  have literalAt (i : Fin f.length) :
      ∃ (l : Literal Nat) (k : Nat), (l,k) ∈ f[i.val].zipIdx ∧ l.1 = select i := by
    obtain ⟨l,has,name⟩ := List.mem_map.mp (listed i)
    obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp has
    exact ⟨l,k,List.mk_mem_zipIdx_iff_getElem?.mpr atK,name⟩
  choose lit pos atPos isName using literalAt
  let required (i : Fin f.length) := (lit i).2 + d (i.val,pos i)
  let a (v : Nat) : Bool := if h : ∃ i, select i = v then required (Classical.choose h) else false
  have fixed (i : Fin f.length) : a (select i) = required i := by
    have source : ∃ j, select j = select i := ⟨i,rfl⟩
    change (if h : ∃ j, select j = select i then required (Classical.choose h) else false) = required i
    rw [dite_eq_left source]
    exact congrArg required (unique (Classical.choose_spec source))
  have model : ∀ c j, (c,j) ∈ f.zipIdx →
      ∃ l k, (l,k) ∈ c.zipIdx ∧ a l.1 + d (j,k) = l.2 := by
    intro c j used
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp used)
    let i : Fin f.length := ⟨j,inside⟩
    have listed : (lit i,pos i) ∈ c.zipIdx := eq ▸ atPos i
    refine ⟨lit i,pos i,listed,?_⟩
    rw [isName i,fixed i]
    exact cancel_right _ _
  have all := offset_assignment_realizes f width d a model
  exact (funext agrees) ▸ all

def label (v : Nat) : ChoiceMatching.Choice := (0,v,false)

def menus (f : CNF Nat) : ChoiceMatching.Lists :=
  f.map fun c => c.map (fun l => label l.1)

def matched (f : CNF Nat) : Bool := ChoiceMatching.decideMatch (menus f)

theorem matched_exact (f : CNF Nat) : matched f = true ↔ HasRepresentatives f := by
  rw [matched,ChoiceMatching.decideMatch_exact]
  let hlen : (menus f).length = f.length := List.length_map _
  let into (i : Fin f.length) := i.cast hlen.symm
  let back (i : Fin (menus f).length) := i.cast hlen
  have menuAt (i : Fin (menus f).length) : (menus f)[i.val] = f[(back i).val].map (fun l => label l.1) :=
    List.getElem_map ..
  constructor
  · rintro ⟨pick,unique,used⟩
    have source (i : Fin f.length) : ∃ l ∈ f[i.val], label l.1 = pick (into i) := by
      have present := used (into i)
      rw [menuAt] at present
      exact List.mem_map.mp present
    choose lit here equal using source
    refine ⟨fun i => (lit i).1,?_,fun i => List.mem_map_of_mem (here i)⟩
    intro i j same
    have picks : pick (into i) = pick (into j) :=
      (equal i).symm.trans ((congrArg label same).trans (equal j))
    exact Fin.ext (congrArg (fun k : Fin (menus f).length => k.val) (unique picks))
  · rintro ⟨select,unique,used⟩
    refine ⟨fun i => label (select (back i)),?_,?_⟩
    · intro i j same
      have names : select (back i) = select (back j) := congrArg (fun c : ChoiceMatching.Choice => c.2.1) same
      exact Fin.ext (congrArg (fun k : Fin f.length => k.val) (unique names))
    · intro i
      rw [menuAt]
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp (used (back i))
      exact List.mem_map.mpr ⟨l,hl,congrArg label eq⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre
