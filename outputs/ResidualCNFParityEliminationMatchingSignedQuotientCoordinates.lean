import ResidualCNFParityEliminationMatchingSignedQuotientImage

/-! The rows of the signed quotient are a signed renaming of the guarded source rows. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open ChoicePair (Choice Domain offer options)
open SignedPropagationSubstitution (Substitution signedValue)

local notation "renameLit" => SignedPropagationSubstitution.rename

set_option maxHeartbeats 920000
set_option maxRecDepth 12500

private theorem slice_options {ds : List Domain} (unique : (ds.map Prod.snd).Nodup)
    {d : Domain} (used : d ∈ ds) :
    (options ds).filter (fun a => a.1 == d.2) = d.1.map (offer d) := by
  unfold options
  rw [List.filter_flatMap]
  induction ds with
  | nil => contradiction
  | cons c tail ih =>
    have nd := List.nodup_cons.mp unique
    have head := List.mem_cons.mp used
    rcases head with rfl | later
    · have gone : (tail.flatMap fun e : Domain => (e.1.map (offer e)).filter
          (fun a => a.1 == d.2)) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro e he
        have wrong : e.2 ≠ d.2 := fun same => nd.1 (same ▸ List.mem_map_of_mem he)
        simp [List.filter_map,offer,Function.comp_def,beq_eq_false_iff_ne.mpr wrong]
      rw [List.flatMap_cons,gone,List.append_nil]
      simp [offer,List.filter_map,Function.comp_def]
    · have wrong : c.2 ≠ d.2 := fun same => nd.1 (same ▸ List.mem_map_of_mem later)
      have rest := ih nd.2 later
      rw [List.flatMap_cons,rest]
      simp [offer,List.filter_map,Function.comp_def,beq_eq_false_iff_ne.mpr wrong]

def outputRow (f : ParityCNF) (i : Fin (liveMenus f).length) : Clause Nat :=
  rowLiterals (signedTags (labelFrame f) (pool f)) ((liveMenus f)[i.val],i.val)

theorem outputRow_read (f : ParityCNF) (i : Fin (liveMenus f).length) :
    outputRow f i = ((liveMenus f)[i.val]).map
      (fun l => projected (labelFrame f) (pool f) (i.val,l)) := by
  have indices : (((liveMenus f).zipIdx).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  have slice := slice_options indices (ChoiceMatching.at_zip (liveMenus f) i)
  change ((signedTags (labelFrame f) (options (liveMenus f).zipIdx)).filter _).map Prod.snd = _
  simp only [signedTags,ChoiceMatching.tags,List.map_map,List.filter_map,Function.comp_def,orient]
  change (((options (liveMenus f).zipIdx).filter (fun a => a.1 == i.val)).map
    (projected (labelFrame f) (pool f))) = _
  rw [slice,List.map_map]
  rfl

theorem outputRow_member {f : ParityCNF} {r : Clause Nat} :
    r ∈ formula f ↔ ∃ i : Fin (liveMenus f).length, outputRow f i = r := by
  constructor
  · intro found
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp found
    obtain ⟨bound,read⟩ := ChoiceMatching.read_zip hd
    refine ⟨⟨d.2,bound⟩,?_⟩
    have index : ((liveMenus f)[d.2],d.2) = d := Prod.ext read rfl
    simp only [outputRow,index]
  · rintro ⟨i,rfl⟩
    exact List.mem_map_of_mem (ChoiceMatching.at_zip (liveMenus f) i)

private theorem variable_slot {f : CNF Nat} (w : WidthThree f) {x : Nat} (used : x ∈ f.vars) :
    ∃ i, ∃ j : SlotIndex w i, (sourceLit w i j).1 = x := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨row,slot,_,read⟩ := literal_lift w ⟨i,hi⟩ lit
  exact ⟨row,slot,congrArg Prod.fst read⟩

abbrev projectedSlot {f : CNF Nat} (w : WidthThree f) (i : MenuIndex f) (j : SlotIndex w i) :=
  projected (labelFrame (guarded f)) (pool (guarded f)) (sourceChoice w i j)

private theorem projected_owner {f : CNF Nat} (w : WidthThree f) (i : MenuIndex f) (j : SlotIndex w i) :
    variableAt f (projectedSlot w i j).1 = (sourceLit w i j).1 := by
  rw [projectedSlot,projected_name]
  exact source_label_decodes w i j

noncomputable def coordinates {f : CNF Nat} (w : WidthThree f) : Substitution Nat := fun x =>
  if used : x ∈ f.vars then
    let i := (variable_slot w used).choose
    let j := (variable_slot w used).choose_spec.choose
    ((projectedSlot w i j).1,(projectedSlot w i j).2 != (sourceLit w i j).2)
  else (x,false)

theorem coordinates_owner {f : CNF Nat} (w : WidthThree f) {x : Nat} (used : x ∈ f.vars) :
    variableAt f (coordinates w x).1 = x := by
  rw [coordinates,dite_eq_left used,projected_owner]
  exact (variable_slot w used).choose_spec.choose_spec

theorem coordinates_injective {f : CNF Nat} (w : WidthThree f) :
    Set.InjOn (fun x => (coordinates w x).1) {x | x ∈ f.vars} := by
  intro x hx y hy same
  exact (coordinates_owner w hx).symm.trans ((congrArg (variableAt f) same).trans (coordinates_owner w hy))

theorem projectedSlot_rename {f : CNF Nat} (w : WidthThree f)
    (cap : ∀ v, f.vars.count v ≤ 3) (clean : DistinctClauseNames f) (both : BothSigns f)
    (i : MenuIndex f) (j : SlotIndex w i) :
    projectedSlot w i j = renameLit (coordinates w) (sourceLit w i j) := by
  have appears : (sourceLit w i j).1 ∈ f.vars :=
    CNF.mem_vars.mpr ⟨_,List.getElem_mem (sourceRow w i).isLt,_,List.getElem_mem j.isLt⟩
  let q := (variable_slot w appears).choose
  let k := (variable_slot w appears).choose_spec.choose
  have same : (sourceLit w i j).1 = (sourceLit w q k).1 :=
    (variable_slot w appears).choose_spec.choose_spec.symm
  have label := source_same_label w cap clean both (i := i) (q := q) (j := j) (k := k) same
  obtain ⟨r,t,rep⟩ := source_of_choice w
    (label_present (table := labelFrame (guarded f)) (sourceChoice_mem w i j))
  have first := passage w clean (i := i) (j := j) (r := r) (t := t) rep.symm
  have second := passage w clean (i := q) (j := k) (r := r) (t := t) (label.symm.trans rep.symm)
  change (projectedSlot w i j).2 = _ at first
  change (projectedSlot w q k).2 = _ at second
  apply Prod.ext
  · simp only [SignedPropagationSubstitution.rename,coordinates,dite_eq_left appears]
    change (projectedSlot w i j).1 = (projectedSlot w q k).1
    rw [projectedSlot,projectedSlot,projected_name,projected_name,label]
  · simp only [SignedPropagationSubstitution.rename,coordinates,dite_eq_left appears]
    change (projectedSlot w i j).2 =
      signedValue (sourceLit w i j).2 ((projectedSlot w q k).2 != (sourceLit w q k).2)
    rw [first,second]
    cases (sourceLit w i j).2 <;> cases (sourceLit w q k).2 <;> cases (sourceLit w r t).2 <;> rfl

theorem outputRow_perm {f : CNF Nat} (w : WidthThree f)
    (cap : ∀ v, f.vars.count v ≤ 3) (clean : DistinctClauseNames f) (both : BothSigns f)
    (i : MenuIndex f) :
    (outputRow (guarded f) i).Perm (f[(sourceRow w i).val].map (renameLit (coordinates w))) := by
  let row := f[(sourceRow w i).val]
  let menu := (liveMenus (guarded f))[i.val]
  let read := fun l : Literal Nat => projected (labelFrame (guarded f)) (pool (guarded f)) (i.val,l)
  have permSlot (j : SlotIndex w i) : read (sourceChoice w i j).2 = renameLit (coordinates w) (sourceLit w i j) :=
    projectedSlot_rename w cap clean both i j
  have menuKeys : menu.Nodup := menu_nodup (guarded_ready w) (List.getElem_mem i.isLt)
  have originalNames : (row.map Prod.fst).Nodup := clean _ (List.getElem_mem (sourceRow w i).isLt)
  have sameSlot {j k : SlotIndex w i}
      (same : (sourceLit w i j).1 = (sourceLit w i k).1) : j = k := by
    have keys : (row.map Prod.fst)[j.val]'(by rw [List.length_map]; exact j.isLt) =
        (row.map Prod.fst)[k.val]'(by rw [List.length_map]; exact k.isLt) := by
      rw [List.getElem_map,List.getElem_map]
      exact same
    exact Fin.ext (originalNames.getElem_inj_iff.mp keys)
  have sourceKeys : (row.map (renameLit (coordinates w))).Nodup := by
    apply (List.nodup_map_iff_inj_on (originalNames.of_map Prod.fst)).mpr
    intro a ha b hb eq
    have liveA : a.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,List.getElem_mem (sourceRow w i).isLt,a.2,ha⟩
    have liveB : b.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,List.getElem_mem (sourceRow w i).isLt,b.2,hb⟩
    have points := congrArg (fun l : Literal Nat => l.1) eq
    change (coordinates w a.1).1 = (coordinates w b.1).1 at points
    exact List.inj_on_of_nodup_map originalNames ha hb (coordinates_injective w liveA liveB points)
  have outputKeys : (menu.map read).Nodup := by
    apply (List.nodup_map_iff_inj_on menuKeys).mpr
    intro a ha b hb eq
    obtain ⟨j,rfl⟩ := (menu_option_iff w i a).mp ha
    obtain ⟨k,rfl⟩ := (menu_option_iff w i b).mp hb
    have names := congrArg (fun l : Literal Nat => variableAt f l.1) eq
    change variableAt f (projectedSlot w i j).1 = variableAt f (projectedSlot w i k).1 at names
    rw [projected_owner,projected_owner] at names
    exact congrArg (fun z : SlotIndex w i => (sourceChoice w i z).2) (sameSlot names)
  rw [outputRow_read]
  change (menu.map read).Perm (row.map (renameLit (coordinates w)))
  apply (List.perm_ext_iff_of_nodup outputKeys sourceKeys).mpr
  intro l
  constructor
  · intro here
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp here
    obtain ⟨j,rfl⟩ := (menu_option_iff w i a).mp ha
    exact List.mem_map.mpr ⟨sourceLit w i j,List.getElem_mem j.isLt,(permSlot j).symm⟩
  · intro here
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp here
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    exact List.mem_map.mpr
      ⟨(sourceChoice w i ⟨j,hj⟩).2,(menu_option_iff w i _).mpr ⟨⟨j,hj⟩,rfl⟩,permSlot ⟨j,hj⟩⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
