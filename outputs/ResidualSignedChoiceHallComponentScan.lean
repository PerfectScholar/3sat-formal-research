import ResidualSignedChoiceHallRowComponents
import ResidualSignedChoiceCyclicSupportNative

/-! Count edges and rows using existing reachability scans on a supplied signed edge list. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents

open Cslib.Logic.PL Cslib.Complexity Relation
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows read read_records)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
  (reachable_exact directedFormula)

abbrev RowGraph := Nat × List (List Nat)

def Formed (g : RowGraph) : Prop :=
  ∀ edge ∈ g.2, edge.length = 2 ∧ edge.Nodup ∧ ∀ v ∈ edge,v < g.1

def links (edge : List Nat) : CyclicSupport.Edges :=
  edge.flatMap (fun v => edge.map (fun w => (v,w)))

def graph (g : RowGraph) : CyclicSupport.Graph :=
  (List.range g.1,(List.range g.1).map (fun v => (v,v)) ++ g.2.flatMap links)

def nodes (g : RowGraph) (reachable : Rows) (root : Nat) : List Nat :=
  (List.range g.1).filter (fun w => (read reachable (root,true)).contains (w,true))

def contained (rows : List Nat) (edge : List Nat) : Bool := edge.all rows.contains

def balanceCheck (g : RowGraph) (reachable : Rows) (root : Nat) : Bool :=
  let vs := nodes g reachable root
  decide ((g.2.filter (contained vs)).length ≤ vs.length)

def checks (g : RowGraph) : Bool :=
  let reachable := CyclicSupport.reachRows (graph g)
  (List.range g.1).all (balanceCheck g reachable)

def options (g : RowGraph) (e : Fin g.2.length) : Finset (Fin g.1) :=
  Finset.univ.filter (fun v => v.val ∈ g.2[e.val])

private theorem finite_filter_count (m : Nat) (keep : Nat → Bool) :
    ((Finset.univ : Finset (Fin m)).filter (fun j => keep j.val = true)).card =
      ((List.range m).filter keep).length := by
  have all : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  have unique := (List.nodup_finRange m).filter (fun i => keep i.val)
  have listed : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem <;> simp
  rw [← all,← List.toFinset_filter _ (fun i : Fin m => keep i.val),List.toFinset_card_of_nodup unique,
    ← listed,List.filter_map,List.length_map]
  rfl

private theorem graph_link {g : RowGraph} {v w : Nat} : (v,w) ∈ (graph g).2 ↔
    (v = w ∧ v < g.1) ∨ ∃ edge ∈ g.2, v ∈ edge ∧ w ∈ edge := by
  simp only [graph,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,links,Prod.mk.injEq]
  constructor
  · rintro (⟨u,under,rfl,rfl⟩ | ⟨edge,there,x,xUsed,y,yUsed,rfl,rfl⟩)
    · exact Or.inl ⟨rfl,under⟩
    · exact Or.inr ⟨edge,there,xUsed,yUsed⟩
  · rintro (⟨rfl,under⟩ | ⟨edge,there,a,b⟩)
    · exact Or.inl ⟨v,under,rfl,rfl⟩
    · exact Or.inr ⟨edge,there,v,a,w,b,rfl,rfl⟩

theorem reachable_rows {g : RowGraph} (formed : Formed g) (v w : Fin g.1) :
    w.val ∈ nodes g (CyclicSupport.reachRows (graph g)) v.val ↔ w ∈ component (options g) v := by
  have key : (v.val,true) ∈ (graph g).1.map (fun n => (n,true)) := List.mem_map_of_mem (List.mem_range.mpr v.isLt)
  have loop : (v.val,v.val) ∈ (graph g).2 := graph_link.mpr (Or.inl ⟨rfl,v.isLt⟩)
  simp only [nodes,List.mem_filter,List.mem_range,w.isLt,true_and,List.contains_iff_mem,mem_component,
    CyclicSupport.reachRows,read_records,ite_eq_left key,reachable_exact loop]
  constructor
  · intro path
    suffices lift : ∀ j : Nat, (p : ReflTransGen (fun u z => (u,z) ∈ (graph g).2) v.val j) →
        ∀ bound : j < g.1, ReflTransGen (touch (options g)) v ⟨j,bound⟩ from lift w.val path w.isLt
    intro j p
    induction p with
    | refl => exact fun _ => .refl
    | @tail u j _ arc ih =>
      intro bound
      rcases graph_link.mp arc with ⟨rfl,sub⟩ | ⟨edge,used,left,right⟩
      · exact ih sub
      · obtain ⟨i,b,eq⟩ := List.mem_iff_getElem.mp used
        have origin : u < g.1 := (formed edge used).2.2 _ left
        refine (ih origin).tail ⟨⟨i,b⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
        · exact eq.symm ▸ left
        · exact eq.symm ▸ right
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i,left,right⟩ := step
      exact ih.tail (graph_link.mpr (Or.inr ⟨g.2[i.val],List.getElem_mem i.isLt,
        (Finset.mem_filter.mp left).2,(Finset.mem_filter.mp right).2⟩))

theorem options_size {g : RowGraph} (formed : Formed g) (i : Fin g.2.length) : (options g i).card = 2 := by
  obtain ⟨width,names,inRange⟩ := formed g.2[i.val] (List.getElem_mem i.isLt)
  have image : (options g i).image Fin.val = g.2[i.val].toFinset := by
    ext v
    constructor
    · rintro h
      obtain ⟨w,used,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp used).2
    · intro h
      have listed := List.mem_toFinset.mp h
      exact Finset.mem_image.mpr ⟨⟨v,inRange v listed⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,listed⟩,rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective,image,List.toFinset_card_of_nodup names,width]

theorem component_counts {g : RowGraph} (formed : Formed g) (v : Fin g.1) :
    let vs := nodes g (CyclicSupport.reachRows (graph g)) v.val
    (component (options g) v).card = vs.length ∧
      (inside (options g) (component (options g) v)).card = (g.2.filter (contained vs)).length := by
  classical
  let vs := nodes g (CyclicSupport.reachRows (graph g)) v.val
  let comp := component (options g) v
  have vertexCount : comp.card = vs.length := by
    have all : comp = Finset.univ.filter (fun w : Fin g.1 =>
        (read (CyclicSupport.reachRows (graph g)) (v.val,true)).contains (w.val,true) = true) := by
      ext w
      rw [← reachable_rows formed v w]
      simp [nodes,w.isLt]
    rw [all]
    exact finite_filter_count _
      (fun w => (read (CyclicSupport.reachRows (graph g)) (v.val,true)).contains (w,true))
  have edgeMember (i : Fin g.2.length) : options g i ⊆ comp ↔ contained vs g.2[i.val] = true := by
    rw [contained,List.all_eq_true]
    constructor
    · intro sub w used
      have bound := (formed _ (List.getElem_mem i.isLt)).2.2 w used
      have inComp : (⟨w,bound⟩ : Fin g.1) ∈ comp := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,used⟩)
      exact List.contains_iff_mem.mpr ((reachable_rows formed v ⟨w,bound⟩).mpr inComp)
    · intro all w used
      exact (reachable_rows formed v w).mp (List.contains_iff_mem.mp (all _ (Finset.mem_filter.mp used).2))
  let picked (i : Fin g.2.length) := contained vs g.2[i.val]
  have asFilter : inside (options g) comp = Finset.univ.filter (fun i => picked i = true) := by
    ext i
    simpa only [mem_inside,Finset.mem_filter,Finset.mem_univ,true_and] using edgeMember i
  let idx := List.finRange g.2.length
  have all : idx.toFinset = Finset.univ := by ext i; simp [idx]
  have unique : (idx.filter picked).Nodup := (List.nodup_finRange _).filter _
  have edgeCount : (inside (options g) comp).card = (g.2.filter (contained vs)).length := by
    have copy : (idx.map g.2.get).filter (contained vs) = (idx.filter picked).map g.2.get := by
      rw [List.filter_map]
      rfl
    rw [List.map_get_finRange] at copy
    rw [asFilter,← all,← List.toFinset_filter idx picked,List.toFinset_card_of_nodup unique,copy,List.length_map]
  exact ⟨vertexCount,edgeCount⟩

theorem balance_exact {g : RowGraph} (formed : Formed g) (v : Fin g.1) :
    balanceCheck g (CyclicSupport.reachRows (graph g)) v.val = true ↔
      (inside (options g) (component (options g) v)).card ≤ (component (options g) v).card := by
  obtain ⟨vertices,edges⟩ := component_counts formed v
  rw [balanceCheck,decide_eq_true_eq,vertices,edges]

theorem checks_exact {g : RowGraph} (formed : Formed g) : checks g = true ↔
    ∃ owner : Fin g.2.length → Fin g.1, Function.Injective owner ∧ ∀ e,owner e ∈ options g e := by
  rw [match_iff_components (options g) (fun v => (options_size formed v).le)
    (fun v => Finset.card_pos.mp (by rw [options_size formed v]; decide))]
  rw [checks,List.all_eq_true]
  exact ⟨fun h v => (balance_exact formed v).mp (h v.val (List.mem_range.mpr v.isLt)),
    fun h v live => (balance_exact formed ⟨v,List.mem_range.mp live⟩).mpr (h ⟨v,List.mem_range.mp live⟩)⟩

open CanonicalResidual.SignedChoice.FixedRows (occurrenceRows mem_occurrenceRows)

def onAssignment (f : CNF Nat) (a : Nat → Bool) : RowGraph :=
  (f.length,f.distinctVars.map (fun v => occurrenceRows f (List.range f.length) (v,a v)))

theorem occurrence_count (f : CNF Nat) (l : Literal Nat) :
    (occurrenceRows f (List.range f.length) l).length = AutarkyProfile.occurrences f l := by
  rw [← slots_card]
  symm
  have filter : slots f l = Finset.univ.filter (fun v : RowIndex f => (f.getD v.val []).contains l = true) := by
    ext v
    simp [slots,List.getD_eq_getElem?_getD]
  rw [filter]
  exact finite_filter_count _ (fun i => (f.getD i []).contains l)

theorem onAssignment_formed (f : CNF Nat) (a : Nat → Bool)
    (twice : ∀ v ∈ f.distinctVars,∀ b,AutarkyProfile.occurrences f (v,b) = 2) : Formed (onAssignment f a) := by
  intro edge used
  obtain ⟨v,listed,rfl⟩ := List.mem_map.mp used
  exact ⟨(occurrence_count ..).trans (twice v listed (a v)),(List.nodup_range).filter _,
    fun _ hit => List.mem_range.mp (mem_occurrenceRows.mp hit).1⟩

theorem checks_onAssignment {f : CNF Nat} {a : Nat → Bool}
    (twice : ∀ v ∈ f.distinctVars,∀ b,AutarkyProfile.occurrences f (v,b) = 2) :
    checks (onAssignment f a) = true ↔ Compatible (allPositions f) a := by
  let g := onAssignment f a
  have length : g.2.length = f.distinctVars.length := by simp [g,onAssignment]
  let tag (i : Fin g.2.length) : Active f :=
    ⟨f.distinctVars[i.val]'(length ▸ i.isLt),List.mem_toFinset.mpr (List.getElem_mem (length ▸ i.isLt))⟩
  have inj : Function.Injective tag := by
    intro i j same
    exact Fin.ext ((CNF.nodup_distinctVars f).eq_of_getElem_eq _ _ (congrArg Subtype.val same))
  have onto : Function.Surjective tag := by
    intro x
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp x.property)
    exact ⟨⟨i,length.symm ▸ hi⟩,Subtype.ext h⟩
  let label := Equiv.ofBijective tag ⟨inj,onto⟩
  have agrees (e : Fin g.2.length) (j : RowIndex f) : j ∈ options g e ↔ j ∈ assignedSlots f a (label e) := by
    have inOptions : j ∈ options g e ↔ j.val ∈ g.2[e.val] :=
      ⟨fun used => (Finset.mem_filter.mp used).2,fun used => Finset.mem_filter.mpr ⟨Finset.mem_univ _,used⟩⟩
    rw [inOptions]
    simp only [assignedSlots,slots,Finset.mem_filter,Finset.mem_univ,true_and]
    change j.val ∈ (f.distinctVars.map (fun v => occurrenceRows f (List.range f.length) (v,a v)))[e.val] ↔
      ((tag e).val,a (tag e).val) ∈ f[j.val]
    rw [List.getElem_map]
    change j.val ∈ occurrenceRows f (List.range f.length) ((tag e).val,a (tag e).val) ↔ _
    rw [mem_occurrenceRows]
    simp [List.mem_range,List.getD_eq_getElem?_getD]
  refine (checks_exact (onAssignment_formed f a twice)).trans ?_
  refine Iff.trans ?_ (compatible_iff_slot_injection f a).symm
  constructor
  · rintro ⟨owner,injOwner,offered⟩
    refine ⟨fun v => owner (label.symm v),injOwner.comp label.symm.injective,fun v => ?_⟩
    change owner (label.symm v) ∈ assignedSlots f a v
    have hit := (agrees (label.symm v) (owner (label.symm v))).mp (offered (label.symm v))
    exact (congrArg (fun j : Active f => owner (label.symm v) ∈ assignedSlots f a j)
      (label.apply_symm_apply v)).mp hit
  · rintro ⟨owner,injOwner,offered⟩
    exact ⟨owner ∘ label,injOwner.comp label.injective,fun e => (agrees e (owner (label e))).mpr (offered (label e))⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents
