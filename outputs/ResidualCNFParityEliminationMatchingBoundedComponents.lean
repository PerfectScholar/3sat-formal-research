import ResidualCNFParityEliminationMatchingBoundedGuard

/-! Every component of cross-triangle conflicts lies in one source-variable fibre. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Fundamental (chords key key_injective)
open Fundamental.Blocks (decodeKey decode_key)

set_option maxHeartbeats 4000000
set_option maxRecDepth 11600

def LiveOption (f : ParityCNF) (v : Nat) : Prop :=
  (v,false) ∈ (choices (Fundamental.prepare f)).flatten

def Clash (f : ParityCNF) (u v : Nat) : Prop :=
  LiveOption f u ∧ LiveOption f v ∧
    ChoicePath.compatible (labelFrame f) (u,false) (v,false) = false ∧
    ∃ r ∈ (Fundamental.prepare f).1, ∃ s ∈ (Fundamental.prepare f).1,
      r ≠ s ∧ u ∈ r.vars ∧ v ∈ s.vars

def SmallComponents (f : ParityCNF) : Prop :=
  ∀ u, LiveOption f u → ∃ names : List Nat, names.length ≤ 3 ∧
    ∀ v, Relation.EqvGen (Clash f) u v → v ∈ names

private theorem live_feasible {f : ParityCNF} {v : Nat} (live : LiveOption f v) :
    ChoiceLeaf.feasible (labelFrame f) (v,false) = true := by
  obtain ⟨r,listed,used⟩ := List.mem_flatten.mp live
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp listed
  exact (List.mem_filter.mp used).2

private theorem high_blocks {f : ParityCNF} {v : Nat}
    (unitRow : [(v,true)] ∈ labelFrame f) (live : LiveOption f v) : False := by
  have works := live_feasible live
  change (!BinaryAffine.blocked (labelFrame f) [(v,false)]) = true at works
  rw [Bool.not_eq_true'] at works
  have fails : BinaryAffine.blocked (labelFrame f) [(v,false)] = true :=
    List.any_eq_true.mpr ⟨_,unitRow,by simp [Unate.flip]⟩
  rw [fails] at works
  contradiction

theorem live_origin {f : CNF Nat} (width : WidthThree f) {v : Nat}
    (live : LiveOption (guarded f) v) :
    ∃ o ∈ occurrences f,key (physical o.1) = v := by
  obtain ⟨r,listed,used⟩ := List.mem_flatten.mp live
  obtain ⟨raw,inDemand,rfl⟩ := List.mem_map.mp listed
  obtain ⟨eqn,rowChosen,rfl⟩ := List.mem_map.mp inDemand
  have inBoard := (List.mem_filter.mp rowChosen).1
  rw [guarded_board width] at inBoard
  obtain ⟨e,chord,rfl⟩ := List.mem_map.mp inBoard
  obtain ⟨w,inVars,name⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  have eq : w = v := congrArg Prod.fst name
  subst w
  obtain ⟨j,position⟩ := (row_vars width chord).mp inVars
  obtain ⟨i,hi,c,edge⟩ := covered_triangle width (List.mem_filter.mp chord).1
  have groupId : tag e = i := by rw [edge]; exact (physical_group (i,c.val)).1
  rw [groupId] at position
  have present : j.val < f[i].length := by
    by_contra absentSlot
    have missing := (absent_mem (p := (i,j.val))).mpr ⟨hi,j.isLt,Nat.le_of_not_gt absentSlot⟩
    have unitRow := (guarded_frame (r := [(v,true)])).mpr (Or.inl ⟨_,missing,by rw [←position]⟩)
    exact high_blocks unitRow live
  exact ⟨((i,j.val),f[i][j.val]),occurrences_mem.mpr ⟨hi,present,rfl⟩,position.symm⟩

private theorem read_tag (p : Slot) : tag (decodeKey (key (physical p))) = p.1 := by
  rw [decode_key]
  exact (physical_group p).1

private theorem clash_tags {f : CNF Nat} (width : WidthThree f) {u v : Nat}
    (clash : Clash (guarded f) u v) : tag (decodeKey u) ≠ tag (decodeKey v) := by
  obtain ⟨r,inR,s,inS,apart,hu,hv⟩ := clash.2.2.2
  rw [guarded_board width] at inR inS
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp inR
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp inS
  obtain ⟨j,readU⟩ := (row_vars width he).mp hu
  obtain ⟨k,readV⟩ := (row_vars width hd).mp hv
  intro same
  rw [readU,readV,read_tag,read_tag] at same
  exact apart (congrArg _ (chord_tag_injective width he hd same))

theorem signed_origin_of_clash {f : CNF Nat} (width : WidthThree f) {u v : Nat}
    (clash : Clash (guarded f) u v) :
    ∃ a ∈ occurrences f, ∃ b ∈ occurrences f, a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2 ∧
      key (physical a.1) = u ∧ key (physical b.1) = v := by
  have different := clash_tags width clash
  obtain ⟨hu,hv,failed,_⟩ := clash
  have blocked : BinaryAffine.blocked (labelFrame (guarded f)) [(u,false),(v,false)] = true := by
    change (!BinaryAffine.blocked (labelFrame (guarded f)) [(u,false),(v,false)]) = false at failed
    cases h : BinaryAffine.blocked (labelFrame (guarded f)) [(u,false),(v,false)] <;>
      simp [h] at failed ⊢
  obtain ⟨r,seen,test⟩ := List.any_eq_true.mp blocked
  have uses {l : Literal Nat} (used : l ∈ r) :
      l.1 = u ∨ l.1 = v := by
    rcases List.mem_pair.mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp test l used)) with lEq | rEq
    · exact Or.inl (congrArg Prod.fst lEq)
    · exact Or.inr (congrArg Prod.fst rEq)
  rcases guarded_frame.mp seen with ⟨p,_,rfl⟩ | old
  · rcases uses (List.mem_singleton_self _) with hit | hit
    · change key (physical p) = u at hit
      rw [hit] at seen
      exact (high_blocks seen hu).elim
    · change key (physical p) = v at hit
      rw [hit] at seen
      exact (high_blocks seen hv).elim
  · obtain ⟨p,q,origin,rfl⟩ := frame_origin.mp old
    have bounds := origin_bounds width origin
    have hp := uses (show (key (physical p),true) ∈ binaryRow p q by simp [binaryRow])
    have hq := uses (show (key (physical q),true) ∈ binaryRow p q by simp [binaryRow])
    have distinctKeys : key (physical p) ≠ key (physical q) := fun eq =>
      bounds.2.2.2.2 (physical_injective bounds.2.1 bounds.2.2.2.1 (key_injective eq))
    have sourceRows : p.1 ≠ q.1 := by
      intro eq
      have same : tag (decodeKey (key (physical p))) = tag (decodeKey (key (physical q))) := by
        rw [read_tag,read_tag,eq]
      rcases hp with first | second <;> rcases hq with third | fourth
      · exact distinctKeys (first.trans third.symm)
      · exact different (((congrArg (tag ∘ decodeKey) first).symm.trans same).trans
          (congrArg (tag ∘ decodeKey) fourth))
      · exact different (((congrArg (tag ∘ decodeKey) third).symm.trans same.symm).trans
          (congrArg (tag ∘ decodeKey) second))
      · exact distinctKeys (second.trans fourth.symm)
    rcases origin with ⟨a,ha,b,hb,rfl,rfl,opp⟩ | ⟨i,_,slots⟩
    · have ⟨sameName,splitSign⟩ := ((opposite_exact _ _).mp opp).2
      rcases hp with first | second <;> rcases hq with third | fourth
      · exact (distinctKeys (first.trans third.symm)).elim
      · exact ⟨a,ha,b,hb,sameName,splitSign,first,fourth⟩
      · exact ⟨b,hb,a,ha,sameName.symm,splitSign.symm,third,second⟩
      · exact (distinctKeys (second.trans fourth.symm)).elim
    · rcases slots with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact (sourceRows rfl).elim

theorem occurrence_at_key {f : CNF Nat} (width : WidthThree f) {a b : Occurrence}
    (ha : a ∈ occurrences f) (hb : b ∈ occurrences f)
    (same : key (physical a.1) = key (physical b.1)) : a.2 = b.2 := by
  obtain ⟨ia,ja,_⟩ := occurrences_mem.mp ha
  obtain ⟨ib,jb,_⟩ := occurrences_mem.mp hb
  have sa := width _ (List.getElem_mem ia)
  have sb := width _ (List.getElem_mem ib)
  have slotEq := physical_injective (show a.1.2 < 3 by omega) (show b.1.2 < 3 by omega) (key_injective same)
  rcases a with ⟨p,l⟩
  rcases b with ⟨q,m⟩
  change p = q at slotEq
  subst q
  obtain ⟨_,_,first⟩ := occurrences_mem.mp ha
  obtain ⟨_,_,second⟩ := occurrences_mem.mp hb
  exact first.symm.trans second

noncomputable def variableAt (f : CNF Nat) (v : Nat) : Nat := by
  classical
  exact if h : ∃ o ∈ occurrences f,key (physical o.1) = v then h.choose.2.1 else 0

theorem variableAt_eq {f : CNF Nat} (width : WidthThree f) {v : Nat} {a : Occurrence}
    (ha : a ∈ occurrences f) (reads : key (physical a.1) = v) : variableAt f v = a.2.1 := by
  classical
  have found : ∃ o ∈ occurrences f,key (physical o.1) = v := ⟨a,ha,reads⟩
  unfold variableAt
  rw [dite_eq_left found]
  exact congrArg Prod.fst (occurrence_at_key width found.choose_spec.1 ha (found.choose_spec.2.trans reads.symm))

private theorem reach_live {f : ParityCNF} {u v : Nat} (path : Relation.EqvGen (Clash f) u v) :
    LiveOption f u ↔ LiveOption f v := by
  induction path with
  | rel _ _ step => exact ⟨fun _ => step.2.1,fun _ => step.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

theorem reach_variable {f : CNF Nat} (width : WidthThree f) {u v : Nat}
    (path : Relation.EqvGen (Clash (guarded f)) u v) : variableAt f u = variableAt f v := by
  induction path with
  | rel _ _ step =>
    obtain ⟨a,ha,b,hb,same,_,first,second⟩ := signed_origin_of_clash width step
    rw [variableAt_eq width ha first,variableAt_eq width hb second,same]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

private theorem occurrence_names (f : CNF Nat) : (occurrences f).map (fun o => o.2.1) = f.vars := by
  unfold occurrences
  rw [List.map_flatMap]
  have project (d : Clause Nat × Nat) :
      (List.map (fun o : Occurrence => o.2.1) (d.1.zipIdx.map fun l => ((d.2,l.2),l.1))) =
        d.1.map Prod.fst := by
    calc
      _ = (d.1.zipIdx.map Prod.fst).map Prod.fst := by simp only [List.map_map]; rfl
      _ = _ := by rw [List.zipIdx_map_fst]
  simp only [project]
  calc
    _ = (f.zipIdx.map Prod.fst).flatMap (fun c => c.map Prod.fst) := by rw [List.flatMap_map]
    _ = _ := by
      rw [List.zipIdx_map_fst]
      unfold CNF.vars
      rw [List.flatten_eq_flatMap,List.map_flatMap]
      rfl

theorem guarded_small_components {f : CNF Nat} (width : WidthThree f)
    (cap : ∀ x, f.vars.count x ≤ 3) : SmallComponents (guarded f) := by
  intro u live
  let x := variableAt f u
  let names := ((occurrences f).filter fun o => o.2.1 == x).map fun o => key (physical o.1)
  refine ⟨names,?_,?_⟩
  · have read : ((occurrences f).map fun o => o.2.1).count x =
        ((occurrences f).filter fun o => o.2.1 == x).length := by
      rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
      rfl
    simpa only [names,List.length_map,←read,occurrence_names] using cap x
  · intro v path
    obtain ⟨a,ha,found⟩ := live_origin width ((reach_live path).mp live)
    have read := variableAt_eq width ha found
    have same := (reach_variable width path).symm.trans (rfl : variableAt f u = x)
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr (read.symm.trans same)⟩,found⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
