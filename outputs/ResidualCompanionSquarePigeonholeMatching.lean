import ResidualCompanionSquareInnerCollapse
import ResidualCompanionSquarePaddingPigeonholeExact
import ResidualChainMatchingLayoutPigeonhole

namespace CanonicalResidual.CompanionSquare.PigeonholeMatching

open Cslib.Logic.PL
open CNF (PHPExtVar pigeonholeExt mem_pigeonholeExt phpStartClause phpStopClause phpStepClause phpExtHoleClause)
open ChainMatching.Layout (Arranged)
open AffineEmptyThreeEncoding.Padding (family pigeonhole_shape)
open AffineEmptyThreeEncoding.OuterProjection (sourceName sourceName_inj pigeonhole_outer_recovery pigeonhole_recovers_units)
open BoundedInputResolution (opposite)
open FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open InnerCollapse (sourceRow collapse_contract_arranged clean_recovered_eq collapse_opposed_units)

set_option maxHeartbeats 1750000
set_option maxRecDepth 20500

private abbrev Lit := Literal Nat

private theorem no_opposed {m n : Nat} (positive : 0 < n) (l : Lit)
    (hl : [l] ∈ pigeonhole m n) : [opposite l] ∉ pigeonhole m n := by
  intro bad
  rcases pigeonhole_read_unit hl with ⟨i,here⟩ | ⟨i,here⟩ <;>
    rcases pigeonhole_read_unit bad with ⟨k,there⟩ | ⟨k,there⟩
  · simp [here,opposite] at there
  · have code := congrArg (fun x : Lit => x.1) there
    rw [here] at code
    have same : (Sum.inr (i,0) : PHPExtVar m n) = Sum.inr (k,Fin.last n) :=
      Encodable.encode_injective code
    have val := congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj same))
    simp [Fin.val_last] at val
    omega
  · have code := congrArg (fun x : Lit => x.1) there
    rw [here] at code
    have same : (Sum.inr (i,Fin.last n) : PHPExtVar m n) = Sum.inr (k,0) :=
      Encodable.encode_injective code
    have val := congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj same))
    simp [Fin.val_last] at val
    omega
  · simp [here,opposite] at there

private theorem disjoint_lengths {α : Type} {a b : List (List α)} {x y : Nat}
    (left : ∀ r ∈ a,r.length = x) (right : ∀ r ∈ b,r.length = y) (neq : x ≠ y) :
    a.Disjoint b := fun r ar br => neq ((left r ar).symm.trans (right r br))

private theorem raw_nodup (m n : Nat) : (pigeonholeExt m n).Nodup := by
  let starts := (List.finRange m).map (phpStartClause n)
  let stops := (List.finRange m).map (phpStopClause n)
  let steps := (List.finRange m).flatMap (fun i => (List.finRange n).map (phpStepClause i))
  let holes := (List.finRange n).flatMap fun j => (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (i < ·)).map fun k => phpExtHoleClause i k j
  have ndStart : starts.Nodup := (List.nodup_finRange _).map (by
    intro i k eq
    simpa [phpStartClause] using eq)
  have ndStop : stops.Nodup := (List.nodup_finRange _).map (by
    intro i k eq
    simpa [phpStopClause] using eq)
  have ndStep : steps.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (List.nodup_finRange _).map ?_,(List.nodup_finRange m).imp ?_⟩
    · intro j t eq
      simpa [phpStepClause] using (List.cons.inj (List.cons.inj eq).2).1
    · intro i k diff r inI inK
      obtain ⟨j,_,sameI⟩ := List.mem_map.mp inI
      obtain ⟨t,_,sameK⟩ := List.mem_map.mp inK
      have eq := (List.cons.inj (List.cons.inj (sameI.trans sameK.symm)).2).1
      have tickets : (Sum.inl (i,j) : PHPExtVar m n) = Sum.inl (k,t) := congrArg Prod.fst eq
      exact diff (congrArg Prod.fst (Sum.inl.inj tickets))
  have holeIndices {i k a b : Fin m} {j t : Fin n}
      (eq : phpExtHoleClause i a j = phpExtHoleClause k b t) : i = k ∧ a = b ∧ j = t := by
    simp only [phpExtHoleClause,List.cons.injEq,Prod.mk.injEq,Sum.inl.injEq,and_true] at eq
    exact ⟨eq.1.1,eq.2.1,eq.1.2⟩
  have ndHole : holes.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun j _ => ?_,(List.nodup_finRange n).imp ?_⟩
    · apply List.nodup_flatMap.mpr
      refine ⟨fun i _ => ((List.nodup_finRange _).filter _).map
        (fun _ _ eq => (holeIndices eq).2.1),(List.nodup_finRange m).imp ?_⟩
      intro i k diff r inI inK
      obtain ⟨a,_,sameI⟩ := List.mem_map.mp inI
      obtain ⟨b,_,sameK⟩ := List.mem_map.mp inK
      exact diff (holeIndices (sameI.trans sameK.symm)).1
    · intro j t diff r inJ inT
      obtain ⟨i,_,withinJ⟩ := List.mem_flatMap.mp inJ
      obtain ⟨k,_,withinT⟩ := List.mem_flatMap.mp inT
      obtain ⟨a,_,sameJ⟩ := List.mem_map.mp withinJ
      obtain ⟨b,_,sameT⟩ := List.mem_map.mp withinT
      exact diff (holeIndices (sameJ.trans sameT.symm)).2.2
  have startSize (r) (used : r ∈ starts) : r.length = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    rfl
  have stopSize (r) (used : r ∈ stops) : r.length = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    rfl
  have stepSize (r) (used : r ∈ steps) : r.length = 3 := by
    obtain ⟨i,_,inner⟩ := List.mem_flatMap.mp used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inner
    rfl
  have holeSize (r) (used : r ∈ holes) : r.length = 2 := by
    obtain ⟨j,_,inner⟩ := List.mem_flatMap.mp used
    obtain ⟨i,_,last⟩ := List.mem_flatMap.mp inner
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp last
    rfl
  have ends : starts.Disjoint stops := by
    intro r inStart inStop
    obtain ⟨i,_,sameA⟩ := List.mem_map.mp inStart
    obtain ⟨k,_,sameB⟩ := List.mem_map.mp inStop
    have impossible := sameA.trans sameB.symm
    simp [phpStartClause,phpStopClause] at impossible
  change (starts ++ stops ++ steps ++ holes).Nodup
  simp only [List.append_assoc]
  refine ndStart.append (ndStop.append (ndStep.append ndHole (disjoint_lengths stepSize holeSize (by decide))) ?_) ?_
  · intro r hStop used
    rcases List.mem_append.mp used with hStep | hHole
    · exact disjoint_lengths stopSize stepSize (by decide) hStop hStep
    · exact disjoint_lengths stopSize holeSize (by decide) hStop hHole
  · intro r hStart used
    rcases List.mem_append.mp used with hStop | used
    · exact ends hStart hStop
    · rcases List.mem_append.mp used with hStep | hHole
      · exact disjoint_lengths startSize stepSize (by decide) hStart hStep
      · exact disjoint_lengths startSize holeSize (by decide) hStart hHole

private theorem raw_rigid {m n : Nat} {r s : Clause (PHPExtVar m n)}
    (hr : r ∈ pigeonholeExt m n) (hs : s ∈ pigeonholeExt m n) (perm : r.Perm s) : r = s := by
  have size := perm.length_eq
  rcases mem_pigeonholeExt.mp hr with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,k,j,order,rfl⟩
  · exact (List.perm_singleton.mp perm.symm).symm
  · exact (List.perm_singleton.mp perm.symm).symm
  · rcases mem_pigeonholeExt.mp hs with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,t,_,rfl⟩
    · simp [phpStepClause,phpStartClause] at size
    · simp [phpStepClause,phpStopClause] at size
    · have seen := perm.mem_iff.mp (show (Sum.inl (i,j),true) ∈ phpStepClause i j by simp [phpStepClause])
      have eq : i = a ∧ j = b := by simpa [phpStepClause] using seen
      rcases eq with ⟨rfl,rfl⟩
      rfl
    · simp [phpStepClause,phpExtHoleClause] at size
  · rcases mem_pigeonholeExt.mp hs with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,t,order',rfl⟩
    · simp [phpExtHoleClause,phpStartClause] at size
    · simp [phpExtHoleClause,phpStopClause] at size
    · simp [phpExtHoleClause,phpStepClause] at size
    · have first := perm.mem_iff.mp
        (show (Sum.inl (i,j),false) ∈ phpExtHoleClause i k j by simp [phpExtHoleClause])
      have second := perm.mem_iff.mp
        (show (Sum.inl (k,j),false) ∈ phpExtHoleClause i k j by simp [phpExtHoleClause])
      simp only [phpExtHoleClause,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
        Sum.inl.injEq,and_true] at first second
      rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases second with ⟨same,_⟩ | ⟨rfl,_⟩
        · exact (Fin.ne_of_lt order same.symm).elim
        · rfl
      · rcases second with ⟨rfl,_⟩ | ⟨same,_⟩
        · exact (not_lt_of_ge order'.le order).elim
        · exact (Fin.ne_of_lt order same.symm).elim

private theorem encoded_rigid {m n : Nat} {r s : Clause Nat}
    (hr : r ∈ pigeonhole m n) (hs : s ∈ pigeonhole m n) (perm : r.Perm s) : r = s := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  have anyPigeon : Nonempty (Fin m) := by
    rcases mem_pigeonholeExt.mp ha with ⟨i,_⟩ | ⟨i,_⟩ | ⟨i,_,_⟩ | ⟨i,_,_,_,_⟩ <;> exact ⟨i⟩
  let available : Nonempty (PHPExtVar m n) := Nonempty.map (fun i => Sum.inr (i,0)) anyPigeon
  let back := Function.invFun (Encodable.encode : PHPExtVar m n → Nat)
  have inv : Function.LeftInverse back Encodable.encode := Function.leftInverse_invFun Encodable.encode_injective
  have literal (l : Literal (PHPExtVar m n)) :
      Prod.map back id (Prod.map Encodable.encode id l) = l := Prod.ext (inv _) rfl
  have lifted := perm.map (Prod.map back id)
  have original : a.Perm b := by
    simpa [Clause.relabel,List.map_map,Function.comp_def,literal] using lifted
  rw [raw_rigid ha hb original]

private theorem encoded_nodup (m n : Nat) : (pigeonhole m n).Nodup := by
  apply (raw_nodup m n).map
  intro a b same
  have injectiveLit : Function.Injective
      (Prod.map (Encodable.encode : PHPExtVar m n → Nat) id : Literal (PHPExtVar m n) → Lit) := by
    intro l k eq
    have names := congrArg (fun z : Lit => z.1) eq
    have signs := congrArg (fun z : Lit => z.2) eq
    exact Prod.ext (Encodable.encode_injective names) signs
  exact (List.map_injective_iff.mpr injectiveLit) same

private def label {m n : Nat} (u : Nat ↪ Nat) : PHPExtVar m n ↪ Nat :=
  ⟨fun v => sourceName u (2*Encodable.encode v),by
    intro a b equal
    have codes := sourceName_inj u equal
    change 2*Encodable.encode a = 2*Encodable.encode b at codes
    exact Encodable.encode_injective (by omega)⟩

theorem positive_holes_arranged {m n : Nat} (u : Nat ↪ Nat) (positive : 0 < n) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) :
    let inner := OrientedLinkBatch.reduce (CompanionCollapse.collapse g)
    Arranged (ChainMatching.Layout.clean (CompanionCollapse.collapse (contract inner)))
      ((pigeonholeExt m n).relabel (label u)) := by
  dsimp only
  let lifted : Nat ↪ Nat := ⟨sourceName u,sourceName_inj u⟩
  have untouched (l : Lit) (hl : [l] ∈ pigeonhole m n) (r : Clause Nat)
      (hr : r ∈ pigeonhole m n) (wide : 1 < r.length) : l ∉ r :=
    pigeonhole_no_unit_in_wide hl hr wide
  have recovered := collapse_contract_arranged lifted (pigeonhole_shape m n)
    (pigeonhole_unique_wide m n) (pigeonhole_outer_recovery u m n view)
    (no_opposed positive) untouched (encoded_nodup m n) (fun _ hr _ hs => encoded_rigid hr hs)
  rw [clean_recovered_eq lifted recovered untouched]
  have same : (pigeonhole m n).map (sourceRow lifted) = (pigeonholeExt m n).relabel (label u) := by
    simp only [pigeonhole,CNF.relabel,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro r _
    simp only [sourceRow,Clause.relabel,List.map_map,Function.comp_def]
    rfl
  exact same ▸ recovered

theorem zero_holes_empty {m : Nat} (u : Nat ↪ Nat) (positive : 0 < m) {g : CNF Nat}
    (view : Arranged g ((family m 0).relabel u)) : [] ∈ collapseForMatching g := by
  let i : Fin m := ⟨0,positive⟩
  let name : PHPExtVar m 0 := Sum.inr (i,0)
  let v := label u name
  have start : [(Encodable.encode name,true)] ∈ pigeonhole m 0 :=
    List.mem_map_of_mem (f := Clause.relabel Encodable.encode) (mem_pigeonholeExt.mpr (.inl ⟨i,rfl⟩))
  have stop : [(Encodable.encode name,false)] ∈ pigeonhole m 0 :=
    List.mem_map_of_mem (f := Clause.relabel Encodable.encode)
      (mem_pigeonholeExt.mpr (.inr (.inl ⟨i,rfl⟩)))
  have yes : [(v,true)] ∈ contract (OrientedLinkBatch.reduce (CompanionCollapse.collapse g)) :=
    pigeonhole_recovers_units u m 0 view start
  have no : [(v,false)] ∈ contract (OrientedLinkBatch.reduce (CompanionCollapse.collapse g)) :=
    pigeonhole_recovers_units u m 0 view stop
  have empty := collapse_opposed_units yes no
  unfold collapseForMatching ChainMatching.Layout.layout
  refine List.mem_map.mpr ⟨[],List.mem_filter.mpr ⟨empty,by simp [ChainMatching.Layout.keep]⟩,?_⟩
  exact ChainMatching.Layout.orient_short _ (by decide)

/-- The normal deterministic entrance rejects every overloaded member of the
doubly encoded family, under any injective renaming and row/literal order. -/
theorem crowded_refutes {m n : Nat} (u : Nat ↪ Nat) (crowded : n < m) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) : refutes g = true := by
  by_cases zero : n = 0
  · subst n
    exact refutes_of_empty (zero_holes_empty u crowded view)
  · have matchReject := ChainMatching.Layout.rejects_arranged_pigeonhole (label u)
      (positive_holes_arranged u (Nat.pos_of_ne_zero zero) view) crowded
    simp [refutes,collapseForMatching,matchReject]

theorem crowded_solve {m n : Nat} (u : Nat ↪ Nat) (crowded : n < m) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) : solve g = some false := by
  have hit := crowded_refutes u crowded view
  simp [solve,hit]

theorem family_refutes_iff {m n : Nat} (u : Nat ↪ Nat) {g : CNF Nat}
    (view : Arranged g ((family m n).relabel u)) : refutes g = true ↔ n < m := by
  refine ⟨?_,fun so => crowded_refutes u so view⟩
  intro rejected
  by_contra notCrowded
  have initial : (pigeonhole m n).Satisfiable :=
    (CNF.satisfiable_relabel Encodable.encode_injective _).mpr
      (CNF.satisfiable_pigeonholeExt_iff.mpr (Nat.le_of_not_gt notCrowded))
  have built : (family m n).Satisfiable :=
    (AffineEmptyThreeEncoding.Padding.build_satisfiable (pigeonhole_shape m n)).mpr initial
  obtain ⟨a,model⟩ := (CNF.satisfiable_relabel u.injective _).mpr built
  apply refutes_sound rejected
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨s,hs,perm⟩ := ChainMatching.Layout.row_forward view used
  obtain ⟨l,seen,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model s hs)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,perm.mem_iff.mpr seen,truth⟩


/-- A reader that already recovered the singly padded input can go directly
    through the inner contraction and the matching checker. -/
theorem padded_positive_holes_arranged {m n : Nat} (u : Nat ↪ Nat) (positive : 0 < n) {g : CNF Nat}
    (view : Arranged g ((AffineEmptyThreeEncoding.Padding.padded (pigeonhole m n)).relabel u)) :
    Arranged (ChainMatching.Layout.clean (CompanionCollapse.collapse (contract g)))
      ((pigeonholeExt m n).relabel
        (fun v : PHPExtVar m n => u (2*Encodable.encode v))) := by
  have untouched (l : Lit) (hl : [l] ∈ pigeonhole m n) (r : Clause Nat)
      (hr : r ∈ pigeonhole m n) (wide : 1 < r.length) : l ∉ r :=
    pigeonhole_no_unit_in_wide hl hr wide
  have recovered := collapse_contract_arranged u (pigeonhole_shape m n)
    (pigeonhole_unique_wide m n) view
    (no_opposed positive) untouched (encoded_nodup m n) (fun _ hr _ hs => encoded_rigid hr hs)
  rw [clean_recovered_eq u recovered untouched]
  have same : (pigeonhole m n).map (sourceRow u) =
      (pigeonholeExt m n).relabel (fun v : PHPExtVar m n => u (2*Encodable.encode v)) := by
    simp only [pigeonhole,CNF.relabel,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro r _
    simp only [sourceRow,Clause.relabel,List.map_map,Function.comp_def]
    rfl
  exact same ▸ recovered

theorem padded_crowded_rejects {m n : Nat} (u : Nat ↪ Nat) (positive : 0 < n) (crowded : n < m)
    {g : CNF Nat} (view : Arranged g ((AffineEmptyThreeEncoding.Padding.padded (pigeonhole m n)).relabel u)) :
    ChainMatching.reject (ChainMatching.Layout.layout (ChainMatching.Layout.clean
      (CompanionCollapse.collapse (contract g)))) = true := by
  let label : PHPExtVar m n ↪ Nat := ⟨fun v => u (2*Encodable.encode v), by
    intro a b eq
    have code := u.injective eq
    exact Encodable.encode_injective (by omega)⟩
  exact ChainMatching.Layout.rejects_arranged_pigeonhole label
    (padded_positive_holes_arranged u positive view) crowded

#print axioms padded_crowded_rejects

end CanonicalResidual.CompanionSquare.PigeonholeMatching
