import ResidualPhaseRelativeBorderPortChainBinaryExact

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryExact

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

private def disjunctions (x left right : Nat) : Constraint Table Nat :=
  ⟨⟨3,[[false,true,true],[true,false,false],[true,false,true],[true,true,false],[true,true,true]]⟩,
    [x,left,right]⟩

def rail : Tables := [disjunctions 0 3 4,disjunctions 1 4 5,disjunctions 2 5 6]

def railLift : Tables := ParityLift.lift (Support.normalize rail)

theorem rail_all_columns_needed : Support.normalize rail=rail := by decide

theorem rail_ready : ready rail=true := by decide

private def row1 := ParityLift.constraint (disjunctions 0 3 4,0)
private def row2 := ParityLift.constraint (disjunctions 1 4 5,1)
private def row3 := ParityLift.constraint (disjunctions 2 5 6,2)

private theorem lifted_rows : railLift=[row1,row2,row3] := by
  rw [railLift,rail_all_columns_needed]
  rfl

theorem rail_cap : capCheck railLift=true := by rw [lifted_rows]; decide

theorem rail_selected : selected railLift=[0,2,4] := by rw [lifted_rows]; decide

private def values (x y z : Bool) (v : Nat) : Bool :=
  if v=0 then x else if v=1 then y else if v=2 then z else true

private theorem rail_model (x y z : Bool) : rail.eval Table.sem (values x y z)=true := by
  cases x <;> cases y <;> cases z <;> decide

private def pins : ProjectedPins.Candidates :=
  ProjectedPins.bitPairs.flatMap fun b => [false,true].map fun z => [(0,b.1),(2,b.2),(4,z)]

theorem rail_has_eight_projected_branches :
    (ProjectedPins.projection (ProjectedPins.shadow railLift) (selected railLift)).length=8 := by
  have sub : pins ⊆ ProjectedPins.projection (ProjectedPins.shadow railLift) (selected railLift) := by
    intro p hp
    obtain ⟨⟨x,y⟩,_,listed⟩ := List.mem_flatMap.mp hp
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp listed
    obtain ⟨a,ha,keeps⟩ := (ParityLift.lift_projection rail (values x y z)).mp (rail_model x y z)
    have left := congrFun keeps 0
    have mid := congrFun keeps 1
    have right := congrFun keeps 2
    change a 0=x at left
    change a 2=y at mid
    change a 4=z at right
    have full : railLift.eval Table.sem a=true := by simpa only [railLift,rail_all_columns_needed] using ha
    apply (ProjectedPins.projection_exact (ProjectedPins.shadow_binary railLift) _ _).mpr
    refine ⟨a,ProjectedPins.shadow_sound full,?_⟩
    rw [rail_selected]
    simp [left,mid,right]
  have distinct : pins.Nodup := by decide
  have size : pins.length=8 := by decide
  have lower := distinct.length_le_of_subset sub
  rw [size] at lower
  have upper := ProjectedPins.projection_length_le (ProjectedPins.shadow railLift) (selected railLift)
  rw [rail_selected] at upper
  exact Nat.le_antisymm upper lower

theorem rail_single_part : Components.parts railLift=[railLift] := by
  let s := Component.zone railLift.varCNF (Component.links railLift.varCNF) 0
  have use₁ : row1∈railLift := by rw [lifted_rows]; simp
  have use₂ : row2∈railLift := by rw [lifted_rows]; simp
  have use₃ : row3∈railLift := by rw [lifted_rows]; simp
  have live : 0∈railLift.varCNF.distinctVars := by
    rw [CNF.mem_distinctVars,CSP.vars_varCNF]
    exact List.mem_flatMap.mpr ⟨row1,use₁,by decide⟩
  have root : s∈Components.zones railLift := Component.zone_in_zones live
  have each₁ (w : Nat) (hw : w∈row1.scope) : w∈s :=
    Components.zone_closed root use₁ (show 0∈row1.scope by decide) hw (Component.zone_seed live)
  have each₂ (w : Nat) (hw : w∈row2.scope) : w∈s :=
    Components.zone_closed root use₂ (show 8∈row2.scope by decide) hw (each₁ 8 (by decide))
  have each₃ (w : Nat) (hw : w∈row3.scope) : w∈s :=
    Components.zone_closed root use₃ (show 10∈row3.scope by decide) hw (each₂ 10 (by decide))
  have all {c : Constraint Table Nat} (hc : c∈railLift) {w : Nat} (hw : w∈c.scope) : w∈s := by
    rw [lifted_rows] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact each₁ w hw
    · exact each₂ w hw
    · exact each₃ w hw
  have populated (c : Constraint Table Nat) (hc : c∈railLift) : c.scope≠[] := by
    rw [lifted_rows] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have only (z : List Nat) (hz : z∈Components.zones railLift) : z=s := by
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (Components.part_nonempty populated hz)
    obtain ⟨used,seen⟩ := (Components.part_mem _ _ _).mp hc
    exact Components.zone_no_overlap hz root seen (all used (Components.seed_mem _ (populated _ used)))
  have zones : Components.zones railLift=[s] := by
    have sub : Components.zones railLift ⊆ [s] := fun z hz => List.mem_singleton.mpr (only z hz)
    have distinct : (Components.zones railLift).Nodup := List.nodup_dedup _
    have short : (Components.zones railLift).length≤1 := distinct.length_le_of_subset sub
    cases eq : Components.zones railLift with
    | nil => simp [eq] at root
    | cons z rest =>
      simp only [eq,List.length_cons] at short
      have empty : rest=[] := List.length_eq_zero_iff.mp (by omega)
      have same : z=s := only z (by simp [eq])
      simp [empty,same]
  have covering : Components.part railLift s=railLift :=
    List.filter_eq_self.mpr (fun c hc => List.contains_iff_mem.mpr
      (all hc (Components.seed_mem _ (populated _ hc))))
  simp [Components.parts,zones,covering]

theorem projected_route_declines_on_rail : ProjectedPins.runParts railLift=none := by
  have notWithin : ¬ (ProjectedPins.projection (ProjectedPins.shadow railLift) (selected railLift)).length
      ≤railLift.length+1 := by rw [rail_has_eight_projected_branches,lifted_rows]; decide
  have fails : ProjectedPins.runPart railLift=none := by
    cases hit : ProjectedPins.runPart railLift with
    | none => rfl
    | some b => exact (notWithin ((ProjectedPins.runPart_capped _).mp ⟨b,hit⟩)).elim
  simp [ProjectedPins.runParts,rail_single_part,Components.settle,fails]

theorem direct_accepts_rail : direct rail=some true := by
  obtain ⟨b,hit⟩ := direct_ready rail_ready
  have width (c : Constraint Table Nat) (hc : c∈rail) : c.scope.length≤3 := by
    simp only [rail,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have yes := (direct_sound width hit).mpr ⟨_,rail_model false false false⟩
  rwa [yes] at hit

private def familyConstraint (i : Nat) : Constraint Table Nat :=
  disjunctions (2*i) (2*i+1) (2*i+3)

def railFamily (n : Nat) : Tables := (List.range n).map familyConstraint

set_option maxHeartbeats 1200000 in
theorem railFamily_normalized (n : Nat) : Support.normalize (railFamily n)=railFamily n := by
  unfold Support.normalize railFamily
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have mask : Support.choose (familyConstraint i)=[true,true,true] := by
    change Support.choose (disjunctions 0 3 4)=[true,true,true]
    decide
  unfold Function.comp Support.reduce
  rw [mask]
  rfl

private def familyValues {n : Nat} (bits : Fin n → Bool) (v : Nat) : Bool :=
  if v%2=0 then if h : v/2<n then bits ⟨v/2,h⟩ else true else true

private theorem familyValues_head {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    familyValues bits (2*i.val)=bits i := by
  have even : 2*i.val%2=0 := by omega
  have index : 2*i.val/2=i.val := by omega
  simp [familyValues,even,index,i.isLt]

private theorem family_model {n : Nat} (bits : Fin n → Bool) :
    (railFamily n).eval Table.sem (familyValues bits)=true := by
  apply List.all_eq_true.mpr
  intro c used
  obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp used
  have bound : i<n := List.mem_range.mp inRange
  have left : familyValues bits (2*i+1)=true := by simp [familyValues]
  have right : familyValues bits (2*i+3)=true := by simp [familyValues]
  change (familyConstraint i).rel.sem [familyValues bits (2*i),
    familyValues bits (2*i+1),familyValues bits (2*i+3)]=true
  rw [familyValues_head bits ⟨i,bound⟩,left,right]
  cases bits ⟨i,bound⟩ <;> rfl

private theorem family_selected {n : Nat} (i : Fin n) :
    4*i.val∈selected (ParityLift.lift (railFamily n)) := by
  have used : familyConstraint i.val∈railFamily n := List.mem_map_of_mem (List.mem_range.mpr i.isLt)
  obtain ⟨j,index⟩ := List.getElem?_of_mem used
  let d := ParityLift.constraint (familyConstraint i.val,j)
  have lifted : d∈ParityLift.lift (railFamily n) :=
    List.mem_map_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr index)
  have chosen : d∈bad (ParityLift.lift (railFamily n)) := List.mem_filter.mpr ⟨lifted,rfl⟩
  have head : d.scope.headD 0=4*i.val := by
    change firstName (2*i.val)=4*i.val
    simp [firstName]
    omega
  rw [selected,CNF.mem_distinctVars,nameFormula_vars,← head]
  exact List.mem_map_of_mem chosen

theorem railFamily_projection_size (n : Nat) :
    let f := ParityLift.lift (Support.normalize (railFamily n))
    (ProjectedPins.projection (ProjectedPins.shadow f) (selected f)).length=2^n := by
  rw [railFamily_normalized]
  let f := ParityLift.lift (railFamily n)
  let ns := selected f
  let candidates := ProjectedPins.projection (ProjectedPins.shadow f) ns
  change candidates.length=2^n
  have extend (bits : Fin n → Bool) :
      ∃ a : Nat → Bool, f.eval Table.sem a=true ∧ a ∘ firstName=familyValues bits :=
    (ParityLift.lift_projection (railFamily n) _).mp (family_model bits)
  classical
  let a (bits : Fin n → Bool) := Classical.choose (extend bits)
  have valid (bits : Fin n → Bool) := Classical.choose_spec (extend bits)
  let pack (bits : Fin n → Bool) := ns.map (fun v => (v,a bits v))
  have injective : Function.Injective pack := by
    intro x y eq
    funext i
    have observed := congrArg Prod.snd ((List.map_inj_left.mp eq) (4*i.val) (family_selected i))
    have name : firstName (2*i.val)=4*i.val := by unfold firstName; omega
    have left : a x (4*i.val)=x i := by
      have preserved : a x (firstName (2*i.val))=familyValues x (2*i.val) :=
        congrFun (valid x).2 (2*i.val)
      rwa [name,familyValues_head x i] at preserved
    have right : a y (4*i.val)=y i := by
      have preserved : a y (firstName (2*i.val))=familyValues y (2*i.val) :=
        congrFun (valid y).2 (2*i.val)
      rwa [name,familyValues_head y i] at preserved
    exact left.symm.trans (observed.trans right)
  let embed : (Fin n → Bool) ↪ Pins := ⟨pack,injective⟩
  have included : Finset.univ.map embed ⊆ candidates.toFinset := by
    intro p hp
    obtain ⟨bits,_,rfl⟩ := Finset.mem_map.mp hp
    apply List.mem_toFinset.mpr
    exact (ProjectedPins.projection_exact (ProjectedPins.shadow_binary f) _ _).mpr
      ⟨a bits,ProjectedPins.shadow_sound (valid bits).1,rfl⟩
  have lower := Finset.card_le_card included
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    List.toFinset_card_of_nodup (ProjectedPins.projection_nodup (ProjectedPins.shadow f) ns)] at lower
  have count : ns.length≤n := by
    have atMost : (bad f).length≤f.length := List.length_filter_le _ _
    have size : f.length=n := by simp [f,ParityLift.lift_length,railFamily]
    exact (selected_count f).trans (atMost.trans_eq size)
  exact Nat.le_antisymm ((ProjectedPins.projection_length_le _ _).trans
    (Nat.pow_le_pow_right (by decide) count)) lower

theorem direct_accepts_railFamily (n : Nat) : direct (railFamily n)=some true := by
  have fit : ready (railFamily n)=true :=
    List.all_eq_true.mpr fun _ used => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp used; rfl
  have width (c : Constraint Table Nat) (used : c∈railFamily n) : c.scope.length≤3 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact le_rfl
  obtain ⟨b,hit⟩ := direct_ready fit
  have yes := (direct_sound width hit).mpr ⟨_,family_model (fun _ => false)⟩
  rwa [yes] at hit

private def nae : Constraint Table Nat :=
  ⟨⟨3,[[false,false,true],[false,true,false],[false,true,true],
    [true,false,false],[true,false,true],[true,true,false]]⟩,[0,1,2]⟩

private def zero (v : Nat) : Constraint Table Nat := ⟨⟨1,[[false]]⟩,[v]⟩

def forcedNAE : Tables := [nae,zero 0,zero 1,zero 2]

theorem forcedNAE_shadow_satisfiable : (ProjectedPins.shadow forcedNAE).Satisfiable :=
  ⟨fun _ => false,by decide⟩

theorem forcedNAE_unsatisfiable : ¬ forcedNAE.Satisfiable Table.sem := by
  rintro ⟨a,model⟩
  have fixed (v : Nat) (used : zero v∈forcedNAE) : a v=false := by
    have hit := (Table.sem_eq_true.mp (List.all_eq_true.mp model _ used)).2
    simpa [zero,Constraint.eval] using hit
  have x := fixed 0 (by decide)
  have y := fixed 1 (by decide)
  have z := fixed 2 (by decide)
  have hit := (Table.sem_eq_true.mp (List.all_eq_true.mp model nae (by decide))).2
  simp [nae,x,y,z] at hit

theorem nonbinary_rejected_by_recognizer : direct forcedNAE=none := by
  have inhabited : hasEmpty forcedNAE=false := by decide
  have failed : ready forcedNAE=false := by decide
  have shadowYes : TwoSAT.solve (ProjectedPins.shadow forcedNAE)=true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨ProjectedPins.shadow_binary _,forcedNAE_shadow_satisfiable⟩
  simp [direct,inhabited,failed,shadowYes]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryExact
