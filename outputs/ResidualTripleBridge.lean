import ResidualBatchBridge

/-! A crossing and both internal broadcasts survive every assignment to two names. -/
namespace CanonicalResidual.CoverageJoin

open Finset Cslib.Logic.PL Phase Separator BatchSeparators

def bridgeThree : Row := {(6,true),(9,true),(11,true)}

def triple (g : Key) : Key := double g ∪ {bridgeThree}

private theorem live_copy (f : Key) (e : Nat ↪ Nat) {i : Nat} (small : i < 18) :
    e i ∈ vars (rename e (SplitSigns.split f)) := by
  rw [vars_rename]
  exact Finset.mem_map.mpr ⟨i,split_live f small,rfl⟩

theorem vars_triple (f : Key) : vars (triple (SplitSigns.split f)) = vars (double (SplitSigns.split f)) := by
  let g := SplitSigns.split f
  have names : vars ({bridgeThree} : Key) = {6,9,11} := by decide
  rw [triple,vars_union,names,Finset.union_eq_left,vars_double f,
    vars_joined g (split_live f (by decide)) (split_live f (by decide))]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨3,split_live f (by decide),rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨4,split_live f (by decide),rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨5,split_live f (by decide),rfl⟩)

theorem vars_triple_sides (f : Key) :
    let g := SplitSigns.split f
    vars (triple g) = vars (rename even g) ∪ vars (rename odd g) := by
  let g := SplitSigns.split f
  change vars (triple g) = vars (rename even g) ∪ vars (rename odd g)
  rw [vars_triple f,vars_double f,vars_joined g (split_live f (by decide)) (split_live f (by decide)),
    vars_rename,vars_rename]

theorem triple_sat (f : Key) : Sat (triple (SplitSigns.split f)) ↔ Sat f := by
  constructor
  · rintro ⟨a,h⟩
    exact (double_sat f).mp ⟨a,fun r hr => h r (Finset.mem_union_left _ hr)⟩
  · intro sat
    obtain ⟨a,h,phase⟩ := split_at_phase f sat
    refine ⟨fun v => a (v/2),?_⟩
    intro r hr
    change r ∈ (joined (SplitSigns.split f) ∪ {bridgeTwo}) ∪ {bridgeThree} at hr
    rcases Finset.mem_union.mp hr with old | third
    · rcases Finset.mem_union.mp old with joinedRow | second
      · exact joined_holds h (phase (0,true) (by decide)) r joinedRow
      · obtain rfl := Finset.mem_singleton.mp second
        exact ⟨(4,true),by decide,phase (2,true) (by decide)⟩
    · obtain rfl := Finset.mem_singleton.mp third
      exact ⟨(6,true),by decide,phase (3,true) (by decide)⟩

private theorem remaining_card (f : Key) (D : Finset Nat) :
    (vars f).card ≤ ((vars f) \ D).card + D.card := by
  rw [Finset.card_sdiff_add_card]
  exact Finset.card_le_card Finset.subset_union_left

theorem broadcast_after_batch {g : Key} {D bits : Finset Nat} {a b : Nat} {s : Bool}
    (wire : SignedBroadcast g a b s) (aAway : a ∉ D) (bAway : b ∉ D)
    (many : 2 < ((vars g) \ D).card) :
    vars (residual g D bits) = vars g \ D ∧ SignedBroadcast (residual g D bits) a b s := by
  have untouched {w : Nat} (live : w ∈ (vars g) \ D) (wa : w ≠ a) (wb : w ≠ b) :
      busRow a b w s ∈ residual g D bits := by
    obtain ⟨h,wAway⟩ := Finset.mem_sdiff.mp live
    apply residual_keeps (wire.2.2.2 w h wa wb)
    intro l seen
    simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at seen
    rcases seen with rfl | rfl | rfl
    · exact aAway
    · exact bAway
    · exact wAway
  have two : ({a,b} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨w,wLive,wAway⟩ := Finset.exists_mem_notMem_of_card_lt_card (two.trans_lt many)
  have near := untouched wLive (fun e => wAway (Finset.mem_insert.mpr (Or.inl e)))
    (fun e => wAway (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e))))
  have aLive : a ∈ vars (residual g D bits) := mem_vars.mpr ⟨_,near,true,by simp [busRow]⟩
  have bLive : b ∈ vars (residual g D bits) := mem_vars.mpr ⟨_,near,true,by simp [busRow]⟩
  have names : vars (residual g D bits) = vars g \ D := by
    apply Finset.Subset.antisymm (vars_residual g D bits)
    intro x live
    by_cases first : x = a
    · exact first.symm ▸ aLive
    by_cases second : x = b
    · exact second.symm ▸ bLive
    exact mem_vars.mpr ⟨_,untouched live first second,s,by simp [busRow]⟩
  exact ⟨names,wire.1,aLive,bLive,fun w live => untouched (names ▸ live)⟩

private theorem copy_after_batch (f : Key) (e : Nat ↪ Nat) (D bits : Finset Nat) (small : D.card ≤ 2) :
    let g := rename e (SplitSigns.split f)
    vars (residual g D bits) = vars g \ D ∧
      2 < (vars (residual g D bits)).card ∧
      ∃ a b, SignedBroadcast (residual g D bits) a b true := by
  let g := rename e (SplitSigns.split f)
  let pre := (vars (SplitSigns.split f)).filter fun x => e x ∈ D
  have preSmall : pre.card ≤ D.card := by
    rw [← Finset.card_map e]
    apply Finset.card_le_card
    intro v used
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp used
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨i,left,right⟩ := SplitSigns.intact_pair true pre (preSmall.trans small)
  have bus := SplitSigns.has_broadcast f true i
  have first : e (SplitSigns.lo true i) ∉ D := fun bad => left (Finset.mem_filter.mpr ⟨bus.2.1,bad⟩)
  have last : e (SplitSigns.hi true i) ∉ D := fun bad => right (Finset.mem_filter.mpr ⟨bus.2.2.1,bad⟩)
  have base : 18 ≤ (vars g).card := by
    rw [vars_rename,Finset.card_map]
    exact SplitSigns.large f
  have many : 2 < ((vars g) \ D).card := by have h := remaining_card g D; omega
  obtain ⟨names,wire⟩ := broadcast_after_batch (bits := bits) (rename_broadcast e bus) first last many
  exact ⟨names,by rw [names]; exact many,_,_,wire⟩

private def bridges : Fin 3 → Row := ![bridge,bridgeTwo,bridgeThree]

private theorem bridges_present (g : Key) (i : Fin 3) : bridges i ∈ triple g := by
  fin_cases i
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

private theorem bridges_cross (i : Fin 3) :
    ∃ a b : Nat, a < 18 ∧ b < 18 ∧ (even a,true) ∈ bridges i ∧ (odd b,true) ∈ bridges i := by
  fin_cases i
  · exact ⟨0,0,by decide,by decide,by decide,by decide⟩
  · exact ⟨2,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,4,by decide,by decide,by decide,by decide⟩

private theorem intact_bridge (D : Finset Nat) (small : D.card ≤ 2) :
    ∃ i, ∀ l ∈ bridges i, l.1 ∉ D := by
  classical
  by_contra absent
  have touched (i : Fin 3) : ∃ v : ↥D, v.val ∈ Obligation.names (bridges i) := by
    by_contra miss
    apply absent
    refine ⟨i,fun l old used => ?_⟩
    exact miss ⟨⟨l.1,used⟩,Obligation.mem_names.mpr ⟨l.2,old⟩⟩
  choose hit belongs using touched
  have apart : ∀ i j : Fin 3, i ≠ j → Disjoint (Obligation.names (bridges i)) (Obligation.names (bridges j)) := by decide
  have injection : Function.Injective hit := by
    intro i j equal
    by_contra difference
    exact Finset.disjoint_left.mp (apart i j difference) (belongs i)
      ((congrArg Subtype.val equal).symm ▸ belongs j)
  have many := Fintype.card_le_of_injective hit injection
  simp only [Fintype.card_fin,Fintype.card_coe] at many
  omega

theorem triple_residual (f : Key) (D bits : Finset Nat) (small : D.card ≤ 2) :
    let g := triple (SplitSigns.split f)
    let child := residual g D bits
    vars child = vars g \ D ∧ Components.blocks child = {vars child} := by
  let g := SplitSigns.split f
  let full := triple g
  let child := residual full D bits
  let L := residual (rename even g) D bits
  let R := residual (rename odd g) D bits
  obtain ⟨leftNames,leftLarge,a,b,leftWire⟩ := copy_after_batch f even D bits small
  obtain ⟨rightNames,rightLarge,c,d,rightWire⟩ := copy_after_batch f odd D bits small
  have left : L ⊆ child := residual_mono
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) D bits
  have right : R ⊆ child := residual_mono (fun _ mem =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ mem)))) D bits
  have splitNames : vars full \ D = vars L ∪ vars R := by
    rw [vars_triple_sides f,leftNames,rightNames]
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  have names : vars child = vars full \ D := by
    apply Finset.Subset.antisymm (vars_residual _ _ _)
    rw [splitNames]
    exact Finset.union_subset (active_mono left) (active_mono right)
  obtain ⟨i,away⟩ := intact_bridge D small
  obtain ⟨u,w,uNear,wNear,first,last⟩ := bridges_cross i
  have crossing : bridges i ∈ child := residual_keeps (bridges_present g i) away
  have lLive : even u ∈ vars L := leftNames.symm ▸ Finset.mem_sdiff.mpr
    ⟨live_copy f even uNear,away _ first⟩
  have rLive : odd w ∈ vars R := rightNames.symm ▸ Finset.mem_sdiff.mpr
    ⟨live_copy f odd wNear,away _ last⟩
  exact ⟨names,one_component_of_link left right (names.trans splitNames)
    leftWire rightWire leftLarge rightLarge crossing first last lLive rLive⟩

theorem triple_component (f : Key) :
    Components.blocks (triple (SplitSigns.split f)) = {vars (triple (SplitSigns.split f))} := by
  have empty (g : Key) : residual g ∅ ∅ = g := by
    simp [BatchSeparators.residual,plan,Phase.restrictPlan,Obligation.names]
  simpa only [empty] using (triple_residual f ∅ ∅ (by decide)).2

theorem triple_no_batch (f : Key) : choose (triple (SplitSigns.split f)) 2 = none := by
  apply List.find?_eq_none.mpr
  intro D listed checked
  let g := SplitSigns.split f
  let full := triple g
  let child := residual full D ∅
  have small := (candidate_spec.mp listed).2.2
  have balanced : Balanced full D := of_decide_eq_true checked
  obtain ⟨names,whole⟩ := triple_residual f D ∅ small
  change vars child = vars full \ D at names
  change Components.blocks child = {vars child} at whole
  have side : (vars (rename even g)).card ≤ (vars full).card := by
    rw [vars_triple_sides f]
    exact Finset.card_le_card Finset.subset_union_left
  rw [vars_rename,Finset.card_map] at side
  have large : 18 ≤ (vars g).card := SplitSigns.large f
  have remain := remaining_card full D
  have half := child_half balanced (bits := ∅) (whole.symm ▸ Finset.mem_singleton_self (vars child))
  rw [names] at half
  omega

theorem triple_no_single (f : Key) : BalancedComponents.choose (triple (SplitSigns.split f)) = none := by
  apply List.find?_eq_none.mpr
  intro v _ checked
  let g := SplitSigns.split f
  let full := triple g
  let child := residual full {v} ∅
  have balanced : BalancedComponents.Balanced full v := of_decide_eq_true checked
  obtain ⟨names,whole⟩ := triple_residual f {v} ∅ (by simp)
  change vars child = vars full \ {v} at names
  change Components.blocks child = {vars child} at whole
  have shape : child = restrict full v false := residual_single _ _ false
  have side : (vars (rename even g)).card ≤ (vars full).card := by
    rw [vars_triple_sides f]
    exact Finset.card_le_card Finset.subset_union_left
  rw [vars_rename,Finset.card_map] at side
  have large : 18 ≤ (vars g).card := SplitSigns.large f
  have remain := remaining_card full {v}
  rw [Finset.card_singleton] at remain
  have half := balanced false (vars child) (shape ▸ (whole.symm ▸ Finset.mem_singleton_self (vars child)))
  rw [names] at half
  omega

theorem triple_batch_balanced (f : Key) : Balanced (triple (SplitSigns.split f)) {0,4,6} := by
  let g := SplitSigns.split f
  have zero : 0 ∈ vars g := split_live f (by decide)
  have one : 1 ∈ vars g := split_live f (by decide)
  have sizes := (congrArg Finset.card ((vars_triple f).trans (vars_double f))).trans
    (vars_joined_card g zero one)
  apply balanced_of_separated_shadow (even_odd_disjoint g) (by rw [Finset.card_map,sizes]) (by rw [Finset.card_map,sizes])
  intro row used
  change row ∈ shadow (triple g) {0,4,6} at used
  rw [triple,shadow_union] at used
  rcases Finset.mem_union.mp used with old | third
  · rw [← shadow_extend (double g) (show ({0,4} : Finset Nat) ⊆ {0,4,6} by decide)] at old
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp old
    have contained : Obligation.names (r.filter fun l => l.1 ∉ ({0,4,6} : Finset Nat)) ⊆ Obligation.names r := by
      intro v named
      obtain ⟨s,lit⟩ := Obligation.mem_names.mp named
      exact Obligation.mem_names.mpr ⟨s,(Finset.mem_filter.mp lit).1⟩
    exact (double_shadow_scopes (split_live f (by decide)) (split_live f (by decide)) zero one r hr).imp
      (contained.trans ·) (contained.trans ·)
  · have shrunk : shadow {bridgeThree} {0,4,6} = {({(9,true),(11,true)} : Row)} := by decide
    rw [shrunk] at third
    obtain rfl := Finset.mem_singleton.mp third
    exact Or.inr (show ({9,11} : Finset Nat) ⊆ (vars g).map odd from Finset.insert_subset_iff.mpr
      ⟨Finset.mem_map.mpr ⟨4,split_live f (by decide),rfl⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨5,split_live f (by decide),rfl⟩)⟩)

theorem triple_batch_found (f : Key) : (choose (triple (SplitSigns.split f)) 3).isSome := by
  apply choose_exists (D := {0,4,6}) _ (by decide) (by decide) (triple_batch_balanced f)
  rw [vars_triple_sides f]
  intro v used
  simp only [Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (live_copy f even (i := 0) (by decide))
  · exact Finset.mem_union_left _ (live_copy f even (i := 2) (by decide))
  · exact Finset.mem_union_left _ (live_copy f even (i := 3) (by decide))

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.triple_residual
#print axioms CanonicalResidual.CoverageJoin.triple_no_batch
#print axioms CanonicalResidual.CoverageJoin.triple_no_single
#print axioms CanonicalResidual.CoverageJoin.triple_batch_found
