import ResidualFourCubeSeparatorSummary
import ResidualComponentFramesFamily

namespace CanonicalResidual.FourCube.Separator.Examples

open Cslib.Logic.PL ProjectionWidth
open Unate (Phases)
open Guarded (Query)

private def baseFrame (q : Query) := Component.union (ComponentFrames.frame q)

def linksTo (v : Nat) (ns : List Nat) : CNF Nat := ns.map fun w => [(v,true),(w,true)]

private def pinsFor (ns : List Nat) : CNF Nat := ns.map fun w => [(w,true)]

def joined (q : Query) (v : Nat) : Query :=
  (q.1 ++ linksTo v (baseFrame q).distinctVars,q.2)

def unitsAdded (q : Query) : Query :=
  (q.1 ++ pinsFor (baseFrame q).distinctVars,q.2)

private theorem pins_links (ns : List Nat) : Component.links (pinsFor ns) = [] := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [pinsFor,Component.links,Component.rowLinks] at ih ⊢

private theorem units_scope (q : Query) {v : Nat} :
    v ∈ (baseFrame (unitsAdded q)).distinctVars ↔ v ∈ (baseFrame q).distinctVars := by
  simp only [CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,hl⟩
    rcases List.mem_append.mp hr with before | wide
    · rcases List.mem_append.mp before with old | unit
      · exact ⟨r,List.mem_append_left _ old,b,hl⟩
      · obtain ⟨w,live,rfl⟩ := List.mem_map.mp unit
        have eq : (v,b) = (w,true) := List.mem_singleton.mp hl
        have nameEq : v = w := congrArg Prod.fst eq
        subst v
        exact CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
    · exact ⟨r,List.mem_append_right _ wide,b,hl⟩
  · rintro ⟨r,hr,b,hl⟩
    have there : r ∈ baseFrame (unitsAdded q) := (List.mem_append.mp hr).elim
      (fun old => List.mem_append_left _ (List.mem_append_left _ old)) (List.mem_append_right _)
    exact ⟨r,there,b,hl⟩

private theorem units_edges (q : Query) : Component.links (baseFrame (unitsAdded q)) = Component.links (baseFrame q) := by
  change Component.links ((q.1 ++ pinsFor (baseFrame q).distinctVars) ++ q.2.1) =
    Component.links (q.1 ++ q.2.1)
  simp [Component.links,List.flatMap_append,show (pinsFor (baseFrame q).distinctVars).flatMap Component.rowLinks = [] from pins_links _]

private theorem local_same (f : CNF Nat) {s t : List Nat} (equal : ∀ v,v ∈ s ↔ v ∈ t) :
    TwoTerminal.localRows f s = TwoTerminal.localRows f t := by
  unfold TwoTerminal.localRows
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [TwoTerminal.touches_iff,equal]

theorem ready_units {q : Query} (ok : ComponentFrames.ready (q,ComponentFrames.parts q) = true) :
    ComponentFrames.ready (unitsAdded q,ComponentFrames.parts (unitsAdded q)) = true := by
  obtain ⟨thin,tails⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨wide,partOk⟩ := Bool.and_eq_true_iff.mp tails
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Context.widthCheck_exact _).mpr ?_,Bool.and_eq_true_iff.mpr ⟨wide,?_⟩⟩
  · intro r hr
    rcases List.mem_append.mp hr with old | unit
    · exact (Context.widthCheck_exact _).mp thin r old
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp unit
      simp
  · apply List.all_eq_true.mpr
    intro u made
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp made
    obtain ⟨v,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    let f := baseFrame q
    let changed := baseFrame (unitsAdded q)
    let old := Component.zone f (Component.links f) v
    let new := Component.zone changed (Component.links changed) v
    have present : Component.slice (ComponentFrames.frame q) old ∈ ComponentFrames.parts q :=
      List.mem_map_of_mem (Component.zone_in_zones (units_scope q |>.mp live))
    have older := List.all_eq_true.mp partOk _ present
    have onNames (w : Nat) : w ∈ new ↔ w ∈ old := by
      simp only [new,old,Component.zone_mem]
      exact and_congr (units_scope q) (by rw [units_edges q])
    have same : TwoTerminal.localRows q.2.1 new = TwoTerminal.localRows q.2.1 old := local_same _ onNames
    change PackedCover.room (ComponentFrames.localInput (Component.slice (ComponentFrames.frame (unitsAdded q)) new)) = true
    change PinSummary.ExteriorScope.Polarity.enough _ _ = true at older ⊢
    change PinSummary.ExteriorScope.Polarity.enough (PackedCover.budget (TwoTerminal.localRows q.2.1 new))
      (PackedCover.transversal (TwoTerminal.localRows q.2.1 new)) = true
    rw [same]
    exact older

private theorem restrict_concat (x y : CNF Nat) (v : Nat) (b : Bool) :
    (x++y : CNF Nat).restrict v b = x.restrict v b ++ y.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem restrict_links_true (v : Nat) (ns : List Nat) : (linksTo v ns).restrict v true = [] := by
  simp [CNF.restrict,linksTo]

private theorem restrict_links_false (v : Nat) (ns : List Nat) (absent : v ∉ ns) :
    (linksTo v ns).restrict v false = pinsFor ns := by
  induction ns with
  | nil => rfl
  | cons w ns ih =>
    have rest : v ∉ ns := fun h => absent (List.mem_cons_of_mem _ h)
    have neq : w ≠ v := fun eq => absent (eq ▸ List.mem_cons_self)
    have tail := ih rest
    simp [CNF.restrict,linksTo,pinsFor] at tail
    simp [CNF.restrict,linksTo,pinsFor,neq,tail]

theorem joined_ready_cut {q : Query} (ok : ComponentFrames.ready (q,ComponentFrames.parts q) = true)
    {v : Nat} (absent : v ∉ (baseFrame q).vars) : admissible (trial (ComponentFrames.frame (joined q v)) v) = true := by
  have notB : v ∉ q.1.vars := by
    intro h
    obtain ⟨r,hr,b,l⟩ := CNF.mem_vars.mp h
    exact absent (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,b,l⟩)
  have notR : v ∉ q.2.1.vars := by
    intro h
    obtain ⟨r,hr,b,l⟩ := CNF.mem_vars.mp h
    exact absent (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,b,l⟩)
  have notNames : v ∉ (baseFrame q).distinctVars := fun h => absent (CNF.mem_distinctVars.mp h)
  have hi : (restricted (ComponentFrames.frame (joined q v)) v true).1 =
      q.1 := by
    change ((q.1 ++ linksTo v (baseFrame q).distinctVars : CNF Nat).restrict v true) = q.1
    rw [restrict_concat,CNF.restrict_eq_self_of_notMem_vars notB,restrict_links_true,List.append_nil]
  have lo : (restricted (ComponentFrames.frame (joined q v)) v false).1 =
      (unitsAdded q).1 := by
    change ((q.1 ++ linksTo v (baseFrame q).distinctVars : CNF Nat).restrict v false) = _
    rw [restrict_concat,CNF.restrict_eq_self_of_notMem_vars notB,restrict_links_false _ _ notNames]
    rfl
  have guards (b : Bool) : (restricted (ComponentFrames.frame (joined q v)) v b).2.1 = q.2.1 :=
    CNF.restrict_eq_self_of_notMem_vars notR
  have ready_same {p q : Query} (sameB : p.1 = q.1) (sameG : p.2.1 = q.2.1)
      (known : ComponentFrames.ready (q,ComponentFrames.parts q) = true) :
      ComponentFrames.ready (p,ComponentFrames.parts p) = true := by
    simpa only [ComponentFrames.ready,ComponentFrames.parts,ComponentFrames.frame,sameB,sameG] using known
  exact Bool.and_eq_true_iff.mpr ⟨ready_same lo (guards false) (ready_units ok),ready_same hi (guards true) ok⟩

private theorem link_mem (q : Query) (v w : Nat) (used : w ∈ (baseFrame q).distinctVars) :
    [(v,true),(w,true)] ∈ baseFrame (joined q v) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem used))

private theorem hub_live {q : Query} {v : Nat} (existsName : (baseFrame q).distinctVars ≠ []) :
    v ∈ (baseFrame (joined q v)).distinctVars := by
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ existsName
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,link_mem q v w hw,true,List.mem_cons_self⟩)

private theorem joined_name {q : Query} {v w : Nat} (used : w ∈ (baseFrame (joined q v)).distinctVars) :
    w = v ∨ w ∈ (baseFrame q).distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with left | right
  · rcases List.mem_append.mp left with original | link
    · exact Or.inr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ original,b,hl⟩))
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp link
      rcases List.mem_cons.mp hl with a | tail
      · exact Or.inl (congrArg Prod.fst a)
      · have e : w = x := congrArg Prod.fst (List.mem_singleton.mp tail)
        exact Or.inr (by rw [e]; exact hx)
  · exact Or.inr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ right,b,hl⟩))

theorem joined_parts {q : Query} {v : Nat} (nonempty : (baseFrame q).distinctVars ≠ [])
    (noEmpty : ComponentFrames.noEmpty (ComponentFrames.frame (joined q v)) = true)
    (u : Phases) : u ∈ ComponentFrames.parts (joined q v) ↔ u = ComponentFrames.frame (joined q v) := by
  let p := ComponentFrames.frame (joined q v)
  let f := Component.union p
  let s := Component.zone f (Component.links f) v
  have live : v ∈ f.distinctVars := hub_live nonempty
  have seed : v ∈ s := Component.zone_seed live
  have all (w : Nat) (used : w ∈ f.distinctVars) : w ∈ s := by
    rcases joined_name used with rfl | inside
    · exact seed
    · exact Component.zone_holds_row (l := (v,true)) (m := (w,true))
        (link_mem q v w inside) List.mem_cons_self (by simp) seed
  have proper : ([] : Clause Nat) ∉ p.1 ∧ ([] : Clause Nat) ∉ p.2 := by
    simpa [ComponentFrames.noEmpty] using noEmpty
  have allRows (b : Bool) : TwoTerminal.localRows (Component.side p b) s = Component.side p b := by
    apply List.filter_eq_self.mpr
    intro r hr
    have ne : r ≠ [] := by
      intro eq
      subst r
      cases b
      · exact proper.1 hr
      · exact proper.2 hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ ne
    have used : r ∈ f := by
      cases b
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ hr
    exact (TwoTerminal.touches_iff ..).mpr
      ⟨l,hl,all l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩))⟩
  have equal : Component.slice p s = p := Prod.ext (allRows false) (allRows true)
  constructor
  · intro existsIn
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp existsIn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ht)
    have eq := Component.zone_eq_on_overlap (Component.zone_seed hw) (all w hw)
    change Component.slice p (Component.zone f (Component.links f) w) = p
    exact (congrArg (Component.slice p) eq).trans equal
  · intro same
    subst u
    have listed : Component.slice p s ∈ ComponentFrames.parts (joined q v) :=
      List.mem_map_of_mem (Component.zone_in_zones live)
    simpa only [equal] using listed

private def old (sign : Bool) : Query := ComponentFrames.Examples.family 11 sign

def connected (sign : Bool) : Query := joined (old sign) 6

private theorem hub_absent (sign : Bool) : 6 ∉ (baseFrame (old sign)).vars := by
  cases sign <;> decide +kernel

private theorem old_names (sign : Bool) : (baseFrame (old sign)).distinctVars ≠ [] := by
  cases sign <;> decide +kernel

private theorem no_empty (sign : Bool) : ComponentFrames.noEmpty (ComponentFrames.frame (connected sign)) = true := by
  cases sign <;> decide +kernel

theorem connected_one_part (sign : Bool) (p : Phases) :
    p ∈ ComponentFrames.parts (connected sign) ↔ p = ComponentFrames.frame (connected sign) :=
  joined_parts (old_names sign) (no_empty sign) p

theorem connected_cut_ready (sign : Bool) :
    admissible (trial (ComponentFrames.frame (connected sign)) 6) = true :=
  joined_ready_cut (ComponentFrames.Examples.family_ready 11 sign) (hub_absent sign)

private theorem reject_of_missing_room {q : Query} {u : Phases} (listed : u ∈ ComponentFrames.parts q)
    (miss : PackedCover.room (ComponentFrames.localInput u) = false) :
    ComponentFrames.ready (q,ComponentFrames.parts q) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Bool.false_ne_true (miss.symm.trans (ComponentFrames.ready_local h u listed).2)

private theorem local_room_eq {u : Phases} {q : Query} (same : u.2 = q.2.1) :
    PackedCover.room (ComponentFrames.localInput u) = PackedCover.room (q,PackedCover.transversal q.2.1) := by
  simp [PackedCover.room,ComponentFrames.localInput,ComponentFrames.localQuery,same]

theorem prior_over_budget : ComponentFrames.ready (connected true,ComponentFrames.parts (connected true)) = false := by
  apply reject_of_missing_room ((connected_one_part true (ComponentFrames.frame (connected true))).mpr rfl)
  have equal := local_room_eq (u := ComponentFrames.frame (connected true)) (q := old true) rfl
  exact equal.trans ComponentFrames.Examples.global_over_budget.1

private theorem plan_of_cut {p : Phases} {v : Nat} (live : v ∈ (Component.union p).distinctVars)
    (accepted : admissible (trial p v) = true) : (plan p).isSome = true := by
  obtain ⟨_,picked⟩ := choose_exists live accepted
  unfold plan
  split
  · rfl
  · rw [picked]
    rfl

private theorem test_from_plans {q : Query} (thin : Context.widthCheck q.1 = true)
    (wide : (q.2.1.all (fun r => decide (r.length ≤ 3))) = true)
    (each : ∀ p ∈ ComponentFrames.parts q,(plan p).isSome = true) : test (q,plans q) = true := by
  have list : (plans q).all Option.isSome = true := by
    simp only [plans,List.all_eq_true,List.forall_mem_map]
    exact each
  exact Bool.and_eq_true_iff.mpr ⟨thin,Bool.and_eq_true_iff.mpr ⟨wide,list⟩⟩

theorem connected_ready (sign : Bool) : test (connected sign,plans (connected sign)) = true := by
  obtain ⟨thin,rest⟩ := Bool.and_eq_true_iff.mp (ComponentFrames.Examples.family_ready 11 sign)
  have wide := (Bool.and_eq_true_iff.mp rest).1
  refine test_from_plans (q := connected sign) ?_ wide ?_
  · apply (Context.widthCheck_exact _).mpr
    intro r hr
    rcases List.mem_append.mp hr with oldRow | linked
    · exact (Context.widthCheck_exact _).mp thin r oldRow
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp linked
      simp
  · intro u listed
    have eq := (connected_one_part sign u).mp listed
    rw [eq]
    exact plan_of_cut (hub_live (old_names sign)) (connected_cut_ready sign)

private def positiveFormula : CNF Nat :=
  ComponentFrames.Examples.formula 11 ++ linksTo 6 (baseFrame (old true)).distinctVars

private theorem positive_exact (a : Nat → Bool) :
    Guarded.Holds (connected true) a ↔ positiveFormula.eval a = true := by
  simp only [connected,joined,Guarded.Holds,positiveFormula,CNF.eval_append,Bool.and_eq_true]
  rw [← ComponentFrames.Examples.positive_exact]
  exact ⟨fun ⟨⟨b,links⟩,g,m⟩ => ⟨⟨b,g,m⟩,links⟩,fun ⟨⟨b,g,m⟩,links⟩ => ⟨⟨b,links⟩,g,m⟩⟩

private theorem positive_width : Context.Binary positiveFormula := by
  decide +kernel

theorem positive_compiled : ∃ g,synth (connected true) = some g := by
  apply synth_of_majority (connected_ready true)
  intro a b c ha hb hc
  exact (positive_exact _).mpr (BinaryCoreSummary.widthTwo_majority _ positive_width a b c
    ((positive_exact _).mp ha) ((positive_exact _).mp hb) ((positive_exact _).mp hc))

private def simple : Phases := ([],[[(0,true)]])

theorem separator_pins_retained :
    trySplit (0,form (after simple 0 false),form (after simple 0 true)) [(0,false)] = false ∧
    trySplit (0,form (after simple 0 false),form (after simple 0 true)) [(0,true)] = true := by
  decide +kernel

end CanonicalResidual.FourCube.Separator.Examples
