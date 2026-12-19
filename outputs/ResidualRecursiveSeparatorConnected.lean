import ResidualFourCubeRecursiveSeparatorSummary

namespace CanonicalResidual.FourCube.RecursiveSeparator.Examples

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open Unate (Phases)

def addRows (q : Query) (extra : CNF Nat) : Query := (q.1 ++ extra,q.2)

def bg (q : Query) : CNF Nat := Component.union (ComponentFrames.frame q)

private theorem links_small (extra : CNF Nat) (unary : ∀ r ∈ extra,r.length ≤ 1) :
    Component.links extra = [] := by
  induction extra with
  | nil => rfl
  | cons r rs ih =>
    have bound := unary r List.mem_cons_self
    have rows := ih (fun s hs => unary s (List.mem_cons_of_mem _ hs))
    have none : Component.rowLinks r = [] := by
      rcases r with _ | ⟨l,ls⟩
      · rfl
      · have tail : ls = [] := List.length_eq_zero_iff.mp (by simpa using bound)
        simp [Component.rowLinks,tail]
    simpa [Component.links,none] using rows

private theorem edges_eq (q : Query) (extra : CNF Nat) (unary : ∀ r ∈ extra,r.length ≤ 1) :
    Component.links (bg (addRows q extra)) = Component.links (bg q) := by
  have gone : extra.flatMap Component.rowLinks = [] := links_small _ unary
  change Component.links ((q.1 ++ extra) ++ q.2.1) = Component.links (q.1 ++ q.2.1)
  simp [Component.links,List.flatMap_append,gone]

private theorem names_survive {q : Query} (extra : CNF Nat) {v : Nat}
    (hv : v ∈ (bg q).distinctVars) : v ∈ (bg (addRows q extra)).distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  have here : r ∈ bg (addRows q extra) := (List.mem_append.mp hr).elim
    (fun use => List.mem_append_left _ (List.mem_append_left _ use)) (List.mem_append_right _)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,here,b,hl⟩)

private theorem empty_fits (u : Phases) (none : u.2 = []) :
    PackedCover.room (ComponentFrames.localInput u) = true := by
  apply PackedCover.room_of_small_transversal (q := ComponentFrames.localQuery u) (s := (∅ : Finset Nat))
  · simp [ComponentFrames.localQuery,none]
  · simp [ComponentFrames.localQuery,none]
  · simp [ComponentFrames.localQuery,none]

private theorem room_eq {u w : Phases} (eq : u.2 = w.2) :
    PackedCover.room (ComponentFrames.localInput u) = PackedCover.room (ComponentFrames.localInput w) := by
  simp [PackedCover.room,ComponentFrames.localInput,ComponentFrames.localQuery,eq]

theorem ready_unary_append {q : Query} (ok : ComponentFrames.ready (q,ComponentFrames.parts q) = true)
    (extra : CNF Nat) (unary : ∀ r ∈ extra,r.length ≤ 1) :
    ComponentFrames.ready (addRows q extra,ComponentFrames.parts (addRows q extra)) = true := by
  obtain ⟨base,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨width,_⟩ := Bool.and_eq_true_iff.mp rest
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Context.widthCheck_exact _).mpr ?_,Bool.and_eq_true_iff.mpr ⟨width,?_⟩⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim ((Context.widthCheck_exact _).mp base r)
      (fun used => (unary r used).trans (by decide))
  · apply List.all_eq_true.mpr
    intro u hu
    by_cases no : u.2 = []
    · exact empty_fits u no
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ no
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    obtain ⟨inGuard,l,seen,near⟩ := TwoTerminal.mem_local.mp hr
    obtain ⟨seed,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hz)
    let old := bg q
    let new := bg (addRows q extra)
    let v := l.1
    let so := Component.zone old (Component.links old) v
    let sn := Component.zone new (Component.links new) v
    have oldName : v ∈ old.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ inGuard,l.2,seen⟩)
    have seedNow : v ∈ sn := Component.zone_seed (names_survive extra oldName)
    have rename : Component.zone new (Component.links new) seed = sn := Component.zone_eq_on_overlap near seedNow
    have oldListed : Component.slice (ComponentFrames.frame q) so ∈ ComponentFrames.parts q :=
      List.mem_map_of_mem (Component.zone_in_zones oldName)
    have oldReady := (ComponentFrames.ready_local ok _ oldListed).2
    apply (Eq.trans ?_ oldReady)
    apply room_eq
    change TwoTerminal.localRows q.2.1 (Component.zone new (Component.links new) seed) = TwoTerminal.localRows q.2.1 so
    rw [rename]
    unfold TwoTerminal.localRows
    apply List.filter_congr
    intro c hc
    apply Bool.eq_iff_iff.mpr
    simp only [TwoTerminal.touches_iff]
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    have oldVar : t.1 ∈ old.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,List.mem_append_right _ hc,t.2,ht⟩)
    have newVar : t.1 ∈ new.distinctVars := names_survive (q := q) extra oldVar
    have sameEdges : Component.links new = Component.links old := edges_eq q extra unary
    change t.1 ∈ Component.zone new (Component.links new) v ↔
      t.1 ∈ Component.zone old (Component.links old) v
    rw [Component.zone_mem,Component.zone_mem,sameEdges]
    simp [newVar,oldVar]

def connectedBy (p : Phases) (v : Nat) : Bool :=
  let f := Component.union p
  f.distinctVars.contains v &&
    f.distinctVars.all (fun w => w == v || f.contains [(v,true),(w,true)])

theorem single_part_of_links {q : Query} {v : Nat} {left right : Bool}
    (live : v ∈ (bg q).distinctVars)
    (links : ∀ w ∈ (bg q).distinctVars,w ≠ v → [(v,left),(w,right)] ∈ bg q)
    (ne : ComponentFrames.noEmpty (ComponentFrames.frame q) = true)
    (u : Phases) : u ∈ ComponentFrames.parts q ↔ u = ComponentFrames.frame q := by
  let p := ComponentFrames.frame q
  let f := Component.union p
  let zone := Component.zone f (Component.links f) v
  have root : v ∈ zone := Component.zone_seed live
  have contains (w : Nat) (hw : w ∈ f.distinctVars) : w ∈ zone := by
    by_cases same : w = v
    · simpa only [same] using root
    · exact Component.zone_holds_row (l := (v,left)) (m := (w,right))
        (links w hw same) List.mem_cons_self (by simp) root
  have proper : ([] : Clause Nat) ∉ p.1 ∧ ([] : Clause Nat) ∉ p.2 := by
    simpa [ComponentFrames.noEmpty] using ne
  have cover (b : Bool) : TwoTerminal.localRows (Component.side p b) zone = Component.side p b := by
    apply List.filter_eq_self.mpr
    intro r hr
    have nonempty : r ≠ [] := by
      intro e
      subst r
      cases b
      · exact proper.1 hr
      · exact proper.2 hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
    have used : r ∈ f := by
      cases b
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ hr
    exact (TwoTerminal.touches_iff ..).mpr ⟨l,hl,
      contains _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩))⟩
  have whole : Component.slice p zone = p := Prod.ext (cover false) (cover true)
  constructor
  · intro used
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hz)
    have eq := Component.zone_eq_on_overlap (Component.zone_seed hw) (contains w hw)
    change Component.slice p (Component.zone f (Component.links f) w) = p
    exact (congrArg (Component.slice p) eq).trans whole
  · intro eq
    subst u
    have listed : Component.slice p zone ∈ ComponentFrames.parts q :=
      List.mem_map_of_mem (Component.zone_in_zones live)
    simpa only [whole] using listed

theorem single_part {q : Query} {v : Nat} (flag : connectedBy (ComponentFrames.frame q) v = true)
    (ne : ComponentFrames.noEmpty (ComponentFrames.frame q) = true)
    (u : Phases) : u ∈ ComponentFrames.parts q ↔ u = ComponentFrames.frame q := by
  obtain ⟨name,all⟩ := Bool.and_eq_true_iff.mp flag
  apply single_part_of_links (left := true) (right := true) (List.contains_iff_mem.mp name) ?_ ne u
  intro w hw ne
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all w hw) with same | linked
  · exact (ne (beq_iff_eq.mp same)).elim
  · exact List.contains_iff_mem.mp linked

end CanonicalResidual.FourCube.RecursiveSeparator.Examples
