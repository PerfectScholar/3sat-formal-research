import ResidualProbeSharedSeedPairCoverEliminateBlockPartition

/-! Eliminate the private variables of each part before touching its common interface. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Held

open Cslib.Logic.PL Cslib.Complexity Function
open CoverEliminate.Scope (Scopes erase)
open Blocks (Walk trim Together Schedules names_self together_append boundary_iff together_trim)

def privateOf (held : List Nat) (row : List Nat) : List Nat :=
  row.filter fun x => !held.contains x

theorem mem_privateOf {held row : List Nat} {x : Nat} :
    x ∈ privateOf held row ↔ x ∈ row ∧ x ∉ held := by
  simp [privateOf]

def privateNames (held : List Nat) (ss : Scopes) : List Nat :=
  privateOf held (Scope.names ss)

def Closed (held : List Nat) (ss : Scopes) : Prop := Scope.names ss ⊆ held

def PrivateSchedule (held : List Nat) (width : Nat) (ss : Scopes) (order : List Nat) : Prop :=
  ∃ out, Walk width ss order out ∧ (∀ x ∈ order, x ∉ held) ∧ Closed held out

def pick (held : List Nat) (width : Nat) (ss : Scopes) : Option Nat :=
  (privateNames held ss).find? fun v => decide ((Scope.boundary ss v).length ≤ width)

def record (held : List Nat) (width : Nat) (state : Scopes × List Nat) : Scopes × List Nat :=
  match pick held width state.1 with
  | none => state
  | some v => (trim state.1 v, v :: state.2)

def trace (held : List Nat) (width rounds : Nat) (ss : Scopes) : Scopes × List Nat :=
  (record held width)^[rounds] (ss, [])

def sweep (held : List Nat) (width : Nat) (ss : Scopes) : Option (List Nat) :=
  let state := trace held width (privateNames held ss).length ss
  if (privateNames held state.1).isEmpty then some state.2.reverse else none

def tryFirst (held : List Nat) (width : Nat) (ss : Scopes) (v : Nat) : Option (List Nat) :=
  if (Scope.boundary ss v).length ≤ width then
    (sweep held width (trim ss v)).map (v :: ·)
  else none

def repair (held : List Nat) (width : Nat) (ss : Scopes) : Option (List Nat) :=
  (sweep held width ss).orElse fun _ => (privateNames held ss).findSome? (tryFirst held width ss)

theorem pick_valid {held : List Nat} {width : Nat} {ss : Scopes} {v : Nat}
    (chosen : pick held width ss = some v) :
    v ∈ Scope.names ss ∧ v ∉ held ∧ (Scope.boundary ss v).length ≤ width := by
  obtain ⟨active,away⟩ := mem_privateOf.mp (List.mem_of_find?_eq_some chosen)
  exact ⟨active,away,of_decide_eq_true
    (List.find?_some (p := fun v => decide ((Scope.boundary ss v).length ≤ width)) chosen)⟩

private theorem trace_valid (held : List Nat) (width rounds : Nat) (ss : Scopes) :
    Walk width ss (trace held width rounds ss).2.reverse (trace held width rounds ss).1 ∧
      ∀ x ∈ (trace held width rounds ss).2.reverse, x ∉ held := by
  induction rounds with
  | zero => exact ⟨.nil ss, by simp [trace]⟩
  | succ n ih =>
    let state := trace held width n ss
    rw [trace, iterate_succ_apply', ← trace]
    change Walk width ss (record held width state).2.reverse (record held width state).1 ∧ _
    cases hp : pick held width state.1 with
    | none => simpa only [record,hp,state] using ih
    | some v =>
      obtain ⟨active,away,fits⟩ := pick_valid hp
      have step : Walk width state.1 [v] (trim state.1 v) := .step active fits (.nil _)
      have order := ih.1.append step
      have privateOnly : ∀ x ∈ state.2.reverse ++ [v], x ∉ held := by
        intro x hx
        rcases List.mem_append.mp hx with prior | last
        · exact ih.2 x prior
        · simpa only [List.mem_singleton.mp last] using away
      simpa only [record,hp,List.reverse_cons,state] using And.intro order privateOnly

theorem sweep_valid {held : List Nat} {width : Nat} {ss : Scopes} {order : List Nat}
    (made : sweep held width ss = some order) : PrivateSchedule held width ss order := by
  let state := trace held width (privateNames held ss).length ss
  by_cases done : (privateNames held state.1).isEmpty = true
  · have equal : state.2.reverse = order := by simpa [sweep,state,done] using made
    obtain ⟨walk,away⟩ := trace_valid held width (privateNames held ss).length ss
    refine ⟨state.1,equal ▸ walk,equal ▸ away,?_⟩
    intro x hx
    by_contra missing
    have appears : x ∈ privateNames held state.1 := mem_privateOf.mpr ⟨hx,missing⟩
    rw [List.isEmpty_iff.mp done] at appears
    exact List.not_mem_nil appears
  · simp [sweep,state,done] at made

theorem repair_valid {held : List Nat} {width : Nat} {ss : Scopes} {order : List Nat}
    (found : repair held width ss = some order) : PrivateSchedule held width ss order := by
  cases first : sweep held width ss with
  | some initial =>
    have eq : initial = order := by simpa [repair,first] using found
    exact sweep_valid (eq ▸ first)
  | none =>
    have made : (privateNames held ss).findSome? (tryFirst held width ss) = some order := by
      simpa [repair,first] using found
    obtain ⟨v,hv,offer⟩ := List.exists_of_findSome?_eq_some made
    obtain ⟨active,away⟩ := mem_privateOf.mp hv
    unfold tryFirst at offer
    split at offer <;> rename_i fits
    · cases finished : sweep held width (trim ss v) with
      | none => simp [finished] at offer
      | some rest =>
        have equal : v :: rest = order := by simpa [finished] using offer
        obtain ⟨out,tail,privateOnly,closed⟩ := sweep_valid finished
        refine ⟨out,equal ▸ Walk.step active fits tail,?_,closed⟩
        rw [← equal]
        intro x hx
        rcases List.mem_cons.mp hx with eq | later
        · simpa only [eq] using away
        · exact privateOnly x later
    · contradiction

theorem pivot_append {a b : Scopes} {v : Nat} (away : v ∉ Scope.names b) :
    Scope.boundary (a ++ b) v = Scope.boundary a v ∧ trim (a ++ b) v = trim a v ++ b := by
  have no : ∀ r ∈ b, r.contains v = false := by
    intro r hr
    apply Bool.eq_false_iff.mpr
    exact fun h => away (Scope.mem_names.mpr ⟨r,hr,List.contains_iff_mem.mp h⟩)
  have blank : Scope.touching b v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r h
    have both := List.mem_filter.mp h
    exact Bool.false_ne_true ((no r both.1).symm.trans both.2)
  have all : Scope.outside b v = b := List.filter_eq_self.mpr
    (fun r hr => by simp only [no r hr,Bool.not_false])
  have bounds : Scope.boundary (a ++ b) v = Scope.boundary a v := by
    unfold Scope.boundary Scope.touching
    rw [List.filter_append]
    change (Scope.names (Scope.touching a v ++ Scope.touching b v)).filter _ = _
    rw [blank,List.append_nil]
    rfl
  have tails : Scope.outside (a ++ b) v = Scope.outside a v ++ b := by
    change (b.filter fun r => !r.contains v) = b at all
    rw [Scope.outside,List.filter_append,all]
    rfl
  exact ⟨bounds,by simp only [trim,bounds,tails,List.cons_append]⟩

theorem walk_pivots {width : Nat} {ss out : Scopes} {order : List Nat}
    (walk : Walk width ss order out) : order ⊆ Scope.names ss := by
  induction walk with
  | nil => simp
  | step active _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact active
    · exact Blocks.trim_inside (ih later)

theorem walk_append_avoiding {width : Nat} {a out b : Scopes} {order : List Nat}
    (walk : Walk width a order out) (away : ∀ v ∈ order, v ∉ Scope.names b) :
    Walk width (a ++ b) order (out ++ b) := by
  induction walk with
  | nil => exact .nil _
  | @step start rest v later active fits _ ih =>
    have same := pivot_append (a := start) (away v List.mem_cons_self)
    have active' : v ∈ Scope.names (start ++ b) :=
      names_self.mpr (together_append.mpr (.inl (names_self.mp active)))
    apply Walk.step active' (same.1.symm ▸ fits)
    rw [same.2]
    exact ih (fun x hx => away x (List.mem_cons_of_mem _ hx))

theorem private_congr {held : List Nat} {width : Nat} {a b : Scopes} {order : List Nat}
    (route : PrivateSchedule held width a order)
    (same : ∀ x y, Together a x y ↔ Together b x y) : PrivateSchedule held width b order := by
  obtain ⟨out,walk,away,finish⟩ := route
  obtain ⟨last,path,eq⟩ := Blocks.scope_congruence walk same
  exact ⟨last,path,away,fun x hx => finish (names_self.mpr ((eq x x).mpr (names_self.mp hx)))⟩

theorem private_append_closed {held : List Nat} {width : Nat} {a b : Scopes} {order : List Nat}
    (route : PrivateSchedule held width a order) (closed : Closed held b) :
    PrivateSchedule held width (a ++ b) order := by
  obtain ⟨out,walk,away,finish⟩ := route
  refine ⟨out ++ b,walk_append_avoiding walk (fun x hx hy => away x hx (closed hy)),away,?_⟩
  intro x hx
  rcases together_append.mp (names_self.mp hx) with left | right
  · exact finish (names_self.mpr left)
  · exact closed (names_self.mpr right)

theorem private_join {held : List Nat} {width : Nat} {a b : Scopes} {first last : List Nat}
    (left : PrivateSchedule held width a first) (right : PrivateSchedule held width b last)
    (separate : ∀ x ∈ Scope.names a, x ∈ Scope.names b → x ∈ held) :
    PrivateSchedule held width (a ++ b) (first ++ last) := by
  obtain ⟨mid,walk,away,closed⟩ := left
  have start := walk_append_avoiding walk (fun x hx hy => away x hx (separate x (walk_pivots walk hx) hy))
  have suffix := private_congr (private_append_closed right closed) (b := mid ++ b)
    (fun x y => by simp only [together_append,or_comm])
  obtain ⟨out,tail,privateOnly,finish⟩ := suffix
  exact ⟨out,start.append tail,fun x hx => (List.mem_append.mp hx).elim (away x) (privateOnly x),finish⟩

def projected (held : List Nat) (ss : Scopes) : Scopes := ss.map (privateOf held)

def mount (held : List Nat) (ss : Scopes) (group : List Nat) : Scopes :=
  ss.filter fun r =>
    let row := privateOf held r
    !row.isEmpty && row.all group.contains

def blocks (held : List Nat) (ss : Scopes) : List Scopes :=
  (Blocks.groups (projected held ss)).map (mount held ss)

def heldOnly (held : List Nat) (ss : Scopes) : Scopes :=
  ss.filter fun row => (privateOf held row).isEmpty

theorem mem_mount {held group row : List Nat} {ss : Scopes} :
    row ∈ mount held ss group ↔ row ∈ ss ∧ privateOf held row ≠ [] ∧ privateOf held row ⊆ group := by
  simp [mount,List.all_eq_true]
  exact fun _ _ => ⟨fun all _ h => all _ h,fun sub _ h => sub h⟩

theorem mem_heldOnly {held row : List Nat} {ss : Scopes} :
    row ∈ heldOnly held ss ↔ row ∈ ss ∧ privateOf held row = [] := by
  simp [heldOnly]

theorem blocks_together (held : List Nat) (ss : Scopes) (x y : Nat) :
    Together ss x y ↔ Together ((blocks held ss).flatten ++ heldOnly held ss) x y := by
  rw [together_append]
  constructor
  · rintro ⟨r,hr,hx,hy⟩
    by_cases empty : privateOf held r = []
    · exact .inr ⟨r,mem_heldOnly.mpr ⟨hr,empty⟩,hx,hy⟩
    · obtain ⟨p,hp,sub⟩ := Blocks.each_scope_group (List.mem_map_of_mem (f := privateOf held) hr) empty
      refine .inl ⟨r,List.mem_flatten.mpr ⟨mount held ss p,?_,mem_mount.mpr ⟨hr,empty,sub⟩⟩,hx,hy⟩
      exact List.mem_map_of_mem hp
  · rintro (⟨r,hr,hx,hy⟩ | ⟨r,hr,hx,hy⟩)
    · obtain ⟨b,hb,inside⟩ := List.mem_flatten.mp hr
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨r,(mem_mount.mp inside).1,hx,hy⟩
    · exact ⟨r,(mem_heldOnly.mp hr).1,hx,hy⟩

theorem blocks_separate (held : List Nat) (ss : Scopes) :
    (blocks held ss).Pairwise (fun a b => ∀ x ∈ Scope.names a, x ∈ Scope.names b → x ∈ held) := by
  apply List.pairwise_map.mpr
  apply (CoverAdditive.parts_separated (g := Blocks.supportEdges (projected held ss)) (List.nodup_dedup _)).imp
  intro a b split x hx hy
  by_contra away
  obtain ⟨l,there,inL⟩ := Scope.mem_names.mp hx
  obtain ⟨r,over,inR⟩ := Scope.mem_names.mp hy
  exact (Finset.disjoint_left.mp split.apart)
    (List.mem_toFinset.mpr ((mem_mount.mp there).2.2 (mem_privateOf.mpr ⟨inL,away⟩)))
    (List.mem_toFinset.mpr ((mem_mount.mp over).2.2 (mem_privateOf.mpr ⟨inR,away⟩)))

theorem heldOnly_closed (held : List Nat) (ss : Scopes) : Closed held (heldOnly held ss) := by
  intro x hx
  obtain ⟨r,hr,inside⟩ := Scope.mem_names.mp hx
  by_contra away
  have appears : x ∈ privateOf held r := mem_privateOf.mpr ⟨inside,away⟩
  rw [(mem_heldOnly.mp hr).2] at appears
  exact List.not_mem_nil appears

def privateOrder (held : List Nat) (width : Nat) (ss : Scopes) : Option (List Nat) :=
  Blocks.combine ((blocks held ss).map (repair held width))

private theorem combine_valid {held : List Nat} {width : Nat} {parts : List Scopes} {order : List Nat}
    (aside : parts.Pairwise (fun a b => ∀ x ∈ Scope.names a, x ∈ Scope.names b → x ∈ held))
    (built : Blocks.combine (parts.map (repair held width)) = some order) :
    PrivateSchedule held width parts.flatten order := by
  induction parts generalizing order with
  | nil =>
    have eq : [] = order := by simpa [Blocks.combine] using built
    subst order
    exact ⟨[],.nil [],by simp,by intro x hx; simp [Scope.mem_names] at hx⟩
  | cons a tail ih =>
    have apart := List.pairwise_cons.mp aside
    rw [List.map_cons,Blocks.combine_cons] at built
    cases ha : repair held width a with
    | none => simp [ha] at built
    | some first =>
      cases ht : Blocks.combine (tail.map (repair held width)) with
      | none => simp [ha,ht] at built
      | some last =>
        have same : first ++ last = order := by simpa [ha,ht] using built
        rw [← same,List.flatten_cons]
        apply private_join (repair_valid ha) (ih apart.2 ht)
        intro x hx hy
        obtain ⟨r,hr,inside⟩ := Scope.mem_names.mp hy
        obtain ⟨b,hb,here⟩ := List.mem_flatten.mp hr
        exact apart.1 b hb x hx (Scope.mem_names.mpr ⟨r,here,inside⟩)

theorem privateOrder_valid {held : List Nat} {width : Nat} {ss : Scopes} {order : List Nat}
    (built : privateOrder held width ss = some order) : PrivateSchedule held width ss order :=
  private_congr (private_append_closed (combine_valid (blocks_separate held ss) built)
    (heldOnly_closed held ss)) (fun x y => (blocks_together held ss x y).symm)

theorem privateOrder_ready (held : List Nat) (width : Nat) (ss : Scopes) :
    (privateOrder held width ss).isSome = true ↔
      ∀ b ∈ blocks held ss, (repair held width b).isSome = true := by
  have passes : (((blocks held ss).map (repair held width)).all Option.isSome) = true ↔
      ∀ b ∈ blocks held ss, (repair held width b).isSome = true := by
    simp [List.all_eq_true]
  rw [← passes]
  unfold privateOrder Blocks.combine
  cases flag : ((blocks held ss).map (repair held width)).all Option.isSome <;> simp

theorem privateOrder_replay {held : List Nat} {limit width : Nat} {ts : Network} {order : List Nat}
    (built : privateOrder held width (erase ts) = some order) :
    ∃ out, Order.replay limit width order ts = some out ∧
      CoverEliminate.names out ⊆ held ∧ (Within limit out ↔ Within limit ts) := by
  obtain ⟨ss,walk,_,closed⟩ := privateOrder_valid built
  obtain ⟨out,replayed,shape⟩ := Walk.replay (limit := limit) (ts := ts) walk rfl
  have names : CoverEliminate.names out ⊆ held := by
    rw [← Scope.names_erase,shape]
    exact closed
  exact ⟨out,replayed,names,Order.replay_exact replayed⟩

theorem walk_retains {width : Nat} {ss out : Scopes} {order : List Nat} {v : Nat}
    (walk : Walk width ss order out) (active : v ∈ Scope.names ss) (away : v ∉ order) :
    v ∈ Scope.names out := by
  induction walk with
  | nil => exact active
  | @step start rest x later _ _ _ ih =>
    have ne : v ≠ x := fun eq => away (List.mem_cons.mpr (.inl eq))
    exact ih (names_self.mpr (together_trim.mpr ⟨ne,ne,.inl (names_self.mp active)⟩))
      (fun h => away (List.mem_cons_of_mem _ h))

def atHub (width : Nat) (ss : Scopes) (hub : Nat) : Option (List Nat) :=
  if (Scope.names ss).contains hub then
    (privateOrder [hub] width ss).map (· ++ [hub])
  else none

def schedule (width : Nat) (ss : Scopes) : Option (List Nat) :=
  (Scope.names ss).findSome? (atHub width ss)

theorem atHub_valid {width : Nat} {ss : Scopes} {hub : Nat} {order : List Nat}
    (built : atHub width ss hub = some order) : Schedules width ss order := by
  unfold atHub at built
  split at built <;> rename_i active
  · cases h : privateOrder [hub] width ss with
    | none => simp [h] at built
    | some first =>
      have same : first ++ [hub] = order := by simpa [h] using built
      obtain ⟨mid,walk,avoids,closed⟩ := privateOrder_valid h
      have retained : hub ∈ Scope.names mid :=
        walk_retains walk (List.contains_iff_mem.mp active) (fun hp => avoids hub hp List.mem_cons_self)
      have noBoundary : Scope.boundary mid hub = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hit,ne⟩ := boundary_iff.mp hx
        obtain ⟨r,hr,inR,_⟩ := hit
        exact ne (List.mem_singleton.mp (closed (Scope.mem_names.mpr ⟨r,hr,inR⟩)))
      have empty : Scope.names (trim mid hub) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have ne := (together_trim.mp (names_self.mp hx)).1
        exact ne (List.mem_singleton.mp (closed (Blocks.trim_inside hx)))
      have tail : Walk width mid [hub] (trim mid hub) :=
        .step retained (by simp [noBoundary]) (.nil _)
      exact ⟨trim mid hub,same ▸ walk.append tail,empty⟩
  · contradiction

theorem schedule_valid {width : Nat} {ss : Scopes} {order : List Nat}
    (built : schedule width ss = some order) : Schedules width ss order := by
  obtain ⟨hub,_,seen⟩ := List.exists_of_findSome?_eq_some built
  exact atHub_valid seen

def solve (limit width : Nat) (ts : Network) : Option Bool :=
  (schedule width (erase ts)).bind (fun order => Order.answer limit width order ts)

theorem solve_exact {limit width : Nat} {ts : Network} {b : Bool}
    (found : solve limit width ts = some b) : b = true ↔ Within limit ts := by
  cases planned : schedule width (erase ts) with
  | none => simp [solve,planned] at found
  | some order => exact Order.answer_exact (by simpa only [solve,planned,Option.bind_some] using found)

theorem solve_available (limit width : Nat) (ts : Network) :
    (solve limit width ts).isSome = (schedule width (erase ts)).isSome := by
  cases h : schedule width (erase ts) with
  | none => simp [solve,h]
  | some order =>
    obtain ⟨b,result⟩ := (schedule_valid h).answer (limit := limit) (ts := ts) rfl
    simp [solve,h,result]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Held
