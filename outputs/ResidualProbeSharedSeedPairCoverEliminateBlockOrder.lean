import ResidualProbeSharedSeedPairCoverEliminateOrder

/-! Scope schedules transport across equivalent incidence and independent blocks. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks

open Cslib.Logic.PL Cslib.Complexity Function
open CoverEliminate.Scope (Scopes erase)

def trim (ss : Scopes) (v : Nat) : Scopes := Scope.boundary ss v :: Scope.outside ss v

def Together (ss : Scopes) (x y : Nat) : Prop := ∃ r ∈ ss, x ∈ r ∧ y ∈ r

def Disjoint (a b : Scopes) : Prop := ∀ x ∈ Scope.names a, x ∉ Scope.names b

theorem names_self {ss : Scopes} {x : Nat} : x ∈ Scope.names ss ↔ Together ss x x := by
  simp [Together,Scope.mem_names]

theorem together_symm {ss : Scopes} {x y : Nat} (h : Together ss x y) : Together ss y x := by
  obtain ⟨r,hr,hx,hy⟩ := h
  exact ⟨r,hr,hy,hx⟩

theorem together_append {a b : Scopes} {x y : Nat} :
    Together (a ++ b) x y ↔ Together a x y ∨ Together b x y := by
  simp only [Together,List.mem_append]
  constructor
  · rintro ⟨r,left | right,hx,hy⟩
    · exact .inl ⟨r,left,hx,hy⟩
    · exact .inr ⟨r,right,hx,hy⟩
  · rintro (⟨r,left,hx,hy⟩ | ⟨r,right,hx,hy⟩)
    · exact ⟨r,.inl left,hx,hy⟩
    · exact ⟨r,.inr right,hx,hy⟩

theorem boundary_iff {ss : Scopes} {x v : Nat} :
    x ∈ Scope.boundary ss v ↔ Together ss x v ∧ x ≠ v := by
  simp only [Scope.boundary,List.mem_filter,bne_iff_ne,Scope.mem_names,Scope.touching,
    List.contains_iff_mem,Together]
  constructor
  · rintro ⟨⟨r,⟨hr,hv⟩,hx⟩,away⟩
    exact ⟨⟨r,hr,hx,hv⟩,away⟩
  · rintro ⟨⟨r,hr,hx,hv⟩,away⟩
    exact ⟨⟨r,⟨hr,hv⟩,hx⟩,away⟩

theorem together_trim {ss : Scopes} {v x y : Nat} :
    Together (trim ss v) x y ↔ x ≠ v ∧ y ≠ v ∧
      (Together ss x y ∨ Together ss x v ∧ Together ss y v) := by
  constructor
  · rintro ⟨r,hr,hx,hy⟩
    rcases List.mem_cons.mp hr with rfl | other
    · exact ⟨(boundary_iff.mp hx).2,(boundary_iff.mp hy).2,
        .inr ⟨(boundary_iff.mp hx).1,(boundary_iff.mp hy).1⟩⟩
    · obtain ⟨before,away⟩ := List.mem_filter.mp other
      have missing : v ∉ r := by simpa using away
      exact ⟨fun eq => missing (eq ▸ hx),fun eq => missing (eq ▸ hy),.inl ⟨r,before,hx,hy⟩⟩
  · rintro ⟨xv,yv,known | ⟨xTo,yTo⟩⟩
    · obtain ⟨r,hr,hx,hy⟩ := known
      by_cases touches : v ∈ r
      · exact ⟨_,List.mem_cons_self,boundary_iff.mpr ⟨⟨r,hr,hx,touches⟩,xv⟩,
          boundary_iff.mpr ⟨⟨r,hr,hy,touches⟩,yv⟩⟩
      · exact ⟨r,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr,by simp [touches]⟩),hx,hy⟩
    · exact ⟨_,List.mem_cons_self,boundary_iff.mpr ⟨xTo,xv⟩,boundary_iff.mpr ⟨yTo,yv⟩⟩

theorem trim_inside {ss : Scopes} {x v : Nat} (h : x ∈ Scope.names (trim ss v)) :
    x ∈ Scope.names ss := by
  rcases (together_trim.mp (names_self.mp h)).2.2 with same | ⟨touches,_⟩
  · exact names_self.mpr same
  · obtain ⟨r,hr,hx,_⟩ := touches
    exact Scope.mem_names.mpr ⟨r,hr,hx⟩

inductive Walk (width : Nat) : Scopes → List Nat → Scopes → Prop
  | nil (ss : Scopes) : Walk width ss [] ss
  | step {ss out : Scopes} {v : Nat} {order : List Nat} :
      v ∈ Scope.names ss → (Scope.boundary ss v).length ≤ width →
      Walk width (trim ss v) order out → Walk width ss (v::order) out

def Schedules (width : Nat) (ss : Scopes) (order : List Nat) : Prop :=
  ∃ out, Walk width ss order out ∧ Scope.names out = []

theorem Walk.append {width : Nat} {ss mid out : Scopes} {first last : List Nat}
    (a : Walk width ss first mid) (b : Walk width mid last out) : Walk width ss (first ++ last) out := by
  induction a with
  | nil => exact b
  | step active fits _ ih => exact .step active fits (ih b)

theorem Walk.carry {width : Nat} {ss out : Scopes} {order : List Nat} (route : Walk width ss order out) :
    Scope.names out ⊆ Scope.names ss := by
  induction route with
  | nil => exact fun _ h => h
  | step _ _ _ ih => exact fun _ h => trim_inside (ih h)

theorem scope_congruence {width : Nat} {a final : Scopes} {order : List Nat}
    (walk : Walk width a order final) {b : Scopes}
    (same : ∀ x y, Together a x y ↔ Together b x y) :
    ∃ out, Walk width b order out ∧ ∀ x y, Together final x y ↔ Together out x y := by
  induction walk generalizing b with
  | nil => exact ⟨b,.nil b,same⟩
  | @step start rest v remaining ha fits later ih =>
    have active : v ∈ Scope.names b := names_self.mpr ((same v v).mp (names_self.mp ha))
    have neighbor : Scope.boundary b v ⊆ Scope.boundary start v := by
      intro x hx
      exact boundary_iff.mpr ⟨(same x v).mpr (boundary_iff.mp hx).1,(boundary_iff.mp hx).2⟩
    have small := ((Scope.boundary_nodup b v).length_le_of_subset neighbor).trans fits
    have laterSame (x y : Nat) : Together (trim start v) x y ↔ Together (trim b v) x y := by
      simp only [together_trim,same]
    obtain ⟨out,done,relation⟩ := ih laterSame
    exact ⟨out,.step active small done,relation⟩

theorem Schedules.congr {width : Nat} {a b : Scopes} {order : List Nat}
    (h : Schedules width a order) (same : ∀ x y, Together a x y ↔ Together b x y) :
    Schedules width b order := by
  obtain ⟨out,walk,empty⟩ := h
  obtain ⟨out',walk',same'⟩ := scope_congruence walk same
  refine ⟨out',walk',List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro x hx
  have active := names_self.mpr ((same' x x).mpr (names_self.mp hx))
  simp [empty] at active

private theorem separates_step {a b : Scopes} {v : Nat} (dis : Disjoint a b) (hv : v ∈ Scope.names a) :
    trim (a ++ b) v = trim a v ++ b := by
  have no : ∀ row ∈ b, row.contains v = false := by
    intro r hr
    apply Bool.eq_false_iff.mpr
    exact fun h => dis v hv (Scope.mem_names.mpr ⟨r,hr,List.contains_iff_mem.mp h⟩)
  have blank : Scope.touching b v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row h
    have both := List.mem_filter.mp h
    exact Bool.false_ne_true ((no row both.1).symm.trans both.2)
  have all : Scope.outside b v = b := List.filter_eq_self.mpr
    (fun r hr => by simp only [no r hr,Bool.not_false])
  have bounds : Scope.boundary (a ++ b) v = Scope.boundary a v := by
    unfold Scope.boundary Scope.touching
    rw [List.filter_append]
    change (Scope.names (Scope.touching a v ++ Scope.touching b v)).filter _ =
      (Scope.names (Scope.touching a v)).filter _
    rw [blank,List.append_nil]
  have tails : Scope.outside (a ++ b) v = Scope.outside a v ++ b := by
    change (b.filter fun r => !r.contains v) = b at all
    rw [Scope.outside,List.filter_append,all]
    rfl
  unfold trim
  rw [bounds,tails]
  rfl

theorem Walk.append_scope {width : Nat} {a out b : Scopes} {order : List Nat}
    (walk : Walk width a order out) (split : Disjoint a b) : Walk width (a ++ b) order (out ++ b) := by
  induction walk with
  | nil => exact .nil _
  | @step start rest v later active fits tail ih =>
    have active' : v ∈ Scope.names (start ++ b) :=
      names_self.mpr (together_append.mpr (.inl (names_self.mp active)))
    have small : (Scope.boundary (start ++ b) v).length ≤ width := by
      refine ((Scope.boundary_nodup (start ++ b) v).length_le_of_subset ?_).trans fits
      intro x hx
      obtain ⟨coupled,away⟩ := boundary_iff.mp hx
      have fromStart : Together start x v := (together_append.mp coupled).resolve_right (fun after => by
        obtain ⟨r,hr,_,need⟩ := after
        exact split v active (Scope.mem_names.mpr ⟨r,hr,need⟩))
      exact boundary_iff.mpr ⟨fromStart,away⟩
    apply Walk.step active' small
    rw [separates_step split active]
    exact ih (fun x hx => split x (trim_inside hx))

theorem Schedules.join {width : Nat} {a b : Scopes} {first last : List Nat}
    (left : Schedules width a first) (right : Schedules width b last) (split : Disjoint a b) :
    Schedules width (a ++ b) (first ++ last) := by
  obtain ⟨closed,leftWalk,leftEmpty⟩ := left
  have after : Schedules width (closed ++ b) last := right.congr (by
    intro x y
    rw [together_append]
    exact ⟨Or.inr,fun h => h.resolve_left (fun l => by
      obtain ⟨r,hr,hx,_⟩ := l
      have seen := Scope.mem_names.mpr ⟨r,hr,hx⟩
      simp [leftEmpty] at seen)⟩)
  obtain ⟨out,rightWalk,empty⟩ := after
  exact ⟨out,(leftWalk.append_scope split).append rightWalk,empty⟩

theorem Walk.replay {limit width : Nat} {ss out : Scopes} {order : List Nat}
    (route : Walk width ss order out) {ts : Network} (shape : erase ts = ss) :
    ∃ result, Order.replay limit width order ts = some result ∧ erase result = out := by
  induction route generalizing ts with
  | nil => exact ⟨ts,rfl,shape⟩
  | @step ss out v rest hv fits tail ih =>
    let next := emit limit width ts v :: outside ts v
    have nextShape : erase next = trim ss v := by
      simp only [next,erase,List.map_cons]
      change CoverEliminate.boundary ts v :: erase (CoverEliminate.outside ts v) = trim ss v
      rw [← Scope.boundary_erase,← Scope.outside_erase,shape]
      rfl
    obtain ⟨result,path,close⟩ := ih nextShape
    refine ⟨result,?_,close⟩
    change Order.replay limit width ([v] ++ rest) ts = some result
    rw [Order.replay_append]
    change (Order.takePivot limit width ts v).bind (Order.replay limit width rest) = some result
    have widthOK : (CoverEliminate.boundary ts v).length ≤ width := by rw [← Scope.boundary_erase,shape]; exact fits
    simpa only [Order.takePivot,widthOK,ite_true,Option.bind_some,next] using path

theorem Schedules.answer {limit width : Nat} {ss : Scopes} {ts : Network} {order : List Nat}
    (route : Schedules width ss order) (shape : erase ts = ss) :
    ∃ b, Order.answer limit width order ts = some b := by
  obtain ⟨out,route,empty⟩ := route
  obtain ⟨done,there,scope⟩ := Walk.replay (limit := limit) route shape
  have terminal : names done = [] := by rw [← Scope.names_erase,scope,empty]
  exact ⟨decide (energy done [] ≤ limit),by simp [Order.answer,there,terminal]⟩

private theorem trace_walk (width rounds : Nat) (ss : Scopes) :
    Walk width ss (Order.trace width rounds ss).2.reverse (Order.trace width rounds ss).1 := by
  induction rounds with
  | zero => exact .nil ss
  | succ n prior =>
    let atN := Order.trace width n ss
    rw [Order.trace,iterate_succ_apply',← Order.trace]
    change Walk width ss (Order.record width atN).2.reverse (Order.record width atN).1
    cases picked : Scope.select width atN.1 with
    | none => simpa [Order.record,picked] using prior
    | some v =>
      have member : v ∈ Scope.names atN.1 := List.mem_of_find?_eq_some picked
      have small : (Scope.boundary atN.1 v).length ≤ width := of_decide_eq_true
        (List.find?_some (p := fun v => decide ((Scope.boundary atN.1 v).length ≤ width)) picked)
      have add : Walk width atN.1 [v] (trim atN.1 v) := .step member small (.nil _)
      simpa only [Order.record,picked,List.reverse_cons,trim,atN] using prior.append add

theorem schedule_valid {width : Nat} {ss : Scopes} {order : List Nat}
    (made : Order.schedule width ss = some order) : Schedules width ss order := by
  let state := Order.trace width (Scope.names ss).length ss
  by_cases closed : (Scope.names state.1).isEmpty = true
  · have same : state.2.reverse = order := by simpa [Order.schedule,state,closed] using made
    exact ⟨state.1,same ▸ trace_walk width (Scope.names ss).length ss,List.isEmpty_iff.mp closed⟩
  · simp [Order.schedule,state,closed] at made

def tryFirst (width : Nat) (ss : Scopes) (v : Nat) : Option (List Nat) :=
  if (Scope.boundary ss v).length ≤ width then (Order.schedule width (trim ss v)).map (v :: ·) else none

def repair (width : Nat) (ss : Scopes) : Option (List Nat) :=
  (Order.schedule width ss).orElse fun _ => (Scope.names ss).findSome? (tryFirst width ss)

theorem repair_valid {width : Nat} {ss : Scopes} {order : List Nat}
    (found : repair width ss = some order) : Schedules width ss order := by
  cases trial : Order.schedule width ss with
  | some old =>
    have eq : old = order := by simpa [repair,trial] using found
    exact schedule_valid (eq ▸ trial)
  | none =>
    have made : (Scope.names ss).findSome? (tryFirst width ss) = some order := by simpa [repair,trial] using found
    obtain ⟨v,hv,somehow⟩ := List.exists_of_findSome?_eq_some made
    unfold tryFirst at somehow
    split at somehow <;> rename_i fits
    · cases completed : Order.schedule width (trim ss v) with
      | none => simp [completed] at somehow
      | some rest =>
        have same : v::rest = order := by simpa [completed] using somehow
        obtain ⟨out,tail,empty⟩ := schedule_valid completed
        exact ⟨out,same ▸ Walk.step hv fits tail,empty⟩
    · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
