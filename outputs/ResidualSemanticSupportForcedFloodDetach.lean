import ResidualSemanticSupportForcedFloodComplete
import ResidualHornPairLinearBarrier

/-! Learn forced ports before protecting anything, then detach bounded independent pieces. -/
namespace CanonicalResidual.SemanticSupport.ForcedFlood.Detach

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside flood)
open NeutralFlood (Fits pinned)

def learned (k : Nat) (f : CNF Nat) : CNF Nat := guards (plans k f)

def squeeze (k : Nat) (f : CNF Nat) : CNF Nat := (f ++ learned k f).unitPropagate

def atPort (k : Nat) (f : CNF Nat) (port : Nat) : List Plan :=
  f.distinctVars.map (fun seed => offer k f (port,seed))

def peel (k : Nat) (f : CNF Nat) (port : Nat) : CNF Nat := finish f (atPort k f port)

def finishSqueeze (k : Nat) (g c : CNF Nat) : CNF Nat :=
  (g.distinctVars.find? (fun _ => true)).elim c (peel k c)

def normalize (k : Nat) (f : CNF Nat) : CNF Nat :=
  finishSqueeze k (learned k f) (squeeze k f)

theorem learned_sound {k : Nat} {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (learned k f).eval a = true := guards_consequence (fun _ h => plans_exact k f h) model

theorem squeeze_sat (k : Nat) (f : CNF Nat) : (squeeze k f).Satisfiable ↔ f.Satisfiable := by
  rw [squeeze,CNF.satisfiable_unitPropagate_iff]
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a,(Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using model)).1⟩
  · rintro ⟨a,model⟩
    exact ⟨a,by simp [CNF.eval_append,model,learned_sound (k := k) model]⟩

private theorem unit_restrict_survives {f : CNF Nat} {l : Literal Nat} (unit : [l] ∈ f)
    {trail : List (Literal Nat)} (off : l.1 ∉ trail.map Prod.fst) :
    [l] ∈ f.restrictList trail := by
  induction trail generalizing f with
  | nil => simpa using unit
  | cons u tail ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [CNF.restrictList_cons]
    refine ih (CNF.mem_restrict.mpr ⟨[l],unit,?_,?_⟩) off.2
    · intro h
      have eq : (u.1,u.2) = l := List.mem_singleton.mp h
      exact off.1 (congrArg (fun l : Literal Nat => l.1) eq).symm
    · have ne : l ≠ (u.1,!u.2) := by
        intro eq
        have names := congrArg (fun l : Literal Nat => l.1) eq
        exact off.1 names
      simp [ne]

theorem initial_unit_absent {f : CNF Nat} {l : Literal Nat} (unit : [l] ∈ f) :
    l.1 ∉ f.unitPropagate.vars := by
  intro live
  have away := (Finset.mem_sdiff.mp
    (f.vars_unitPropagate_subset (List.mem_toFinset.mpr live))).2
  have kept := unit_restrict_survives unit (fun h => away (List.mem_toFinset.mpr h))
  rw [← CNF.unitPropagate_eq_restrictList] at kept
  exact CNF.length_ne_one_of_mem_unitPropagate kept rfl

theorem learned_name_absent {k : Nat} {f : CNF Nat} {v : Nat}
    (hit : v ∈ (learned k f).vars) : v ∉ (squeeze k f).vars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hit
  rcases guard_row_kind hr with rfl | ⟨l,_,eq⟩
  · contradiction
  · subst r
    obtain rfl := List.mem_singleton.mp hl
    exact initial_unit_absent (List.mem_append_right _ hr)

theorem squeeze_origin {k : Nat} {f : CNF Nat} {q : Clause Nat}
    (hq : q ∈ squeeze k f) (nonempty : q ≠ []) : ∃ r ∈ f, q.Sublist r := by
  rw [squeeze,CNF.unitPropagate_eq_restrictList] at hq
  obtain ⟨r,hr,eq⟩ := HornPair.restrictList_view hq
  have sub : q.Sublist r := by rw [eq]; exact List.filter_sublist
  rcases List.mem_append.mp hr with used | added
  · exact ⟨r,used,sub⟩
  · have len := sub.length_le
    have notOne := CNF.length_ne_one_of_mem_unitPropagate (show q ∈ (f ++ learned k f).unitPropagate from by
      rwa [CNF.unitPropagate_eq_restrictList])
    rcases guard_row_kind added with rfl | ⟨l,_,rfl⟩ <;> simp at len
    · exact (nonempty len).elim
    · exact (nonempty (List.length_eq_zero_iff.mp (by omega))).elim

theorem peel_exact (k : Nat) (f : CNF Nat) (port : Nat) (a : Nat → Bool) :
    (peel k f port).eval a = true ↔
      Extends f (regions (guards (atPort k f port)).distinctVars (atPort k f port)).flatten a := by
  apply finish_exact
  intro q h w
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp h
  exact profile_exact k f port _ w

theorem peel_sat (k : Nat) (f : CNF Nat) (port : Nat) :
    (peel k f port).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,good⟩ := (peel_exact k f port a).mp model
    exact ⟨w,good⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(peel_exact k f port a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private theorem no_guards_names {k : Nat} {f : CNF Nat} {port : Nat} (off : port ∉ f.vars) :
    (guards (atPort k f port)).vars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨q,hq,has⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp hq
  let ns := flood k f (port,port) seed
  have free : port ∉ (localRows f ns).vars := by
    intro wish
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp wish
    exact off (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,b,hb⟩)
  have both (b : Bool) : pinned f port ns b = localRows f ns := CNF.restrict_eq_self_of_notMem_vars free
  change r ∈ (profile k f port ns).2 at has
  unfold profile at has
  split at has
  · simp only [both] at has
    cases run : Probe.scan k (localRows f ns) <;> simp [summarize,run] at has
    exact List.not_mem_nil (has ▸ hl)
  · contradiction

theorem peel_vars_of_absent {k : Nat} {f : CNF Nat} {port : Nat} (off : port ∉ f.vars) :
    (peel k f port).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with allowed | guardRow
  · exact CNF.mem_vars.mpr ⟨r,(mem_outside.mp allowed).1,b,hb⟩
  · have impossible := CNF.mem_vars.mpr ⟨r,guardRow,b,hb⟩
    rw [no_guards_names off] at impossible
    contradiction

theorem peel_removes_closed {k : Nat} {f : CNF Nat} {port : Nat} {inside : Names}
    (off : port ∉ f.vars) (fit : Fits k f port inside) (active : inside ⊆ f.distinctVars) :
    ∀ v ∈ inside, v ∉ (peel k f port).vars := by
  intro v hv alive
  let q := offer k f (port,v)
  have fH := flood_fits fit active hv
  have qMem : q ∈ atPort k f port := List.mem_map_of_mem (active hv)
  have vIn : v ∈ q.1 := by
    have layout := (NeutralFlood.layout_iff ..).mpr fH.2.2
    simpa [q,offer,profile,layout] using fH.1
  have ok : compatible (guards (atPort k f port)).distinctVars q = true := by
    have empty : (guards (atPort k f port)).distinctVars = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w hw
      have hit := CNF.mem_distinctVars.mp hw
      rw [no_guards_names off] at hit
      contradiction
    simp [empty,compatible]
  have removed : v ∈ (regions (guards (atPort k f port)).distinctVars (atPort k f port)).flatten :=
    List.mem_flatten.mpr ⟨q.1,List.mem_map_of_mem (List.mem_filter.mpr ⟨qMem,ok⟩),vIn⟩
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp alive
  rcases List.mem_append.mp hr with kept | fresh
  · exact (mem_outside.mp kept).2 (v,b) hb removed
  · have bad := CNF.mem_vars.mpr ⟨r,fresh,b,hb⟩
    rw [no_guards_names off] at bad
    contradiction

theorem normalize_sat (k : Nat) (f : CNF Nat) : (normalize k f).Satisfiable ↔ f.Satisfiable := by
  unfold normalize finishSqueeze
  cases hit : (learned k f).distinctVars.find? (fun _ => true) with
  | none => exact squeeze_sat k f
  | some port => exact (peel_sat k (squeeze k f) port).trans (squeeze_sat k f)

theorem normalize_vars {k : Nat} {f : CNF Nat} : (normalize k f).vars ⊆ (squeeze k f).vars := by
  unfold normalize finishSqueeze
  cases h : (learned k f).distinctVars.find? (fun _ => true) with
  | none => exact fun _ hx => hx
  | some port => exact peel_vars_of_absent (learned_name_absent (CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some h)))

set_option maxHeartbeats 1200000 in
theorem normalize_nonempty_squeeze {k : Nat} {f : CNF Nat} {q : Clause Nat}
    (hq : q ∈ normalize k f) (nonempty : q ≠ []) : q ∈ squeeze k f := by
    cases h : (learned k f).distinctVars.find? (fun _ => true) with
    | none => simpa [normalize,finishSqueeze,h] using hq
    | some port =>
      have off : port ∉ (squeeze k f).vars :=
        learned_name_absent (CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some h))
      have peeled : q ∈ peel k (squeeze k f) port := by simpa [normalize,finishSqueeze,h] using hq
      rcases List.mem_append.mp peeled with retained | summary
      · exact (mem_outside.mp retained).1
      · obtain ⟨⟨v,b⟩,ls,eq⟩ := List.exists_cons_of_ne_nil nonempty
        have first : (v,b) ∈ q := eq ▸ List.mem_cons_self
        have impossible : v ∈ (guards (atPort k (squeeze k f) port)).vars :=
          CNF.mem_vars.mpr ⟨q,summary,b,first⟩
        exact (List.not_mem_nil ((no_guards_names (k := k) off) ▸ impossible)).elim

theorem normalize_origin {k : Nat} {f : CNF Nat} {q : Clause Nat}
    (hq : q ∈ normalize k f) (nonempty : q ≠ []) : ∃ r ∈ f, q.Sublist r :=
  squeeze_origin (normalize_nonempty_squeeze hq nonempty) nonempty

theorem normalize_no_unit {k : Nat} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ normalize k f) :
    r.length ≠ 1 := by
  intro one
  have nonempty : r ≠ [] := by intro e; simp [e] at one
  exact CNF.length_ne_one_of_mem_unitPropagate (normalize_nonempty_squeeze hr nonempty) one

theorem normalize_removes_closed {k : Nat} {f : CNF Nat} {inside : Names}
    (someGuard : (learned k f).vars ≠ []) (nonempty : inside ≠ [])
    (active : inside ⊆ (squeeze k f).distinctVars) (count : inside.length ≤ k)
    (closed : ∀ r ∈ localRows (squeeze k f) inside, ∀ l ∈ r, l.1 ∈ inside) :
    ∀ v ∈ inside, v ∉ (normalize k f).vars := by
  cases h : (learned k f).distinctVars.find? (fun _ => true) with
  | none =>
    exfalso
    obtain ⟨p,_,eq⟩ := List.exists_cons_of_ne_nil someGuard
    have mem : p ∈ (learned k f).vars := eq ▸ List.mem_cons_self
    have dead := List.find?_eq_none.mp h p (CNF.mem_distinctVars.mpr mem)
    contradiction
  | some port =>
    have member := List.mem_of_find?_eq_some h
    have off := learned_name_absent (CNF.mem_distinctVars.mp member)
    have avoids : port ∉ inside := fun used => off (CNF.mem_distinctVars.mp (active used))
    have fit : Fits k (squeeze k f) port inside :=
      ⟨nonempty,avoids,count,fun r hr l hl => .inl (closed r hr l hl)⟩
    simpa [normalize,finishSqueeze,h] using peel_removes_closed off fit active

end CanonicalResidual.SemanticSupport.ForcedFlood.Detach
