import ResidualRecursiveSeparatorConvergence

/-! Disjoint guards remain expensive while their surviving names are joined by binary clauses. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator

open Cslib.Logic.PL ProjectionWidth
open Unate (Phases)
open PackedCover (Apart)

structure JoinedBy (p : Phases) (left right : Bool) : Prop where
  nonempty : ∀ r ∈ p.2,r ≠ []
  separate : p.2.Pairwise Apart
  joins : ∀ x ∈ p.2.vars,∀ y ∈ p.2.vars,x ≠ y → [(x,left),(y,right)] ∈ p.1

abbrev JoinedGuards (p : Phases) := JoinedBy p true true

private theorem count_hits (f : CNF Nat) (s : Finset Nat) (apart : f.Pairwise Apart)
    (hit : ∀ r ∈ f,∃ l ∈ r,l.1 ∈ s) : f.length ≤ s.card := by
  induction f generalizing s with
  | nil => simp
  | cons r rest ih =>
    obtain ⟨l,hl,used⟩ := hit r List.mem_cons_self
    obtain ⟨first,remaining⟩ := List.pairwise_cons.mp apart
    have le := ih (s.erase l.1) remaining (by
      intro c hc
      obtain ⟨t,ht,active⟩ := hit c (List.mem_cons_of_mem _ hc)
      exact ⟨t,ht,Finset.mem_erase.mpr ⟨(first c hc l hl t ht).symm,active⟩⟩)
    have card := Finset.card_erase_add_one used
    simp only [List.length_cons]
    omega

theorem cover_count_of_disjoint {f : CNF Nat} (apart : f.Pairwise Apart) (nz : ∀ r ∈ f,r ≠ []) :
    f.length ≤ (PackedCover.transversal f).length := by
  have len := count_hits f (PackedCover.transversal f).toFinset apart (by
    intro r hr
    obtain ⟨l,hl,used⟩ := (PackedCover.hits_iff ..).mp (PackedCover.transversal_hits nz r hr)
    exact ⟨l,hl,List.mem_toFinset.mpr used⟩)
  exact len.trans (List.toFinset_card_le _)

theorem cubic_budget_below_power (n : Nat) (large : 12 ≤ n) : (n+2)^3 < 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases threshold : n = 11
    · subst n
      decide
    · have h : 12 ≤ n := by omega
      have lead := ih h
      have tower : 11 ≤ n^3 := le_trans (by decide) (Nat.pow_le_pow_left (show 3 ≤ n by omega) 3)
      have square : n ≤ n*n := by
        simpa using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      have step : (n+1+2)^3 ≤ 2*(n+2)^3 := by nlinarith
      rw [pow_succ]
      exact step.trans_lt (by omega)

theorem over_budget_of_disjoint {p : Phases} (apart : p.2.Pairwise Apart)
    (nz : ∀ r ∈ p.2,r ≠ []) (large : 12 ≤ p.2.length) :
    PackedCover.room (ComponentFrames.localInput p) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have bound : 2^(PackedCover.transversal p.2).length ≤ (p.2.length+2)^3 := of_decide_eq_true yes
  have atLeast := Nat.pow_le_pow_right (by decide : 0 < 2) (cover_count_of_disjoint apart nz)
  exact (not_le_of_gt (cubic_budget_below_power p.2.length large)) (atLeast.trans bound)

private theorem untouched_restrict {f : CNF Nat} {r : Clause Nat} {v : Nat} (b : Bool) (used : r ∈ f)
    (none : ∀ l ∈ r,l.1 ≠ v) : r ∈ f.restrict v b := by
  apply CNF.mem_restrict.mpr
  refine ⟨r,used,fun h => none (v,b) h rfl,?_⟩
  apply List.filter_eq_self.mpr
  intro l hl
  have ne : l ≠ (v,!b) := fun eq => none l hl (congrArg Prod.fst eq)
  simp [ne]

private theorem restricted_var_origin {f : CNF Nat} {v w : Nat} {b : Bool} (hw : w ∈ (f.restrict v b).vars) :
    w ∈ f.vars ∧ w ≠ v := by
  obtain ⟨r,hr,c,hc⟩ := CNF.mem_vars.mp hw
  obtain ⟨s,hs,sub,_,_⟩ := CNF.exists_clause_subset_of_mem_restrict hr
  exact ⟨CNF.mem_vars.mpr ⟨s,hs,c,sub _ hc⟩,fun eq => CNF.notMem_vars_restrict f v b (eq ▸ hw)⟩

private theorem pieces_preserve_separation {p u : Phases} {v : Nat} {b left right : Bool}
    (h : JoinedBy p left right) (listed : u ∈ (Separator.after p v b).2) :
    JoinedBy u left right := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp listed
  have filtered : ((p.2.restrict v b).filter (TwoTerminal.touches s)).Pairwise Apart := by
    unfold CNF.restrict
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    apply (h.separate.filter _).imp
    intro r t separated l hl m hm
    exact separated l (List.mem_filter.mp hl).1 m (List.mem_filter.mp hm).1
  refine ⟨?_,filtered,?_⟩
  · intro r hr eq
    obtain ⟨_,l,hl,_⟩ := TwoTerminal.mem_local.mp hr
    exact List.not_mem_nil (eq ▸ hl)
  · intro x hx y hy ne
    obtain ⟨r,hr,c,hx'⟩ := CNF.mem_vars.mp hx
    have xOn : x ∈ s := by
      exact Component.slice_names hs (Component.name_side (b := true) hx)
    have xIn := restricted_var_origin (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,c,hx'⟩ :
      x ∈ (p.2.restrict v b).vars)
    obtain ⟨t,ht,d,hy'⟩ := CNF.mem_vars.mp hy
    have yIn := restricted_var_origin (CNF.mem_vars.mpr ⟨t,(TwoTerminal.mem_local.mp ht).1,d,hy'⟩ :
      y ∈ (p.2.restrict v b).vars)
    refine TwoTerminal.mem_local.mpr ⟨untouched_restrict b (h.joins x xIn.1 y yIn.1 ne) ?_,
      (x,left),List.mem_cons_self,xOn⟩
    intro l hl
    simp at hl
    rcases hl with rfl | rfl
    · exact xIn.2
    · exact yIn.2

private def avoids (v : Nat) (r : Clause Nat) : Bool := r.all fun l => l.1 != v

private theorem avoids_iff (v : Nat) (r : Clause Nat) :
    avoids v r = true ↔ ∀ l ∈ r,l.1 ≠ v := by
  simp [avoids,List.all_eq_true]

private theorem kept_length (f : CNF Nat) (apart : f.Pairwise Apart) (v : Nat) :
    f.length ≤ (f.filter (avoids v)).length+1 := by
  induction f with
  | nil => simp
  | cons r rest ih =>
    obtain ⟨disjoint,other⟩ := List.pairwise_cons.mp apart
    cases e : avoids v r
    · have one : ¬ ∀ l ∈ r,l.1 ≠ v := by
        intro all
        have yes := (avoids_iff v r).mpr all
        rw [yes] at e
        contradiction
      push Not at one
      obtain ⟨l,hl,atV⟩ := one
      have retained : rest.filter (avoids v) = rest := by
        apply List.filter_eq_self.mpr
        intro t ht
        exact (avoids_iff v t).mpr fun m hm eq => disjoint t ht l hl m hm (atV.trans eq.symm)
      simp [e,retained]
    · have bound := ih other
      simp [e]
      omega

private theorem separated_nodup {f : CNF Nat} (apart : f.Pairwise Apart) (nz : ∀ r ∈ f,r ≠ []) :
    f.Nodup := by
  induction f with
  | nil => simp
  | cons r rest ih =>
    obtain ⟨away,earlier⟩ := List.pairwise_cons.mp apart
    refine List.nodup_cons.mpr ⟨?_,ih earlier (fun t ht => nz t (List.mem_cons_of_mem _ ht))⟩
    intro twice
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (nz r List.mem_cons_self)
    exact away r twice l hl l hl rfl

theorem large_piece_after_cut_signed {p : Phases} {left right : Bool}
    (separate : JoinedBy p left right) (many : 2 ≤ p.2.length) (v : Nat) (b : Bool) :
    ∃ u ∈ (Separator.after p v b).2,JoinedBy u left right ∧ p.2.length ≤ u.2.length+1 := by
  let retained := p.2.filter (avoids v)
  have size : p.2.length ≤ retained.length+1 := kept_length _ separate.separate v
  have active : retained ≠ [] := by
    intro eq
    rw [eq] at size
    simp at size
    omega
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ active
  have old : r ∈ p.2 := (List.mem_filter.mp hr).1
  have untouched := (avoids_iff v r).mp (List.mem_filter.mp hr).2
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (separate.nonempty r old)
  let q := Separator.restricted p v b
  let f := Component.union (ComponentFrames.frame q)
  have origin : l.1 ∈ p.2.vars := CNF.mem_vars.mpr ⟨r,old,l.2,hl⟩
  have used : r ∈ f := List.mem_append_right _ (untouched_restrict b old untouched)
  have live : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)
  let s := Component.zone f (Component.links f) l.1
  have seed : l.1 ∈ s := Component.zone_seed live
  let u := Component.slice (ComponentFrames.frame q) s
  have listed : u ∈ (Separator.after p v b).2 := List.mem_map_of_mem (Component.zone_in_zones live)
  have covered : retained ⊆ u.2 := by
    intro t ht
    obtain ⟨before,unchanged⟩ := List.mem_filter.mp ht
    have no := (avoids_iff v t).mp unchanged
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ (separate.nonempty t before)
    have atZone : m.1 ∈ s := by
      by_cases same : l.1 = m.1
      · rwa [← same]
      · have also : m.1 ∈ p.2.vars := CNF.mem_vars.mpr ⟨t,before,m.2,hm⟩
        have link : [(l.1,left),(m.1,right)] ∈ f := by
          apply List.mem_append_left
          apply untouched_restrict b (separate.joins l.1 origin m.1 also same)
          intro x hx
          simp at hx
          rcases hx with rfl | rfl
          · exact untouched l hl
          · exact no m hm
        exact Component.zone_holds_row (l := (l.1,left)) (m := (m.1,right)) link List.mem_cons_self (by simp) seed
    exact TwoTerminal.mem_local.mpr ⟨untouched_restrict b before no,m,hm,atZone⟩
  have nodup : retained.Nodup := (separated_nodup separate.separate separate.nonempty).filter _
  have shrink := nodup.length_le_of_subset covered
  exact ⟨u,listed,pieces_preserve_separation separate listed,by omega⟩

theorem large_piece_after_cut {p : Phases} (separate : JoinedGuards p) (many : 2 ≤ p.2.length)
    (v : Nat) (b : Bool) : ∃ u ∈ (Separator.after p v b).2,JoinedGuards u ∧ p.2.length ≤ u.2.length+1 :=
  large_piece_after_cut_signed separate many v b

theorem discover_none_if_depth_below_signed {p : Phases} {left right : Bool}
    (separate : JoinedBy p left right) (k : Nat)
    (many : k+12 ≤ p.2.length) : discover k p = none := by
  induction k generalizing p with
  | zero =>
    have miss := over_budget_of_disjoint separate.separate separate.nonempty (by omega)
    simp [discover,miss]
  | succ k ih =>
    cases found : discover (k+1) p with
    | none => rfl
    | some t =>
      rcases (available_succ k p).mp ⟨t,found⟩ with room | ⟨v,_,lo,_⟩
      · exact (Bool.false_ne_true ((over_budget_of_disjoint separate.separate separate.nonempty (by omega)).symm.trans room)).elim
      · obtain ⟨u,whereAt,valid,count⟩ := large_piece_after_cut_signed separate (by omega) v false
        obtain ⟨s,hs⟩ := complete_iff.mp lo u whereAt
        have none := ih valid (by omega)
        rw [none] at hs
        contradiction

theorem discover_none_if_depth_below {p : Phases} (separate : JoinedGuards p) (k : Nat)
    (many : k+12 ≤ p.2.length) : discover k p = none :=
  discover_none_if_depth_below_signed separate k many

end CanonicalResidual.FourCube.RecursiveSeparator
