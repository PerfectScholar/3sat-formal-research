import ResidualInputResolutionQueries
import ResidualBoundedInputResolutionSplit
import ResidualTrailRestriction

/-! Reverse a propagation conflict by resolving with the original reason for each needed unit. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib Cslib.Logic.PL Finset
open AffineCertificate (assumptions)

private theorem opposite_twice_local (l : Literal Nat) : opposite (opposite l) = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

private theorem opposite_inj_local : Function.Injective opposite := fun l t equal => by
  simpa only [opposite_twice_local] using congrArg opposite equal

private theorem opposite_ne_local (l : Literal Nat) : opposite l ≠ l := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [opposite]

private theorem row_origin {f : CNF Nat} {ps : List (Literal Nat)} {r : Clause Nat}
    (survives : r ∈ f.restrictList ps) :
    ∃ s ∈ f, r ⊆ s ∧ ∀ l ∈ s, l ∉ r → opposite l ∈ ps := by
  induction ps generalizing f r with
  | nil => exact ⟨r,survives,List.Subset.refl _,fun _ hl no => (no hl).elim⟩
  | cons p ps ih =>
    obtain ⟨mid,hmid,small,passed⟩ := ih (by simpa only [CNF.restrictList_cons] using survives)
    obtain ⟨s,hs,_,same⟩ := CNF.mem_restrict.mp hmid
    refine ⟨s,hs,fun _ hl => (List.mem_filter.mp (same ▸ small hl)).1,?_⟩
    intro l hl miss
    by_cases removed : l = opposite p
    · exact List.mem_cons.mpr (.inl (by simp only [removed,opposite_twice_local]))
    · have hmid' : l ∈ mid := same.symm ▸ List.mem_filter.mpr ⟨hl,decide_eq_true removed⟩
      exact List.mem_cons_of_mem _ (passed l hmid' miss)

private theorem raw_origin {f : CNF Nat} {ps : List (Literal Nat)} {r : Clause Nat}
    (survives : r ∈ (normalizeRows f).restrictList ps) :
    ∃ s ∈ f, r ⊆ s ∧ ∀ l ∈ s, l ∉ r → opposite l ∈ ps := by
  obtain ⟨q,hq,sub,gone⟩ := row_origin survives
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  exact ⟨s,hs,fun _ hl => List.mem_dedup.mp (sub hl),fun l hl => gone l (List.mem_dedup.mpr hl)⟩

private theorem reverse_trace {f g : CNF Nat} {d : Nat} (trace : Probe.Trace d g) (zero : d = 0) :
    ∀ ps : List (Literal Nat), g = (normalizeRows f).restrictList ps →
      ∃ k ≤ g.numVars, ∃ r ∈ learn f k, ∀ l ∈ r, opposite l ∈ ps := by
  induction trace with
  | @empty d g hit =>
    intro ps shape
    obtain ⟨r,hr,_,failure⟩ := raw_origin (shape ▸ hit)
    exact ⟨0,Nat.zero_le _,r,hr,fun l hl => failure l hl (List.not_mem_nil)⟩
  | @unit d g p hit next ih =>
    intro ps shape
    have shifted : g.restrict p.1 p.2 = (normalizeRows f).restrictList (ps ++ [p]) := by
      rw [TrailRestriction.list_append,CNF.restrictList_cons,CNF.restrictList_nil,← shape]
    obtain ⟨k,hk,r,hr,dead⟩ := ih zero (ps ++ [p]) shifted
    have active : p.1 ∈ g.vars := CNF.mem_vars.mpr ⟨[p],hit,p.2,by simp⟩
    have less : (g.restrict p.1 p.2).numVars < g.numVars := CNF.numVars_restrict_lt active
    have pull {l : Literal Nat} (hl : l ∈ r) (ne : l ≠ opposite p) : opposite l ∈ ps := by
      rcases List.mem_append.mp (dead l hl) with old | new
      · exact old
      · exact (ne (opposite_inj_local ((List.mem_singleton.mp new).trans (opposite_twice_local p).symm))).elim
    by_cases used : opposite p ∈ r
    · obtain ⟨reason,hReason,sub,prior⟩ := raw_origin (shape ▸ hit)
      have pLive : p ∈ reason := sub List.mem_cons_self
      refine ⟨k+1,by omega,join reason r p,learn_resolve hReason hr pLive used,?_⟩
      intro l hl
      rcases List.mem_append.mp hl with left | right
      · obtain ⟨rd,ne⟩ := List.mem_filter.mp left
        exact prior l rd (fun eq => (bne_iff_ne.mp ne) (List.mem_singleton.mp eq))
      · obtain ⟨rd,ne⟩ := List.mem_filter.mp right
        exact pull rd (bne_iff_ne.mp ne)
    · exact ⟨k,by omega,r,hr,fun l hl => pull hl (fun eq => used (eq ▸ hl))⟩
  | split => omega

theorem learn_from_restricted_units {f : CNF Nat} (ps : List (Literal Nat))
    (conflict : Probe.Trace 0 ((normalizeRows f).restrictList ps)) :
    ∃ k ≤ ((normalizeRows f).restrictList ps).numVars, ∃ r ∈ learn f k, ∀ l ∈ r, opposite l ∈ ps :=
  reverse_trace conflict rfl ps rfl

def Opposed (r : Clause Nat) : Prop := ∃ l ∈ r, opposite l ∈ r

private theorem same_name_cases {p q : Literal Nat} (same : p.1 = q.1) : p = q ∨ p = opposite q := by
  obtain ⟨v,b⟩ := p
  obtain ⟨w,c⟩ := q
  change v = w at same
  subst w
  cases b <;> cases c <;> simp [opposite]

private theorem assumed_names_nodup {r : Clause Nat} (proper : ¬ Opposed r) :
    ((r.dedup.map opposite).map Prod.fst).Nodup := by
  rw [List.map_map]
  refine (List.nodup_dedup _).map_on ?_
  intro p hp q hq same
  rcases same_name_cases (p := p) (q := q) same with eq | flipped
  · exact eq
  · exact (proper ⟨q,List.mem_dedup.mp hq,flipped ▸ List.mem_dedup.mp hp⟩).elim

private theorem assumptions_consumed {r : Clause Nat} (proper : ¬ Opposed r) :
    (assumptions r).restrictList (r.dedup.map opposite) = [] := by
  apply TrailRestriction.satisfied_rows_consumed _ (assumed_names_nodup proper)
  intro q hq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
  exact ⟨opposite l,List.mem_cons_self,List.mem_map_of_mem (List.mem_dedup.mpr hl)⟩

theorem learn_of_check {f : CNF Nat} {target : Clause Nat} (proper : ¬ Opposed target)
    (passed : check f target = true) :
    ∃ k ≤ ((normalizeRows f).restrictList (target.dedup.map opposite)).numVars,
      ∃ r ∈ learn f k, r ⊆ target := by
  let ps := target.dedup.map opposite
  have trace := (Probe.scan_trace 0 (assumptions target ++ normalizeRows f) passed).restrictList ps
  rw [TrailRestriction.list_distribute,assumptions_consumed proper,List.nil_append] at trace
  obtain ⟨k,hk,r,hr,dead⟩ := learn_from_restricted_units ps trace
  refine ⟨k,hk,r,hr,?_⟩
  intro l hl
  obtain ⟨q,hq,same⟩ := List.mem_map.mp (dead l hl)
  exact (opposite_inj_local same) ▸ List.mem_dedup.mp hq

theorem check_of_opposed {f : CNF Nat} {target : Clause Nat} (taut : Opposed target) :
    check f target = true := by
  obtain ⟨p,hp,negative⟩ := taut
  let g := assumptions target ++ normalizeRows f
  have unit : [p] ∈ g := by
    have both : [opposite (opposite p)] ∈ assumptions target := List.mem_map_of_mem negative
    exact List.mem_append_left _ (opposite_twice_local p ▸ both)
  have other : [opposite p] ∈ g := List.mem_append_left _ (List.mem_map_of_mem hp)
  have empty : [] ∈ g.restrict p.1 p.2 := by
    apply CNF.mem_restrict.mpr
    refine ⟨[opposite p],other,?_,?_⟩
    · simpa only [Prod.eta,List.mem_singleton] using fun e => opposite_ne_local p e.symm
    · simp [opposite]
  exact Probe.trace_scan 0 g (.unit p unit (.empty empty))

theorem check_exact {f : CNF Nat} {target : Clause Nat} : check f target = true ↔
    Opposed target ∨ ∃ k ≤ ((normalizeRows f).restrictList (target.dedup.map opposite)).numVars,
      ∃ r ∈ learn f k, r ⊆ target := by
  constructor
  · intro checked
    by_cases taut : Opposed target
    · exact .inl taut
    · exact .inr (learn_of_check taut checked)
  · rintro (taut | ⟨_,_,_,used,sub⟩)
    · exact check_of_opposed taut
    · exact check_of_learned used sub

theorem normalizeRows_numVars (f : CNF Nat) : (normalizeRows f).numVars = f.numVars := by
  apply congrArg Finset.card
  ext v
  simp only [List.mem_toFinset,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,used⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact ⟨s,hs,b,List.mem_dedup.mp used⟩
  · rintro ⟨r,hr,b,used⟩
    exact ⟨r.dedup,List.mem_map_of_mem hr,b,List.mem_dedup.mpr used⟩

theorem check_at_numVars {f : CNF Nat} {target : Clause Nat} : check f target = true ↔
    Opposed target ∨ ∃ r ∈ learn f f.numVars, r ⊆ target := by
  constructor
  · intro passed
    rcases check_exact.mp passed with taut | ⟨k,bounded,s,used,sub⟩
    · exact .inl taut
    · have count : ((normalizeRows f).restrictList (target.dedup.map opposite)).numVars ≤ f.numVars := by
        rw [← normalizeRows_numVars f]
        exact Finset.card_le_card fun _ hr => (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset _ _ hr)).1
      exact .inr ⟨s,learn_le f (bounded.trans count) used,sub⟩
  · rintro (taut | ⟨_,used,sub⟩)
    · exact check_of_opposed taut
    · exact check_of_learned used sub

theorem all_rounds_subsumed {f : CNF Nat} {k : Nat} {r : Clause Nat} (used : r ∈ learn f k) :
    Opposed r ∨ ∃ s ∈ learn f (((normalizeRows f).restrictList (r.dedup.map opposite)).numVars), s ⊆ r := by
  rcases check_exact.mp (check_of_learned used (List.Subset.refl _)) with taut | ⟨_,bound,s,derived,sub⟩
  · exact .inl taut
  · exact .inr ⟨s,learn_le _ bound derived,sub⟩

theorem empty_learn_iff (f : CNF Nat) : (∃ k, [] ∈ learn f k) ↔ Probe.scan 0 (normalizeRows f) = true := by
  constructor
  · rintro ⟨k,used⟩
    exact check_of_learned used (List.Subset.refl _)
  · intro found
    rcases check_exact.mp (show check f [] = true from found) with old | ⟨k,_,r,hr,sub⟩
    · obtain ⟨l,hl,_⟩ := old
      exact (List.not_mem_nil hl).elim
    · have empty : r = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ hr => List.not_mem_nil (sub hr))
      exact ⟨k,empty ▸ hr⟩

end CanonicalResidual.BoundedInputResolution
