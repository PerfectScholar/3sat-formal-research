import ResidualScopeGuardAnchorSelectorNative
import ResidualHornPairNative

/-! A disjoint exclusion pair needs one Boolean choice; every unmatched name can be included. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL
open GuardAnchorChain (Lit)
open GuardAnchorSelector (Pair require)
open SignedPropagationSubstitution (tautology tautology_true)

abbrev Board := List Pair × List (List Nat)
abbrev Aliases := List (Nat × Lit)
abbrev RawRow := List (Option Lit)

def aliases (ps : List Pair) : Aliases := ps.flatMap fun (u,v) => [(u,(v,false)),(v,(v,true))]

def Valid (ps : List Pair) : Prop := ((aliases ps).map Prod.fst).Nodup

def valid (ps : List Pair) : Bool :=
  let ns := (aliases ps).map Prod.fst
  decide (ns.dedup.length = ns.length)

def lookup (rs : Aliases) (v : Nat) : Option Lit := (rs.find? fun r => r.1 == v).map Prod.snd

def expand (rs : Aliases) (a : Nat → Bool) (v : Nat) : Bool := ((lookup rs v).map (fun l => l.eval a)).getD true

def raw (ps : List Pair) (r : List Nat) : RawRow := r.map (lookup (aliases ps))

def unpack (r : RawRow) : Clause Nat := r.map fun l => l.getD (0,false)

def keep (r : RawRow) : Bool := r.all Option.isSome && !tautology (unpack r)

def simplify (rows : List RawRow) : CNF Nat := (rows.filter keep).map (List.dedup ∘ unpack)

def compile (p : Board) : CNF Nat := simplify (p.2.map (raw p.1))

def deny (e : Pair) : Clause Nat := [(e.1,false),(e.2,false)]

def source (p : Board) : CNF Nat := GuardAnchorSelector.query (p.1.map deny) p.2

theorem valid_exact (ps : List Pair) : valid ps = true ↔ Valid ps := by
  unfold valid Valid
  rw [decide_eq_true_eq]
  let ns := (aliases ps).map Prod.fst
  change ns.dedup.length = ns.length ↔ ns.Nodup
  exact ⟨fun h => ((List.dedup_sublist ns).eq_of_length h) ▸ List.nodup_dedup ns,
    fun nd => congrArg List.length (List.dedup_eq_self.mpr nd)⟩

theorem aliases_mem {ps : List Pair} {a : Nat × Lit} : a ∈ aliases ps ↔
    ∃ (u v : Nat), (u,v) ∈ ps ∧ (a = (u,(v,false)) ∨ a = (v,(v,true))) := by
  simp [aliases,List.mem_flatMap,Prod.exists]

theorem lookup_mem {rs : Aliases} {v : Nat} {r : Lit} (nd : (rs.map Prod.fst).Nodup)
    (seen : (v,r) ∈ rs) : lookup rs v = some r := by
  unfold lookup
  cases h : rs.find? (fun e => e.1 == v) with
  | none => exact ((List.find?_eq_none.mp h _ seen) (by simp)).elim
  | some got =>
    have side := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × Lit => e.1 == v) h)
    have same := List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some h) seen side
    simp [same]

theorem lookup_sound {rs : Aliases} {v : Nat} {l : Lit} (found : lookup rs v = some l) : (v,l) ∈ rs := by
  unfold lookup at found
  obtain ⟨e,picked,value⟩ := Option.map_eq_some_iff.mp found
  have key := beq_iff_eq.mp (List.find?_some (p := fun r : Nat × Lit => r.1 == v) picked)
  exact (show e = (v,l) from Prod.ext key value) ▸ List.mem_of_find?_eq_some picked

private theorem require_eval (r : List Nat) (a : Nat → Bool) : (require r).eval a = true ↔ ∃ v ∈ r, a v = true := by
  simp [require,Clause.eval_eq_true_iff]

private theorem glued_row {ps : List Pair} {r : List Nat} (a : Nat → Bool)
    (present : (raw ps r).all Option.isSome = true) :
    Clause.eval a ((unpack (raw ps r)).dedup) = true ↔ (require r).eval (expand (aliases ps) a) = true := by
  have known (v : Nat) (hv : v ∈ r) : ∃ l, lookup (aliases ps) v = some l := by
    have check := List.all_eq_true.mp present _ (List.mem_map_of_mem hv)
    exact Option.isSome_iff_exists.mp check
  rw [require_eval,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,yes⟩
    obtain ⟨h,hh,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
    obtain ⟨m,good⟩ := known v hv
    rw [good,Option.getD_some] at eq
    exact ⟨v,hv,by simpa [expand,good,eq,Literal.eval] using yes⟩
  · rintro ⟨v,hv,yes⟩
    obtain ⟨l,good⟩ := known v hv
    refine ⟨l,List.mem_dedup.mpr (List.mem_map.mpr ⟨lookup (aliases ps) v,List.mem_map_of_mem hv,by simp [good]⟩),?_⟩
    exact beq_iff_eq.mp (by simpa [expand,good] using yes)

private theorem missing_satisfies {ps : List Pair} {r : List Nat} (a : Nat → Bool)
    (missing : (raw ps r).all Option.isSome = false) : (require r).eval (expand (aliases ps) a) = true := by
  have conflict : ¬ ∀ o ∈ raw ps r, o.isSome = true := by
    intro h
    have yes := List.all_eq_true.mpr h
    simp [missing] at yes
  push Not at conflict
  obtain ⟨o,listed,no⟩ := conflict
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp listed
  have absent : lookup (aliases ps) v = none := by
    cases h : lookup (aliases ps) v <;> simp_all
  exact (require_eval ..).mpr ⟨v,hv,by simp [expand,absent]⟩

theorem compile_eval (p : Board) (a : Nat → Bool) : (compile p).eval a = true ↔
    ∀ r ∈ p.2, (require r).eval (expand (aliases p.1) a) = true := by
  constructor
  · intro yes r hr
    let row := raw p.1 r
    cases h : row.all Option.isSome with
    | false => exact missing_satisfies a h
    | true =>
      by_cases t : tautology (unpack row) = true
      · apply (glued_row a h).mp
        have hit := (Clause.eval_eq_true_iff ..).mp (tautology_true _ a t)
        exact (Clause.eval_eq_true_iff ..).mpr (by simpa only [List.mem_dedup] using hit)
      · have seen : row ∈ (p.2.map (raw p.1)).filter keep := List.mem_filter.mpr ⟨List.mem_map_of_mem hr,by simp [keep,h,t]⟩
        have taken : (unpack row).dedup ∈ compile p := List.mem_map_of_mem seen
        exact (glued_row a h).mp ((CNF.eval_eq_true_iff ..).mp yes _ taken)
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c listed
    have actual : c ∈ ((p.2.map (raw p.1)).filter keep).map (List.dedup ∘ unpack) := listed
    obtain ⟨r,where_,rfl⟩ := List.mem_map.mp actual
    obtain ⟨rIn,ready⟩ := List.mem_filter.mp where_
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp rIn
    exact (glued_row a (Bool.and_eq_true_iff.mp ready).1).mpr (model s hs)

theorem expand_excludes {ps : List Pair} (h : Valid ps) (a : Nat → Bool) :
    CNF.eval (expand (aliases ps) a) (ps.map deny) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨u,v⟩,seen,rfl⟩ := List.mem_map.mp hr
  have left := lookup_mem h (aliases_mem.mpr ⟨u,v,seen,Or.inl rfl⟩)
  have right := lookup_mem h (aliases_mem.mpr ⟨u,v,seen,Or.inr rfl⟩)
  cases bit : a v <;> simp [deny,Clause.eval_cons,Clause.eval_nil,Literal.eval,expand,left,right,bit]

private theorem extend_positive {ps : List Pair} {x : Nat → Bool} (safe : CNF.eval x (ps.map deny) = true) :
    ∀ v, x v = true → expand (aliases ps) x v = true := by
  intro v yes
  cases h : lookup (aliases ps) v with
  | none => simp [expand,h]
  | some l =>
    obtain ⟨u,w,seen,either⟩ := aliases_mem.mp (lookup_sound h)
    rcases either with left | right
    · have atV : v = u := congrArg Prod.fst left
      have atL : l = (w,false) := congrArg Prod.snd left
      have row : deny (u,w) ∈ ps.map deny := List.mem_map_of_mem seen
      have guarded := (CNF.eval_eq_true_iff ..).mp safe _ row
      simp [deny,Clause.eval_cons,Clause.eval_nil,Literal.eval,← atV,yes] at guarded
      simp [expand,h,atL,Literal.eval,guarded]
    · have atV : v = w := congrArg Prod.fst right
      have atL : l = (w,true) := congrArg Prod.snd right
      simp [expand,h,atL,Literal.eval,← atV,yes]

theorem compile_sat {p : Board} (h : Valid p.1) : (compile p).Satisfiable ↔ (source p).Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    refine ⟨expand (aliases p.1) a,?_⟩
    rw [source,GuardAnchorSelector.query,CNF.eval_append,Bool.and_eq_true]
    exact ⟨expand_excludes h a,(CNF.eval_map_eq_true_iff _ _ _).mpr ((compile_eval p a).mp yes)⟩
  · rintro ⟨a,yes⟩
    rw [source,GuardAnchorSelector.query,CNF.eval_append,Bool.and_eq_true] at yes
    refine ⟨a,(compile_eval p a).mpr fun r hr => ?_⟩
    obtain ⟨v,picked,positive⟩ := (require_eval ..).mp ((CNF.eval_map_eq_true_iff _ _ _).mp yes.2 r hr)
    exact (require_eval ..).mpr ⟨v,picked,extend_positive yes.1 v positive⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
