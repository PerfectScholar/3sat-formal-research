import ResidualPhaseChoicePairExact

namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL
open BinaryAffine (Lit blocked summary boundary binaryCore)
open ChoiceLeaf (Models feasible)
open BoundaryStates (Fits)

theorem offer_mem {ds : List Domain} {r : Domain} (used : r ∈ ds) {a : Lit} (ha : a ∈ r.1) :
    offer r a ∈ options ds :=
  List.mem_flatMap.mpr ⟨r,used,List.mem_map_of_mem ha⟩

private theorem mem_initialized {table : CNF Nat} {pool : List Choice} {a b : Choice} :
    (a,b) ∈ initialRelation table pool ↔
      a ∈ pool ∧ b ∈ pool ∧ ChoicePath.compatible table a.2 b.2 = true := by
  constructor
  · intro used
    obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,equal⟩ := List.mem_map.mp ys
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    exact ⟨hx,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩
  · rintro ⟨ha,hb,yes⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,yes⟩)⟩

theorem allowed_initialized (table : CNF Nat) (pool : List Choice) (a b : Choice) :
    allowed (initialRelation table pool) a b = true ↔
      a ∈ pool ∧ b ∈ pool ∧ ChoicePath.compatible table a.2 b.2 = true := by
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,mem_initialized]
  constructor
  · exact And.left
  · intro yes
    exact ⟨yes,yes.2.1,yes.1,(ChoiceLeaf.compatible_symm table b.2 a.2) ▸ yes.2.2⟩

private theorem fits_all {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    (satisfiable : base.Satisfiable) {names : List Lit} (pins : List Lit)
    (visible : ∀ l ∈ pins, Unate.flip l ∈ names)
    (one : ∀ l ∈ pins, feasible (summary base names) l = true)
    (every : pins.Pairwise (fun l k => ChoicePath.compatible (summary base names) l k = true)) :
    ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins := by
  induction pins with
  | nil =>
    obtain ⟨a,ha⟩ := satisfiable
    exact ⟨a,ha,by simp [Fits]⟩
  | cons l tail ih =>
    have parts := List.pairwise_cons.mp every
    have seen (k : Lit) (hk : k ∈ tail) := visible k (List.mem_cons_of_mem _ hk)
    have tailModel := ih seen (fun k hk => one k (List.mem_cons_of_mem _ hk)) parts.2
    have lScope := visible l List.mem_cons_self
    exact ChoiceLeaf.extend_one wide tailModel ((ChoiceLeaf.feasible_iff wide lScope).mp (one l List.mem_cons_self))
      (fun k hk => (ChoiceLeaf.compatible_iff wide lScope (seen k hk)).mp (parts.1 k hk))

theorem initialized_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    (sat : base.Satisfiable) {names : List Lit} {ds : List Domain} (unique : (ds.map Prod.snd).Nodup)
    (live : ChoiceLeaf.Good (summary base names) names (ds.map Prod.fst)) :
    Model (ds,initialRelation (summary base names) (options ds)) ↔ Models base (ds.map Prod.fst) := by
  let table := summary base names
  constructor
  · rintro ⟨w,choices,linked⟩
    let pins := ds.map (fun d => w d.2)
    have livePins (l : Lit) (hl : l ∈ pins) : Unate.flip l ∈ names ∧ feasible table l = true := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hl
      exact live d.1 (List.mem_map_of_mem hd) (w d.2) (choices d hd)
    have apart : ds.Pairwise (fun p q => p.2 ≠ q.2) := List.pairwise_map.mp unique
    have compatible : pins.Pairwise (fun l k => ChoicePath.compatible table l k = true) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem (fun {p q} hp hq diff => ?_) apart
      have out := linked p hp q hq diff
      exact ((allowed_initialized table (options ds) (offer p (w p.2)) (offer q (w q.2))).mp out).2.2
    obtain ⟨a,yes,fit⟩ := fits_all wide sat pins (fun l hl => (livePins l hl).1)
      (fun l hl => (livePins l hl).2) compatible
    refine ⟨a,yes,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨w d.2,choices d hd,fit _ (List.mem_map_of_mem hd)⟩
  · rintro ⟨a,core,rows⟩
    classical
    have choose (i : Nat) : ∃ l : Lit, ∀ d ∈ ds, d.2 = i → l ∈ d.1 ∧ a l.1 = l.2 := by
      by_cases seen : ∃ d ∈ ds, d.2 = i
      · obtain ⟨d,hd,eq⟩ := seen
        have row := (CNF.eval_eq_true_iff ..).mp rows d.1 (List.mem_map_of_mem hd)
        obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp row
        refine ⟨l,fun p hp pi => ?_⟩
        have same : p = d := eq_of_id unique hp hd (pi.trans eq.symm)
        exact ⟨same.symm ▸ hl,yes⟩
      · exact ⟨(0,false),fun d hd eq => (seen ⟨d,hd,eq⟩).elim⟩
    let w (i : Nat) := Classical.choose (choose i)
    have use (d : Domain) (hd : d ∈ ds) := Classical.choose_spec (choose d.2) d hd rfl
    refine ⟨w,fun d hd => (use d hd).1,fun p hp q hq _ => ?_⟩
    have atP := use p hp
    have atQ := use q hq
    have pScope := (live p.1 (List.mem_map_of_mem hp) _ atP.1).1
    have qScope := (live q.1 (List.mem_map_of_mem hq) _ atQ.1).1
    have witnesses : Fits a [w p.2,w q.2] := by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with same | same
      · rw [same]
        exact atP.2
      · rw [same]
        exact atQ.2
    have pair := (ChoiceLeaf.compatible_iff wide pScope qScope).mpr
      ⟨a,core,witnesses⟩
    exact (allowed_initialized table (options ds) (offer p (w p.2)) (offer q (w q.2))).mpr
      ⟨offer_mem hp atP.1,offer_mem hq atQ.1,pair⟩

theorem start_unique (table : CNF Nat) (rows : CNF Nat) : Unique (start table rows) := by
  change (((ChoiceLeaf.trim table rows).zipIdx).map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

theorem start_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    (sat : base.Satisfiable) {names : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows) :
    Model (start (summary base names) rows) ↔ Models base rows := by
  let table := summary base names
  let ds := (ChoiceLeaf.trim table rows).zipIdx
  have projected : ds.map Prod.fst = ChoiceLeaf.trim table rows := List.zipIdx_map_fst ..
  have good : ChoiceLeaf.Good table names (ds.map Prod.fst) := projected.symm ▸ ChoiceLeaf.trim_good scope
  have equiv := initialized_exact wide sat (start_unique table rows) good
  change Model (ds,initialRelation table (options ds)) ↔ Models base (ds.map Prod.fst) at equiv
  change Model (ds,initialRelation table (options ds)) ↔ _
  rw [equiv,projected]
  exact ChoiceLeaf.trim_exact wide scope

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows) {b : Bool}
    (done : run (summary base names) rows = some b) : b = true ↔ ¬ Models base rows := by
  let table := summary base names
  have no := BinaryAffine.summary_blocks_iff wide (names := names) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff wide (names := names) (pins := []) (by simp)
  by_cases blockedAll : blocked table [] = true
  · have eq : b = true := by simpa [run,table,blockedAll] using done.symm
    have unsat : ¬ Models base rows := fun ⟨a,ha,_⟩ => no.mp blockedAll ⟨a,ha,by simp [Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blockedAll)
    have output : decideResidual (sweep (start table rows)) = some b := by
      change (if blocked table [] then some true else decideResidual (sweep (start table rows))) = some b at done
      rwa [ite_eq_right blockedAll] at done
    exact (residual_exact output).trans
      (not_congr ((sweep_exact (start_unique table rows)).trans (start_exact wide ⟨a,core⟩ scope)))

theorem attempt_exact {f : CNF Nat} {b : Bool} (done : attempt f = some b) : b = true ↔ ¬ f.Satisfiable := by
  have scope : ChoiceLeaf.Scoped (boundary f) (ChoicePath.remaining f) := fun r hr l hl =>
    ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))
  have pair : Models (binaryCore f) (ChoicePath.remaining f) ↔ f.Satisfiable := by
    constructor
    · rintro ⟨a,base,later⟩
      refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
      by_cases bin : r.length ≤ 2
      · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,by simp [bin]⟩)
      · exact (CNF.eval_eq_true_iff ..).mp later r (List.mem_filter.mpr ⟨hr,by simp [Nat.lt_of_not_ge bin]⟩)
    · rintro ⟨a,yes⟩
      have part := (CNF.eval_eq_true_iff ..).mp yes
      exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1),
        (CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1)⟩
  exact (run_exact (BinaryAffine.binaryCore_width f) scope done).trans (not_congr pair)

theorem refute_exact {f : CNF Nat} {b : Bool} (done : refute f = some b) : b = true ↔ ¬ f.Satisfiable := by
  cases prior : attempt f with
  | none => exact ChoiceLeaf.refute_exact (by simpa [refute,prior] using done)
  | some bit =>
    have eq : bit = b := by simpa [refute,prior] using done
    subst b
    exact attempt_exact prior

end CanonicalResidual.ProjectionWidth.ChoicePair

#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.initialized_exact
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.refute_exact
