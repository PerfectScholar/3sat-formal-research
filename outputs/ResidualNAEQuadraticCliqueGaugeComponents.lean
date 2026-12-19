import ResidualNAEQuadraticCliqueComponentMinimum

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum

open Cslib.Logic.PL
open Iteration (Feasible evalInteger evalInteger_exact live_hit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep rep_eq_of_linked)
open scoped BigOperators

set_option maxHeartbeats 3900000

abbrev Tagged := List (Nat × Coupling)

def representative (es : List Coupling) (v : Nat) : Nat := rep (liveNames es) (es.map Prod.fst) v

def annotate (es : List Coupling) : Tagged := es.map (fun r => (representative es r.1.1,r))

def groups (rs : Tagged) : List Nat := (rs.map Prod.fst).eraseDups

def piece (rs : Tagged) (k : Nat) : List Coupling := (rs.filter (fun r => r.1 == k)).map Prod.snd

theorem same_representative {es : List Coupling} {r : Coupling} (seen : r ∈ es) :
    representative es r.1.1 = representative es r.1.2 :=
  rep_eq_of_linked (live_hit.mpr ⟨r,seen,Or.inl rfl⟩) (.rel _ _ (List.mem_map_of_mem seen))

theorem piece_sublist (es : List Coupling) (k : Nat) : (piece (annotate es) k).Sublist es := by
  have sub := (List.filter_sublist (l := annotate es) (p := fun r => r.1 == k)).map Prod.snd
  simpa [piece,annotate,List.map_map,Function.comp_def] using sub

private theorem piece_endpoints {es : List Coupling} {k : Nat} {r : Coupling} (seen : r ∈ piece (annotate es) k) :
    representative es r.1.1 = k ∧ representative es r.1.2 = k := by
  obtain ⟨tagged,h,rfl⟩ := List.mem_map.mp seen
  obtain ⟨inside,hit⟩ := List.mem_filter.mp h
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp inside
  exact ⟨beq_iff_eq.mp hit,(same_representative used).symm.trans (beq_iff_eq.mp hit)⟩

private theorem canonical_piece {es : List Coupling} (canon : Fixed.Canonical es) (k : Nat) :
    Fixed.Canonical (piece (annotate es) k) := by
  have sub := piece_sublist es k
  exact ⟨canon.1.sublist (sub.map Prod.fst),fun r hr => canon.2 r (sub.subset hr)⟩

private theorem sum_list_finset {α : Type} [AddCommMonoid α] (ks : List Nat) (nd : ks.Nodup) (f : Nat → α) :
    (ks.map f).sum = ∑ k ∈ ks.toFinset,f k := by
  induction ks with
  | nil => simp
  | cons k rest ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using off),ih unique]

theorem partition_sum {α : Type} [AddCommMonoid α] (rs : Tagged) (f : Coupling → α) :
    ((groups rs).map (fun k => ((piece rs k).map f).sum)).sum = (rs.map (fun r => f r.2)).sum := by
  rw [sum_list_finset (groups rs) (List.nodup_eraseDups ..)]
  have split (rows : Tagged) (ks : Finset Nat) (contains : ∀ r ∈ rows,r.1 ∈ ks) :
      (∑ k ∈ ks, ((piece rows k).map f).sum) = (rows.map (fun r => f r.2)).sum := by
    induction rows with
    | nil => simp [piece]
    | cons r rows ih =>
      let charge (k : Nat) := if k = r.1 then f r.2 else 0
      have read (k : Nat) : ((piece (r::rows) k).map f).sum = charge k + ((piece rows k).map f).sum := by
        by_cases h : k = r.1
        · subst k
          simp [piece,charge]
        · simp [piece,charge,h,Ne.symm h]
      have one : (∑ k ∈ ks, charge k) = f r.2 := by
        rw [Finset.sum_eq_single r.1]
        · simp [charge]
        · intro b _ apart
          simp [charge,apart]
        · exact fun missing => (missing (contains r List.mem_cons_self)).elim
      simp only [read,Finset.sum_add_distrib,one,ih (fun r hr => contains r (List.mem_cons_of_mem _ hr)),
        List.map_cons,List.sum_cons]
  exact split rs _ (fun r hr => List.mem_toFinset.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem hr)))

theorem energy_partition (es : List Coupling) (a : Nat → Bool) :
    (((groups (annotate es)).map (fun k => evalInteger (piece (annotate es) k) a)).sum) = evalInteger es a := by
  let cost (r : Coupling) := intSpin (a r.1.1 == a r.1.2) r.2
  change ((groups (annotate es)).map (fun k => ((piece (annotate es) k).map cost).sum)).sum = _
  rw [partition_sum]
  simp only [annotate,List.map_map,Function.comp_def]
  rfl

def sumAnswers (answers : List (Option Int)) : Option Int :=
  if answers.all Option.isSome then some ((answers.map (·.getD 0)).sum) else none

def componentMinimum (clauses : Nat) (es : List Coupling) : Option Int :=
  let rs := annotate es
  sumAnswers ((groups rs).map (fun k => minimize clauses (piece rs k)))

theorem component_minimum_exact {clauses : Nat} {es : List Coupling} {v : Int}
    (canon : Fixed.Canonical es) (reply : componentMinimum clauses es = some v) : IsMinimum es v := by
  classical
  let rs := annotate es
  let ks := groups rs
  let candidate (k : Nat) := minimize clauses (piece rs k)
  let answers := ks.map candidate
  change sumAnswers answers = some v at reply
  have known : answers.all Option.isSome = true := by
    cases h : answers.all Option.isSome
    · simp [sumAnswers,h] at reply
    · rfl
  let localMin := fun k => (candidate k).getD 0
  have total : (ks.map localMin).sum = v := by
    have eq : ((answers.map (·.getD 0)).sum) = v := Option.some.inj (by simpa [sumAnswers,known] using reply)
    simpa only [answers,localMin,List.map_map,Function.comp_def] using eq
  have each (k : Nat) (hk : k ∈ ks) : IsMinimum (piece rs k) (localMin k) := by
    have found := List.all_eq_true.mp known (candidate k) (List.mem_map_of_mem hk)
    cases read : candidate k with
    | none => simp [read] at found
    | some t =>
      have checked := minimize_exact (canonical_piece canon k) read
      simpa only [localMin,read,Option.getD_some] using checked
  let model (k : Nat) := if hk : k ∈ ks then (each k hk).1.choose else fun _ => false
  let a (x : Nat) := model (representative es x) x
  have reconstructed (k : Nat) (hk : k ∈ ks) : evalInteger (piece rs k) a = localMin k := by
    have equal : evalInteger (piece rs k) a = evalInteger (piece rs k) (model k) := by
      unfold evalInteger
      congr 1
      apply List.map_congr_left
      intro r seen
      obtain ⟨u,w⟩ := piece_endpoints seen
      simp only [a,u,w]
    exact equal.trans (by simpa only [model,dite_eq_left hk] using (each k hk).1.choose_spec)
  refine ⟨⟨a,?_⟩,fun b => ?_⟩
  · rw [← energy_partition es a,← total]
    congr 1
    exact List.map_congr_left reconstructed
  · rw [← total,← energy_partition es b]
    exact List.sum_le_sum (fun k hk => (each k hk).2 b)

theorem component_minimum_total {clauses : Nat} {es : List Coupling}
    (available : ∀ k ∈ groups (annotate es),∃ v,minimize clauses (piece (annotate es) k) = some v) :
    ∃ v, componentMinimum clauses es = some v := by
  let answers := (groups (annotate es)).map (fun k => minimize clauses (piece (annotate es) k))
  have all : answers.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    rintro _ used
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,known⟩ := available k hk
    simp [known]
  exact ⟨(answers.map (·.getD 0)).sum,by change sumAnswers answers = _; simp [sumAnswers,all]⟩

def fastCanonical (clauses : Nat) (e : Energy) : Option Bool :=
  (componentMinimum clauses e.2).map (fun minimum => decide (minimum ≤ e.1))

def fast (clauses : Nat) (e : Energy) : Option Bool := fastCanonical clauses (Budget.normalize e)

def solve (f : CNF Nat) : Option Bool :=
  (compile f).bind (fun e => (fast f.length e).orElse (fun _ => Recover.run 1 e))

theorem canonical_total {clauses : Nat} {c : Energy} (canonical : Fixed.Canonical c.2)
    (mass : absoluteMass c.2 ≤ 3*clauses)
    (ready : ∀ k ∈ groups (annotate c.2), Supported (piece (annotate c.2) k)) :
    ∃ ans, fastCanonical clauses c = some ans := by
  have part (k : Nat) : absoluteMass (piece (annotate c.2) k) ≤ absoluteMass c.2 :=
    List.Sublist.sum_le_sum ((piece_sublist c.2 k).map _) (fun _ _ => Nat.zero_le _)
  have each (k : Nat) (hk : k ∈ groups (annotate c.2)) : ∃ v, minimize clauses (piece (annotate c.2) k) = some v :=
    minimize_total (canonical_piece canonical k) ((part k).trans mass) (ready k hk)
  obtain ⟨m,found⟩ := component_minimum_total each
  refine ⟨decide (m ≤ c.1),?_⟩
  change (componentMinimum clauses c.2).map (fun m => decide (m ≤ c.1)) = _
  simp [found]

theorem compiled_total {f : CNF Nat} {e : Energy} (h : compile f = some e)
    (ready : ∀ k ∈ groups (annotate (Budget.normalize e).2), Supported (piece (annotate (Budget.normalize e).2) k)) :
    ∃ ans, fast f.length e = some ans :=
  canonical_total (Fixed.normalize_canonical e) (Scaled.compiled_edge_mass h) ready

theorem fast_canonical_exact {clauses : Nat} {c : Energy} {ans : Bool} (norm : Fixed.Canonical c.2)
    (reply : fastCanonical clauses c = some ans) : ans = true ↔ Feasible c := by
  change (componentMinimum clauses c.2).map (fun m => decide (m ≤ c.1)) = some ans at reply
  cases hit : componentMinimum clauses c.2 with
  | none => simp [hit] at reply
  | some m =>
    have verdict : decide (m ≤ c.1) = ans := Option.some.inj (by simpa [hit] using reply)
    obtain ⟨⟨a,minimum⟩,bound⟩ := component_minimum_exact norm hit
    rw [← verdict,decide_eq_true_eq]
    constructor
    · intro le
      refine ⟨a,?_⟩
      rw [← evalInteger_exact,minimum]
      exact_mod_cast le
    · rintro ⟨b,ok⟩
      change energyCost b c.2 ≤ (c.1 : ℚ) at ok
      rw [← evalInteger_exact] at ok
      exact (bound b).trans (by exact_mod_cast ok)

theorem fast_exact {clauses : Nat} {e : Energy} {ans : Bool} (reply : fast clauses e = some ans) : ans = true ↔ Feasible e :=
  (fast_canonical_exact (Fixed.normalize_canonical e) reply).trans (Budget.normalize_feasible e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (reply : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at reply
  | some e =>
    have chosen : (fast f.length e).orElse (fun _ => Recover.run 1 e) = some ans := by
      simpa [solve,source] using reply
    have verdict : ans = true ↔ Feasible e := by
      cases first : fast f.length e with
      | none => exact Recover.run_exact (by simpa only [first,Option.orElse_none] using chosen)
      | some out =>
        have eq : out = ans := Option.some.inj (by simpa only [first,Option.orElse_some] using chosen)
        exact fast_exact (eq ▸ first)
    exact verdict.trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms energy_partition
#print axioms component_minimum_exact
#print axioms component_minimum_total
#print axioms compiled_total
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum
