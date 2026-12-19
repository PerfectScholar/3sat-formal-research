import ResidualNAEQuadraticCliqueArticulation
import ResidualNAEQuadraticCliqueBridgeEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation

open Cslib.Logic.PL
open Iteration (Feasible evalInteger evalInteger_exact)
open ComponentMinimum (groups piece IsMinimum Supported minimize minimize_exact minimize_total sumAnswers)

set_option maxHeartbeats 3900000

def seed (es : List Coupling) : Blocks := if es.isEmpty then [] else [es]

def refineAt (es : List Coupling) (bs : Blocks) (p : Nat) : Blocks := bs.flatMap (parts (routing es p))

def splitAll (es : List Coupling) : Blocks := (liveNames es).foldl (refineAt es) (seed es)

theorem sum_flat {α β γ : Type} [AddMonoid γ] (xs : List α) (f : α → List β) (cost : β → γ) :
    ((xs.flatMap f).map cost).sum = (xs.map (fun x => ((f x).map cost).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.map_append,List.sum_append,ih]

def WellFormed (es : List Coupling) (bs : Blocks) : Prop :=
  (∀ xs ∈ bs, xs.Sublist es ∧ xs ≠ []) ∧
    ∀ cost : Coupling → Nat, (bs.map (fun xs => (xs.map cost).sum)).sum = (es.map cost).sum

theorem seed_ok (es : List Coupling) : WellFormed es (seed es) := by
  cases es with
  | nil => simp [WellFormed,seed]
  | cons r rs => simp [WellFormed,seed]

theorem refine_preserves {es : List Coupling} {bs : Blocks} (h : WellFormed es bs) (p : Nat) :
    WellFormed es (refineAt es bs p) := by
  constructor
  · intro xs seen
    obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp seen
    exact ⟨(parts_sublist hit).trans (h.1 s hs).1,parts_nonempty hit⟩
  · intro cost
    rw [refineAt,sum_flat,← h.2 cost]
    congr 1
    apply List.map_congr_left
    intro xs _
    have tally := ComponentMinimum.partition_sum (tag (routing es p) xs) cost
    simpa only [parts,tag,List.map_map,Function.comp_def] using tally

theorem folded_ok {es : List Coupling} {bs : Blocks} (ports : List Nat) (h : WellFormed es bs) :
    WellFormed es (ports.foldl (refineAt es) bs) := by
  induction ports generalizing bs with
  | nil => exact h
  | cons p ps ih => exact ih (refine_preserves h p)

theorem split_all_ok (es : List Coupling) : WellFormed es (splitAll es) := folded_ok _ (seed_ok es)

private theorem fixed_if_homogeneous {es : List Coupling} {bs : Blocks} {p : Nat}
    (nonempty : ∀ xs ∈ bs,xs ≠ []) (uniform : ∀ xs ∈ bs,sameZone (routing es p) xs) : refineAt es bs p = bs := by
  induction bs with
  | nil => rfl
  | cons xs tail ih =>
    simp only [refineAt,List.flatMap_cons]
    rw [homogeneous_parts (nonempty xs List.mem_cons_self) (uniform xs List.mem_cons_self)]
    exact congrArg (xs::·) (ih (fun a ha => nonempty a (List.mem_cons_of_mem _ ha))
      (fun a ha => uniform a (List.mem_cons_of_mem _ ha)))

private theorem persistence {es : List Coupling} {bs : Blocks} {p : Nat} (ports : List Nat)
    (uniform : ∀ xs ∈ bs,sameZone (routing es p) xs) :
    ∀ xs ∈ ports.foldl (refineAt es) bs,sameZone (routing es p) xs := by
  induction ports generalizing bs with
  | nil => exact uniform
  | cons x tail ih =>
    apply ih
    intro ys used
    obtain ⟨zs,hz,sub⟩ := List.mem_flatMap.mp used
    exact fun a ha b hb => uniform zs hz a ((parts_sublist sub).subset ha) b ((parts_sublist sub).subset hb)

theorem tested_port_homogeneous {es : List Coupling} {p : Nat} {bs : Blocks} {ports : List Nat} (seen : p ∈ ports) :
    ∀ xs ∈ ports.foldl (refineAt es) bs,sameZone (routing es p) xs := by
  induction ports generalizing bs with
  | nil => simp at seen
  | cons x tail ih =>
    rcases List.mem_cons.mp seen with rfl | hit
    · apply persistence tail
      intro ys used
      obtain ⟨_,_,sub⟩ := List.mem_flatMap.mp used
      exact parts_zone sub
    · exact ih hit

theorem split_all_stable {es : List Coupling} {p : Nat} (seen : p ∈ liveNames es) :
    refineAt es (splitAll es) p = splitAll es :=
  fixed_if_homogeneous (fun xs hx => ((split_all_ok es).1 xs hx).2) (tested_port_homogeneous seen)

def BlockMinima (bs : Blocks) (v : Int) : Prop :=
  ∃ cost : List Coupling → Int, (∀ xs ∈ bs,IsMinimum xs (cost xs)) ∧ (bs.map cost).sum = v

private theorem block_minima_back {es : List Coupling} {bs : Blocks} {p : Nat} {v : Int}
    (h : WellFormed es bs) (cert : BlockMinima (refineAt es bs p) v) : BlockMinima bs v := by
  obtain ⟨cost,each,total⟩ := cert
  let q := routing es p
  let value := fun xs => ((parts q xs).map cost).sum
  refine ⟨value,?_,?_⟩
  · intro xs used
    have original := (h.1 xs used).1
    simp only [value,parts,List.map_map,Function.comp_def]
    apply split_minima original.subset
    intro k hk
    exact each _ (List.mem_flatMap.mpr ⟨xs,used,List.mem_map_of_mem hk⟩)
  · rw [refineAt,sum_flat] at total
    exact total

theorem fold_minima_back {es : List Coupling} {bs : Blocks} {v : Int} (ports : List Nat)
    (h : WellFormed es bs) (cert : BlockMinima (ports.foldl (refineAt es) bs) v) : BlockMinima bs v := by
  induction ports generalizing bs with
  | nil => exact cert
  | cons p tail ih => exact block_minima_back h (ih (refine_preserves h p) cert)

def minimum (clauses : Nat) (es : List Coupling) : Option Int :=
  sumAnswers ((splitAll es).map (minimize clauses))

theorem minimum_exact {clauses : Nat} {es : List Coupling} {v : Int}
    (canonical : Fixed.Canonical es) (reply : minimum clauses es = some v) : IsMinimum es v := by
  let bs := splitAll es
  let answers := bs.map (minimize clauses)
  change sumAnswers answers = some v at reply
  have known : answers.all Option.isSome = true := by
    cases ok : answers.all Option.isSome
    · simp [sumAnswers,ok] at reply
    · rfl
  let cost (xs : List Coupling) := (minimize clauses xs).getD 0
  have each (xs : List Coupling) (used : xs ∈ bs) : IsMinimum xs (cost xs) := by
    have present := List.all_eq_true.mp known (minimize clauses xs) (List.mem_map_of_mem used)
    have sub := ((split_all_ok es).1 xs used).1
    have localCanonical : Fixed.Canonical xs :=
      ⟨canonical.1.sublist (sub.map _),fun r hr => canonical.2 r (sub.subset hr)⟩
    cases picked : minimize clauses xs with
    | none => simp [picked] at present
    | some t => simpa [cost,picked] using minimize_exact localCanonical picked
  have sum : (bs.map cost).sum = v := by
    have read := Option.some.inj (by simpa [sumAnswers,known] using reply)
    simpa only [answers,cost,List.map_map,Function.comp_def] using read
  obtain ⟨value,attained,exactSum⟩ := fold_minima_back (liveNames es) (seed_ok es) (⟨cost,each,sum⟩ : BlockMinima bs v)
  cases es with
  | nil =>
    have zero : v = 0 := by simpa [seed] using exactSum.symm
    exact ⟨⟨fun _ => false,by simp [evalInteger,zero]⟩,fun _ => by simp [zero,evalInteger]⟩
  | cons r rs =>
    have hit : (r::rs) ∈ seed (r::rs) := by simp [seed]
    have same : value (r::rs) = v := by simpa [seed] using exactSum
    exact same ▸ attained (r::rs) hit

theorem minimum_total {clauses : Nat} {es : List Coupling} (canonical : Fixed.Canonical es)
    (mass : absoluteMass es ≤ 3*clauses) (ready : ∀ xs ∈ splitAll es,Supported xs) :
    ∃ v, minimum clauses es = some v := by
  let answers := (splitAll es).map (minimize clauses)
  have all : answers.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    rintro _ used
    obtain ⟨xs,hit,rfl⟩ := List.mem_map.mp used
    have sub := ((split_all_ok es).1 xs hit).1
    have localCanonical : Fixed.Canonical xs :=
      ⟨canonical.1.sublist (sub.map _),fun r hr => canonical.2 r (sub.subset hr)⟩
    have share : absoluteMass xs ≤ absoluteMass es := List.Sublist.sum_le_sum (sub.map _) (fun _ _ => Nat.zero_le _)
    obtain ⟨value,got⟩ := minimize_total localCanonical (share.trans mass) (ready xs hit)
    simp [got]
  exact ⟨(answers.map (·.getD 0)).sum,by change sumAnswers answers = _; simp [sumAnswers,all]⟩

def reduced (e : Energy) : Energy := Bridge.strip (Budget.normalize e)

def fast (clauses : Nat) (e : Energy) : Option Bool :=
  let c := reduced e
  (minimum clauses c.2).map (fun minimum => decide (minimum ≤ c.1))

def solve (f : CNF Nat) : Option Bool :=
  (compile f).bind (fun e => (fast f.length e).orElse (fun _ => Bridge.run f.length e))

theorem compiled_total {f : CNF Nat} {e : Energy} (source : compile f = some e)
    (ready : ∀ xs ∈ splitAll (reduced e).2,Supported xs) : ∃ b, fast f.length e = some b := by
  let c := reduced e
  have share : absoluteMass c.2 ≤ absoluteMass (Budget.normalize e).2 :=
    List.Sublist.sum_le_sum ((Bridge.remaining_sublist _).map _) (fun _ _ => Nat.zero_le _)
  have norm : Fixed.Canonical c.2 := Bridge.remaining_canonical (Fixed.normalize_canonical e)
  obtain ⟨m,found⟩ := minimum_total norm (share.trans (Scaled.compiled_edge_mass source)) ready
  refine ⟨decide (m ≤ c.1),?_⟩
  change (minimum f.length c.2).map (fun v => decide (v ≤ c.1)) = _
  simp [found]

theorem fast_exact {clauses : Nat} {e : Energy} {ans : Bool} (reply : fast clauses e = some ans) :
    ans = true ↔ Feasible e := by
  let c := reduced e
  change (minimum clauses c.2).map (fun v => decide (v ≤ c.1)) = some ans at reply
  cases hit : minimum clauses c.2 with
  | none => simp [hit] at reply
  | some m =>
    have verdict : decide (m ≤ c.1) = ans := Option.some.inj (by simpa [hit] using reply)
    have norm := Fixed.normalize_canonical e
    have optimal : IsMinimum c.2 m := minimum_exact (Bridge.remaining_canonical norm) hit
    obtain ⟨⟨a,minimum⟩,bound⟩ := optimal
    have reducedExact : Feasible c ↔ Feasible e := (Bridge.strip_exact norm).trans (Budget.normalize_feasible e)
    rw [← verdict,decide_eq_true_eq,← reducedExact]
    constructor
    · intro le
      refine ⟨a,?_⟩
      rw [← evalInteger_exact,minimum]
      exact_mod_cast le
    · rintro ⟨b,ok⟩
      change energyCost b c.2 ≤ (c.1 : ℚ) at ok
      rw [← evalInteger_exact] at ok
      exact (bound b).trans (by exact_mod_cast ok)

theorem solve_exact {f : CNF Nat} {ans : Bool} (reply : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at reply
  | some e =>
    have chosen : (fast f.length e).orElse (fun _ => Bridge.run f.length e) = some ans := by
      simpa [solve,source] using reply
    have verdict : ans = true ↔ Feasible e := by
      cases first : fast f.length e with
      | none => exact Bridge.run_exact (by simpa only [first,Option.orElse_none] using chosen)
      | some out =>
        have eq : out = ans := Option.some.inj (by simpa only [first,Option.orElse_some] using chosen)
        exact fast_exact (eq ▸ first)
    exact verdict.trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms refine_preserves
#print axioms split_all_stable
#print axioms minimum_exact
#print axioms compiled_total
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation
