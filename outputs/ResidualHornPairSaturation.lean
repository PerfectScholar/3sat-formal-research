import ResidualHornPairQuotient

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL
open ParityReach (Edge)

def clean (f : CNF Nat) : CNF Nat := f.map List.dedup

theorem clean_eval (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro h r hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff _ _).mp (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,List.mem_dedup.mp hl,value⟩
  · intro h r hr
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff _ _).mp (h _ ho)
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,List.mem_dedup.mpr hl,value⟩

theorem clean_names (f : CNF Nat) : (clean f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
  exact CNF.mem_vars.mpr ⟨old,ho,b,List.mem_dedup.mp hl⟩

theorem clean_width (f : CNF Nat) (w : Nat) (h : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ clean f, r.length ≤ w := by
  intro r hr
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
  exact (List.dedup_sublist old).length_le.trans (h _ ho)

private theorem clean_occurrences (f : CNF Nat) : (clean f).vars.length ≤ f.vars.length := by
  induction f with
  | nil => rfl
  | cons r fs ih =>
    simpa [clean,CNF.vars,List.flatMap_cons] using
      Nat.add_le_add (List.dedup_sublist r).length_le ih

structure RoundBound (f g : CNF Nat) : Prop where
  names : g.vars ⊆ f.vars
  occurrences : g.vars.length ≤ f.vars.length
  rows : g.length ≤ f.length

theorem RoundBound.refl (f : CNF Nat) : RoundBound f f :=
  ⟨fun _ h => h,le_rfl,le_rfl⟩

theorem RoundBound.trans {f g h : CNF Nat} (p : RoundBound f g) (q : RoundBound g h) :
    RoundBound f h :=
  ⟨fun _ hx => p.names (q.names hx),q.occurrences.trans p.occurrences,q.rows.trans p.rows⟩

theorem clean_bound (f : CNF Nat) : RoundBound f (clean f) :=
  ⟨clean_names f,clean_occurrences f,by simp [clean]⟩

theorem quotientWith_bound (f : CNF Nat) (es : List Edge) : RoundBound f (quotientWith f es) := by
  let mapped := f.map (fun r => r.map (SignedPropagationSubstitution.rename (assignmentAt f es)))
  have sub : List.Sublist (quotientWith f es) mapped := List.filter_sublist
  have h := (sub.flatMap (fun r => r.map Prod.fst)).length_le
  have len : (List.flatMap (fun r => r.map Prod.fst) mapped).length = f.vars.length := by
    unfold CNF.vars
    simp [mapped,List.length_flatMap,List.map_map,Function.comp_def]
  refine ⟨quotientWith_names f es,?_,sub.length_le.trans_eq (by simp [mapped])⟩
  simpa [CNF.vars,List.length_flatMap,List.length_flatten,Function.comp_def] using h.trans_eq len

theorem quotient_bound (f : CNF Nat) : RoundBound f (quotient f) :=
  quotientWith_bound f _

abbrev EdgeExtractor := CNF Nat → List Edge

def ExtractionLive (extract : EdgeExtractor) : Prop :=
  ∀ f, ∀ e ∈ extract f, e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 < e.2.1

def ExtractionSound (extract : EdgeExtractor) : Prop :=
  ∀ f (a : Nat → Bool), f.eval a = true → ∀ e ∈ extract f, (a e.1 ^^ a e.2.1) = e.2.2

theorem cleanQuotientWith_strict {extract : EdgeExtractor} (live : ExtractionLive extract)
    {f : CNF Nat} (edges : extract f ≠ []) :
    (clean (quotientWith f (extract f))).numVars < f.numVars := by
  have h : (clean (quotientWith f (extract f))).vars.toFinset ⊆
      (quotientWith f (extract f)).vars.toFinset :=
    fun _ hv => List.mem_toFinset.mpr (clean_names _ (List.mem_toFinset.mp hv))
  obtain ⟨⟨u,v,b⟩,he⟩ := List.exists_mem_of_ne_nil _ edges
  obtain ⟨hu,hv,lt⟩ := live f _ he
  exact (Finset.card_le_card h).trans_lt (quotientWith_strict he hu hv (Nat.ne_of_lt lt))

theorem cleanQuotient_strict {f : CNF Nat} (edges : evidence f ≠ []) :
    (clean (quotient f)).numVars < f.numVars :=
  cleanQuotientWith_strict (extract := evidence) (fun _ _ => evidence_live) edges

abbrev SatState := CNF Nat × Bool

def round (p : CNF Nat × List Edge) : SatState :=
  if p.2.isEmpty then (p.1,true)
  else (clean (SignedPropagationSubstitution.rewrite (assignmentAt p.1 p.2) p.1),false)

def nextWith (extract : EdgeExtractor) (s : SatState) : SatState :=
  if s.2 then s else round (s.1,extract s.1)

def next : SatState → SatState := nextWith evidence

theorem nextWith_of_empty {extract : EdgeExtractor} {f : CNF Nat} (h : extract f = []) (done : Bool) :
    nextWith extract (f,done) = (f,true) := by
  cases done <;> simp [nextWith,round,h]

theorem nextWith_of_nonempty {extract : EdgeExtractor} {f : CNF Nat} (h : extract f ≠ []) :
    nextWith extract (f,false) = (clean (quotientWith f (extract f)),false) := by
  simp [nextWith,round,quotientWith,List.isEmpty_iff,h]

theorem next_of_empty {f : CNF Nat} (h : evidence f = []) (done : Bool) :
    next (f,done) = (f,true) := nextWith_of_empty h done

theorem next_of_nonempty {f : CNF Nat} (h : evidence f ≠ []) :
    next (f,false) = (clean (quotient f),false) := nextWith_of_nonempty h

theorem nextWith_bound (extract : EdgeExtractor) (s : SatState) :
    RoundBound s.1 (nextWith extract s).1 := by
  rcases s with ⟨f,done⟩
  cases done
  · by_cases h : extract f = []
    · rw [nextWith_of_empty h]
      exact .refl _
    · rw [nextWith_of_nonempty h]
      exact (quotientWith_bound f _).trans (clean_bound _)
  · exact .refl _

theorem next_bound (s : SatState) : RoundBound s.1 (next s).1 := nextWith_bound _ s

theorem nextWith_sat {extract : EdgeExtractor} (sound : ExtractionSound extract) (s : SatState) :
    (nextWith extract s).1.Satisfiable ↔ s.1.Satisfiable := by
  rcases s with ⟨f,done⟩
  cases done
  · by_cases h : extract f = []
    · rw [nextWith_of_empty h]
    · rw [nextWith_of_nonempty h]
      simpa only [CNF.Satisfiable,clean_eval] using quotientWith_sat (sound f)
  · rfl

theorem next_sat (s : SatState) : (next s).1.Satisfiable ↔ s.1.Satisfiable :=
  nextWith_sat (extract := evidence) (fun _ _ => evidence_models) s

theorem nextWith_width (extract : EdgeExtractor) (s : SatState) (w : Nat)
    (h : ∀ r ∈ s.1, r.length ≤ w) : ∀ r ∈ (nextWith extract s).1, r.length ≤ w := by
  rcases s with ⟨f,done⟩
  cases done
  · by_cases e : extract f = []
    · rwa [nextWith_of_empty e]
    · rw [nextWith_of_nonempty e]
      exact clean_width _ _ (quotientWith_width f _ w h)
  · exact h

theorem next_width (s : SatState) (w : Nat) (h : ∀ r ∈ s.1, r.length ≤ w) :
    ∀ r ∈ (next s).1, r.length ≤ w := nextWith_width _ s w h

def runWith (extract : EdgeExtractor) (f : CNF Nat) : CNF Nat :=
  ((nextWith extract)^[f.numVars] (f,false)).1

def run : CNF Nat → CNF Nat := runWith evidence

theorem iterate_bound (n : Nat) (s : SatState) : RoundBound s.1 (next^[n] s).1 := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (next_bound s).trans (ih (next s))

theorem runWith_sat {extract : EdgeExtractor} (sound : ExtractionSound extract) (f : CNF Nat) :
    (runWith extract f).Satisfiable ↔ f.Satisfiable := by
  have iter (n : Nat) (s : SatState) : ((nextWith extract)^[n] s).1.Satisfiable ↔ s.1.Satisfiable := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (nextWith extract s)).trans (nextWith_sat sound s)
  exact iter _ _

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable :=
  runWith_sat (extract := evidence) (fun _ _ => evidence_models) f

theorem runWith_width (extract : EdgeExtractor) (f : CNF Nat) (w : Nat)
    (h : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ runWith extract f, r.length ≤ w := by
  have iter (n : Nat) (s : SatState) (hw : ∀ r ∈ s.1, r.length ≤ w) :
      ∀ r ∈ ((nextWith extract)^[n] s).1, r.length ≤ w := by
    induction n generalizing s with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (nextWith extract s) (nextWith_width extract s w hw)
  exact iter _ _ h

theorem run_width (f : CNF Nat) (w : Nat) (h : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ run f, r.length ≤ w := runWith_width _ f w h

private theorem iterateWith_exhausted {extract : EdgeExtractor} (n : Nat) (s : SatState)
    (h : extract s.1 = []) : ((nextWith extract)^[n] s).1 = s.1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨f,done⟩ := s
    rw [Function.iterate_succ_apply,nextWith_of_empty h]
    exact ih (f,true) h

theorem exhaustedWith_fuel {extract : EdgeExtractor} (live : ExtractionLive extract)
    (n : Nat) (f : CNF Nat) (fuel : f.numVars ≤ n) :
    extract ((nextWith extract)^[n] (f,false)).1 = [] := by
  induction n generalizing f with
  | zero =>
    change extract f = []
    by_contra h
    have := cleanQuotientWith_strict live h
    omega
  | succ n ih =>
    by_cases h : extract f = []
    · rwa [iterateWith_exhausted _ _ h]
    · rw [Function.iterate_succ_apply,nextWith_of_nonempty h]
      exact ih _ (Nat.lt_succ_iff.mp ((cleanQuotientWith_strict live h).trans_le fuel))

theorem exhausted_with_fuel (n : Nat) (f : CNF Nat) (fuel : f.numVars ≤ n) :
    evidence (next^[n] (f,false)).1 = [] :=
  exhaustedWith_fuel (extract := evidence) (fun _ _ => evidence_live) n f fuel

theorem runWith_exhausted {extract : EdgeExtractor} (live : ExtractionLive extract) (f : CNF Nat) :
    extract (runWith extract f) = [] := exhaustedWith_fuel live _ _ le_rfl

theorem runWith_fixed_of_empty {extract : EdgeExtractor} {f : CNF Nat} (h : extract f = []) :
    runWith extract f = f := iterateWith_exhausted _ _ h

theorem runWith_idempotent {extract : EdgeExtractor} (live : ExtractionLive extract) (f : CNF Nat) :
    runWith extract (runWith extract f) = runWith extract f :=
  iterateWith_exhausted _ _ (runWith_exhausted live f)

theorem run_exhausted (f : CNF Nat) : evidence (run f) = [] :=
  exhausted_with_fuel _ _ le_rfl

theorem run_idempotent (f : CNF Nat) : run (run f) = run f :=
  runWith_idempotent (extract := evidence) (fun _ _ => evidence_live) f

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.run_sat
#print axioms CanonicalResidual.HornPair.run_exhausted
#print axioms CanonicalResidual.HornPair.run_idempotent
