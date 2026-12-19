import ResidualWidePairCachedDenials

/-! Use the checked path-capacity attempt to answer each consistent short
denial. Share its reply for identical prepared formulas before matching. -/
namespace CanonicalResidual.WidePairSupport.ConditionalCapacity

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (candidates candidates_exact denial denial_exact)
open TwoWideBinaryClosure.Cached (Lit)
open CachedDenials (key keys viable)

set_option maxHeartbeats 1700000
set_option maxRecDepth 17500

abbrev Job := Clause Nat × Option (CNF Nat)
abbrev Jobs := List Job

def residual (f : CNF Nat) (p : Clause Nat) : CNF Nat :=
  unitPrep (f.restrictList (denial p))

def stage (f : CNF Nat) (o : GuardImplicationTable.Oracle) (p : Clause Nat) : Job :=
  (p,if viable o p then some (residual f p) else none)

def jobs (f : CNF Nat) : Jobs :=
  let o := GuardImplicationTable.build (base f)
  (keys f).map (stage f o)

def refutes (f : CNF Nat) : Bool := Capacity.inspect f == some false

def worlds (xs : Jobs) : List (CNF Nat) := (xs.filterMap Prod.snd).dedup

def negative (xs : Jobs) : List (CNF Nat) := (worlds xs).filter refutes

def responds (no : List (CNF Nat)) (j : Job) : Bool :=
  match j.2 with
  | none => true
  | some f => no.contains f

def hits (f : CNF Nat) : CNF Nat :=
  let xs := jobs f
  let no := negative xs
  (xs.filter (responds no)).map Prod.fst

def learned (f : CNF Nat) : CNF Nat :=
  let table := hits f
  (candidates f).filter fun q => table.contains (key q)

theorem refutes_sound {f : CNF Nat} (hit : refutes f = true) : ¬ f.Satisfiable :=
  fun sat => Bool.false_ne_true ((Capacity.inspect_exact (beq_iff_eq.mp hit)).mpr sat)

theorem refutes_retains {f : CNF Nat} (hit : rejects f = true) : refutes f = true := by
  simp [refutes,Capacity.inspect_rejects hit]

theorem negative_exact {xs : Jobs} {f : CNF Nat} :
    f ∈ negative xs ↔ (∃ j ∈ xs,j.2 = some f) ∧ refutes f = true := by
  simp [negative,worlds,List.mem_filter,List.mem_filterMap]

theorem hits_exact {f : CNF Nat} {p : Clause Nat} (work : p ∈ keys f) :
    p ∈ hits f ↔
      (viable (GuardImplicationTable.build (base f)) p = false ∨ refutes (residual f p) = true) := by
  let o := GuardImplicationTable.build (base f)
  have recorded : stage f o p ∈ jobs f := List.mem_map_of_mem work
  have same : ∀ j ∈ jobs f,j.1 = p → j = stage f o p := by
    intro j hj equality
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hj
    change q = p at equality
    subst q
    rfl
  have hit : p ∈ hits f ↔ responds (negative (jobs f)) (stage f o p) = true := by
    constructor
    · rintro h
      obtain ⟨j,inList,id⟩ := List.mem_map.mp h
      have ⟨mem,yes⟩ := List.mem_filter.mp inList
      rwa [same j mem id] at yes
    · intro yes
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨recorded,yes⟩)
  rw [hit]
  cases live : viable o p with
  | false =>
    simp [stage,live,responds]
  | true =>
    have offered : ∃ j ∈ jobs f,j.2 = some (residual f p) :=
      ⟨stage f o p,recorded,by simp [stage,live]⟩
    simp [stage,live,responds,negative_exact,offered]

theorem learned_exact {f : CNF Nat} {q : Clause Nat} : q ∈ learned f ↔
    q ∈ candidates f ∧ (viable (GuardImplicationTable.build (base f)) (key q) = false ∨
      refutes (residual f (key q)) = true) := by
  simp only [learned,List.mem_filter,List.contains_iff_mem]
  exact and_congr_right fun h => hits_exact (List.mem_dedup.mpr (List.mem_map_of_mem h))

theorem old_learned_survives (f : CNF Nat) : CachedDenials.learned f ⊆ learned f := by
  intro q h
  rw [CachedDenials.learned_eq] at h
  obtain ⟨used,yes⟩ := List.mem_filter.mp h
  have old : rejects (residual f (key q)) = true :=
    (CachedDenials.learns_key f q).trans yes
  exact learned_exact.mpr ⟨used,.inr (refutes_retains old)⟩

private theorem assign_tracks {a : Nat → Bool} (ps : Clause Nat) (fits : ∀ l ∈ ps,a l.1 = l.2) :
    CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.applyAssignList_cons,ih (fun q h => fits q (List.mem_cons_of_mem _ h)),
      ← fits l List.mem_cons_self,Function.update_eq_self]

theorem learned_sound {f : CNF Nat} {q : Clause Nat} (used : q ∈ learned f)
    {a : Nat → Bool} (model : f.eval a = true) : q.eval a = true := by
  obtain ⟨offered,quick | matched⟩ := learned_exact.mp used
  · have on : key q ∈ keys f := List.mem_dedup.mpr (List.mem_map_of_mem offered)
    have before : key q ∈ CachedDenials.hits f := by
      change key q ∈ (keys f).filter (CachedDenials.answer f (GuardImplicationTable.build (base f)))
      refine List.mem_filter.mpr ⟨on,?_⟩
      simp [CachedDenials.answer,quick]
    have old : WidePairSupport.learns f q = true := by
      rw [← CachedDenials.learns_key f q]
      exact (CachedDenials.hits_exact on).mp before
    exact learns_sound old model
  · apply Bool.eq_true_of_not_eq_false
    intro no
    have fit := (denial_exact a q).mpr no
    have restricted : (f.restrictList (denial q)).Satisfiable := by
      refine ⟨a,?_⟩
      rw [CNF.eval_restrictList,assign_tracks (denial q) fit]
      exact model
    apply refutes_sound matched
    unfold residual
    rw [CachedDenials.restrict_key]
    exact (unitPrep_exact _).mpr restricted

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

theorem enrich_model (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = f.eval a := by
  rw [enrich,CNF.eval_append,Bool.eq_iff_iff]
  exact ⟨fun both => (Bool.and_eq_true_iff.mp both).1,fun model =>
    Bool.and_eq_true_iff.mpr ⟨model,(CNF.eval_eq_true_iff ..).mpr fun _ used => learned_sound used model⟩⟩

def afterLearn (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (Capacity.inspect f).orElse fun _ => TwoWideBinaryClosure.Cached.decideCNF k cap f

theorem afterLearn_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : afterLearn k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases result : Capacity.inspect f with
  | none => exact TwoWideBinaryClosure.Cached.decideCNF_exact (by simpa [afterLearn,result] using hit)
  | some v =>
    have eq : v = b := by simpa [afterLearn,result] using hit
    exact Capacity.inspect_exact (eq ▸ result)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (Capacity.inspect f).orElse fun _ =>
    (afterLearn k cap (enrich f)).orElse fun _ => CachedDenials.afterInspect k cap f

private theorem enrich_sat (f : CNF Nat) : (enrich f).Satisfiable ↔ f.Satisfiable := by
  simp [CNF.Satisfiable,enrich_model]

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases top : Capacity.inspect f with
  | some v =>
    have eq : v = b := by simpa [decideCNF,top] using hit
    exact Capacity.inspect_exact (eq ▸ top)
  | none =>
    cases middle : afterLearn k cap (enrich f) with
    | some v =>
      have eq : v = b := by simpa [decideCNF,top,middle] using hit
      exact (afterLearn_exact (eq ▸ middle)).trans (enrich_sat f)
    | none =>
      exact CachedDenials.decideCNF_exact (by
        simpa [CachedDenials.decideCNF,top,decideCNF,middle] using hit)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : CachedDenials.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases top : Capacity.inspect f with
  | some v => simpa [CachedDenials.decideCNF,top,decideCNF] using old
  | none =>
    cases middle : afterLearn k cap (enrich f) with
    | none => simpa [CachedDenials.decideCNF,top,decideCNF,middle] using old
    | some v =>
      have eq := Bool.eq_iff_iff.mpr ((afterLearn_exact middle).trans
        ((enrich_sat f).trans (CachedDenials.decideCNF_exact old).symm))
      simp [decideCNF,top,middle,eq]

theorem worlds_bound (f : CNF Nat) : (worlds (jobs f)).length ≤ (keys f).length := by
  have a : (worlds (jobs f)).length ≤ ((jobs f).filterMap Prod.snd).length := (List.dedup_sublist _).length_le
  have b : ((jobs f).filterMap Prod.snd).length ≤ (jobs f).length := List.length_filterMap_le ..
  exact a.trans (b.trans_eq (by simp [jobs]))

end CanonicalResidual.WidePairSupport.ConditionalCapacity
