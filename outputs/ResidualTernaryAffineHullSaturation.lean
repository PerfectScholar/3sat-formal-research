import ResidualTernaryAffineHullSaturationScope

/-! Accumulate only genuinely new consequences from the simultaneous clause-pair summaries. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis
  (compact compact_exact)

abbrev Plan := Names × Form

def scopeNames (q : Context) : Names :=
  (namesFor q).eraseDupsBy fun u v => decide (u = v)

theorem scopeNames_mem (q : Context) (v : Nat) : v ∈ scopeNames q ↔ v ∈ namesFor q := by
  simp only [scopeNames,List.mem_eraseDupsBy_eq]

def plan (q : Context) : Plan := (scopeNames q,q.2)

def initial (g : Equations) : Equations := AffineRelativeBasis.select [] (PhaseJoin.AffineRows.project g [])

def summaries (p : Plan) (g : Equations) : Equations :=
  (pairs p.2).flatMap fun rs => pairSummary p.1 (g,rs)

def advance (p : Plan) (g : Equations) : Equations :=
  AffineRelativeBasis.select g (summaries p g) ++ g

def Stable (p : Plan) (g : Equations) : Prop :=
  ∀ a : Assignment, g.Holds a → (summaries p g).Holds a

def Bounded (p : Plan) (g : Equations) : Prop := Scoped p.1 g ∧ ∃ old, compact old = g

theorem initial_exact (g : Equations) (a : Assignment) : (initial g).Holds a ↔ g.Holds a := by
  have projection : (PhaseJoin.AffineRows.project g []).Holds a ↔ g.Holds a := by
    rw [PhaseJoin.AffineRows.project_exact]
    constructor
    · rintro ⟨b,agree,model⟩
      have same : b = a := funext fun v => agree v List.not_mem_nil
      exact same ▸ model
    · intro model
      exact ⟨a,fun _ _ => rfl,model⟩
  exact (AffineRelativeBasis.select_exact [] _ a (fun _ h => (List.not_mem_nil h).elim)).trans projection

private theorem initial_compacted (g : Equations) :
    compact (PhaseJoin.AffineRows.project g []) = initial g := by
  have formula := AffineRelativeBasis.compact_append [] (PhaseJoin.AffineRows.project g [])
  simpa only [List.nil_append,show compact [] = [] from rfl,List.append_nil,initial] using formula

theorem initial_bounded (q : Context) : Bounded (plan q) (initial q.1) := by
  refine ⟨?_,⟨_,initial_compacted _⟩⟩
  intro e seen
  have member : e ∈ PhaseJoin.AffineRows.project q.1 [] :=
    List.mem_reverse.mp ((AffineRelativeBasis.select_sublist [] _).subset seen)
  have covered := PhaseJoin.AffineRows.project_board q.1 [] e member
  refine ⟨covered.nodup (XORSAT.nodup_labels _),fun v hv => (scopeNames_mem q v).mpr ?_⟩
  exact List.mem_append_left _ (covered.subset hv)

theorem summaries_scoped (p : Plan) (g : Equations) : Scoped p.1 (summaries p g) := by
  intro e used
  obtain ⟨rs,_,inPair⟩ := List.mem_flatMap.mp used
  exact pairSummary_scoped p.1 (g,rs) e inPair

theorem advance_exact (p : Plan) (g : Equations) (a : Assignment) :
    (advance p g).Holds a ↔ g.Holds a ∧ (summaries p g).Holds a := by
  unfold advance
  rw [holds_append]
  exact ⟨fun ⟨chosen,base⟩ => ⟨base,(AffineRelativeBasis.select_exact g _ a base).mp chosen⟩,
    fun ⟨base,all⟩ => ⟨(AffineRelativeBasis.select_exact g _ a base).mpr all,base⟩⟩

theorem advance_preserves {p : Plan} {g : Equations} {a : Assignment}
    (base : g.Holds a) (source : p.2.eval a = true) : (advance p g).Holds a := by
  apply (advance_exact p g a).mpr
  refine ⟨base,fun e used => ?_⟩
  obtain ⟨⟨r,s⟩,offered,chosen⟩ := List.mem_flatMap.mp used
  obtain ⟨hr,hs⟩ := pairs_mem.mp offered
  exact pairSummary_preserves p.1 (g,(r,s)) base
    ((CNF.eval_eq_true_iff ..).mp source r hr) ((CNF.eval_eq_true_iff ..).mp source s hs) e chosen

private theorem select_congr {g h : Equations}
    (same : ∀ a : Assignment, g.Holds a ↔ h.Holds a) (es : Equations) :
    AffineRelativeBasis.select g es = AffineRelativeBasis.select h es := by
  have sameStep (b : Equations) (e : Eqn) :
      AffineRelativeBasis.step g b e = AffineRelativeBasis.step h b e := by
    have query : PhaseJoin.AffineWidthTwo.implies (b++g,e) = PhaseJoin.AffineWidthTwo.implies (b++h,e) := by
      apply Bool.eq_iff_iff.mpr
      rw [PhaseJoin.AffineWidthTwo.implies_exact,PhaseJoin.AffineWidthTwo.implies_exact]
      simp only [holds_append,same]
    simp only [AffineRelativeBasis.step,query]
  have steps : AffineRelativeBasis.step g = AffineRelativeBasis.step h := funext fun b => funext (sameStep b)
  simp only [AffineRelativeBasis.select,steps]

theorem append_select_bounded {p : Plan} {g es : Equations} (fits : Bounded p g)
    (newRows : Scoped p.1 es) : Bounded p (AffineRelativeBasis.select g es ++ g) := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with learned | previous
    · exact newRows e (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist g _).subset learned))
    · exact fits.1 e previous
  · obtain ⟨old,representation⟩ := fits.2
    have same (a : Assignment) : old.Holds a ↔ g.Holds a := by
      rw [← representation]
      exact (compact_exact ..).symm
    refine ⟨old ++ es,?_⟩
    rw [AffineRelativeBasis.compact_append,select_congr same,representation]

theorem advance_bounded {p : Plan} {g : Equations} (fits : Bounded p g) : Bounded p (advance p g) :=
  append_select_bounded fits (summaries_scoped p g)

theorem advance_length_lt {p : Plan} {g : Equations} (changes : advance p g ≠ g) :
    g.length < (advance p g).length := by
  have learned : AffineRelativeBasis.select g (summaries p g) ≠ [] :=
    fun h => changes (by simp [advance,h])
  have size : 0 < (AffineRelativeBasis.select g (summaries p g)).length :=
    List.length_pos_iff.mpr learned
  simp only [advance,List.length_append]
  omega

theorem advance_fixed_iff (p : Plan) (g : Equations) : advance p g = g ↔ Stable p g := by
  constructor
  · intro same a base
    exact ((advance_exact p g a).mp (by simpa only [same] using base)).2
  · intro entails
    have drops (todo : Equations) (sound : ∀ a : Assignment, g.Holds a → todo.Holds a) :
        AffineRelativeBasis.select g todo = [] := by
      induction todo with
      | nil => rfl
      | cons e es ih =>
        have known := (PhaseJoin.AffineWidthTwo.implies_exact ([] ++ g) e).mpr fun a base =>
          sound a (by simpa using base) e List.mem_cons_self
        have tail (a : Assignment) (base : g.Holds a) : AffineSystem.Holds es a :=
          fun d used => sound a base d (List.mem_cons_of_mem _ used)
        simpa only [AffineRelativeBasis.select,List.foldl_cons,AffineRelativeBasis.step,known,ite_true]
          using ih tail
    simp [advance,drops _ entails]

theorem advance_monotone (p : Plan) {g h : Equations}
    (inside : ∀ a : Assignment, g.Holds a → h.Holds a) {a : Assignment}
    (now : (advance p g).Holds a) : (advance p h).Holds a := by
  obtain ⟨base,consequences⟩ := (advance_exact p g a).mp now
  apply (advance_exact p h a).mpr
  refine ⟨inside a base,fun e offered => ?_⟩
  obtain ⟨⟨r,s⟩,used,selected⟩ := List.mem_flatMap.mp offered
  have scope := (pairSummary_scoped p.1 (h,(r,s)) e selected).2
  have originalLaw := (pairSummary_complete p.1 (h,(r,s)) e scope).mp (fun b all => all e selected)
  apply (pairSummary_complete p.1 (g,(r,s)) e scope).mpr
    (fun b model => originalLaw b (inside b model)) a
  exact fun d hd => consequences d (List.mem_flatMap.mpr ⟨(r,s),used,hd⟩)

theorem iteration_preserves (p : Plan) (start : Equations) (k : Nat) (a : Assignment)
    (source : p.2.eval a = true) :
    ((advance p)^[k] start).Holds a ↔ start.Holds a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun h => ih.mp ((advance_exact _ _ _).mp h).1,fun h => advance_preserves (ih.mpr h) source⟩

theorem iteration_bounded {p : Plan} {start : Equations} (fits : Bounded p start) (k : Nat) :
    Bounded p ((advance p)^[k] start) := by
  induction k with
  | zero => exact fits
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact advance_bounded ih

theorem iteration_refines (p : Plan) (start : Equations) (k : Nat) (a : Assignment)
    (now : ((advance p)^[k] start).Holds a) : start.Holds a := by
  induction k with
  | zero => exact now
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at now
    exact ih ((advance_exact _ _ _).mp now).1

theorem fixed_after {p : Plan} {start : Equations} (fits : Bounded p start) (k : Nat)
    (fuel : p.1.length+1 ≤ start.length+k) :
    advance p ((advance p)^[k] start) = (advance p)^[k] start := by
  induction k generalizing start with
  | zero =>
    change advance p start = start
    by_contra changes
    have bigger := advance_length_lt changes
    have next := advance_bounded fits
    have size := compacted_length_le next.1 next.2
    omega
  | succ k ih =>
    by_cases fixed : advance p start = start
    · rwa [Function.iterate_fixed fixed]
    · rw [Function.iterate_succ_apply]
      have rise := advance_length_lt fixed
      exact ih (advance_bounded fits) (by omega)

def rounds (q : Context) (k : Nat) : Equations := (advance (plan q))^[k] (initial q.1)

def budget (q : Context) : Nat := (plan q).1.length+1-(initial q.1).length

def close (q : Context) : Equations := rounds q (budget q)

theorem close_fixed (q : Context) : advance (plan q) (close q) = close q :=
  fixed_after (initial_bounded q) (budget q) (by unfold budget; omega)

theorem close_greatest (q : Context) (h : Equations)
    (below : ∀ a : Assignment, h.Holds a → q.1.Holds a) (fixed : Stable (plan q) h)
    (a : Assignment) (model : h.Holds a) : (close q).Holds a := by
  have main (k : Nat) (b : Assignment) (given : h.Holds b) : (rounds q k).Holds b := by
    induction k generalizing b with
    | zero => exact (initial_exact q.1 b).mpr (below b given)
    | succ k ih =>
      change ((advance (plan q))^[k+1] (initial q.1)).Holds b
      rw [Function.iterate_succ_apply']
      exact advance_monotone (plan q) ih ((advance_exact _ _ _).mpr ⟨given,fixed b given⟩)
  exact main _ a model

theorem close_exact (q : Context) (a : Assignment) (source : q.2.eval a = true) :
    (close q).Holds a ↔ q.1.Holds a :=
  (iteration_preserves (plan q) (initial q.1) (budget q) a source).trans (initial_exact q.1 a)

theorem close_refines (q : Context) (a : Assignment) (model : (close q).Holds a) : q.1.Holds a :=
  (initial_exact _ _).mp (iteration_refines _ _ _ _ model)

theorem close_refines_round (q : Context) (k : Nat) (a : Assignment) (model : (close q).Holds a) :
    (rounds q k).Holds a := by
  have ordered (j : Nat) (b : Assignment) (holds : (close q).Holds b) : (rounds q j).Holds b := by
    induction j generalizing b with
    | zero => exact (initial_exact _ _).mpr (close_refines q b holds)
    | succ j ih =>
      change ((advance (plan q))^[j+1] (initial q.1)).Holds b
      rw [Function.iterate_succ_apply']
      exact advance_monotone (plan q) ih (by simpa only [close_fixed] using holds)
  exact ordered k a model

theorem close_dominates_one_pass (q : Context) (a : Assignment) (model : (close q).Holds a) :
    (strengthen q).Holds a := by
  apply (holds_append _ _ _).mpr
  refine ⟨fun e offered => ?_,close_refines q a model⟩
  obtain ⟨⟨r,s⟩,used,old⟩ := List.mem_flatMap.mp offered
  have localScope := (pairSummary_scoped (namesFor q) (q.1,(r,s)) e old).2
  have known := (pairSummary_complete (namesFor q) (q.1,(r,s)) e localScope).mp (fun b all => all e old)
  have scope : e.vars ⊆ (plan q).1 := fun _ h => (scopeNames_mem q _).mpr (localScope h)
  apply (pairSummary_complete (plan q).1 (close q,(r,s)) e scope).mpr
    (fun b hb => known b (close_refines q b hb)) a
  have stable := (advance_fixed_iff _ _).mp (close_fixed q) a model
  exact fun d hd => stable d (List.mem_flatMap.mpr ⟨(r,s),used,hd⟩)

def reject (q : Context) : Bool := !XORSAT.solve (close q)

theorem reject_sound {q : Context} (hit : reject q = true) :
    ¬ ∃ a : Assignment, q.1.Holds a ∧ q.2.eval a = true := by
  rintro ⟨a,base,source⟩
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,(close_exact q a source).mpr base⟩
  simp [reject,live] at hit

theorem reject_retains (q : Context) (old : rejects q = true) : reject q = true := by
  unfold reject
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro sat
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp sat
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,close_dominates_one_pass q a model⟩
  simp [rejects,live] at old

def runChecked (f : Form) : Option Bool := finish f (close (seed f,f))

theorem runChecked_exact {f : Form} {b : Bool} (returned : runChecked f = some b) :
    b = true ↔ f.Satisfiable := by
  apply finish_exact _ returned
  intro a model
  exact (close_exact (seed f,f) a model).mpr (seed_sound model)

def run (f : Form) : Option Bool :=
  runChecked (BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize f)

theorem run_exact {f : Form} {b : Bool} (returned : run f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (runChecked_exact returned).trans (BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_exact f)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
