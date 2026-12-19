import ResidualCNFParityEliminationContraction

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3200000
set_option maxRecDepth 9200

def trial (b : CNF Nat) (e : Edge) (value : Bool) : Bool := TwoSAT.solve ([(edgeId e,value)] :: b)

def forced (b : CNF Nat) (e : Edge) : Option Bool :=
  if trial b e false then
    if trial b e true then none else some false
  else some true

def pinAt (f : ParityCNF) (e : Edge) : Option (Edge × Bool) :=
  (forced (toTwoCNF f) e).map (e, ·)

def discover (f : ParityCNF) : Pins := (supportEdges f).filterMap (pinAt f)

def endpoints (f : ParityCNF) : List Nat :=
  ((supportEdges f).flatMap (fun e => [e.1,e.2])).dedup

theorem endpoints_used {f : ParityCNF} {e : Edge} (used : e ∈ supportEdges f) :
    e.1 ∈ endpoints f ∧ e.2 ∈ endpoints f :=
  ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,used,List.mem_cons_self⟩),
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,used,by simp⟩)⟩

theorem discover_mem {f : ParityCNF} {e : Edge} {v : Bool} :
    (e,v) ∈ discover f ↔ e ∈ supportEdges f ∧ forced (toTwoCNF f) e = some v := by
  simp only [discover,List.mem_filterMap,pinAt,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨d,used,b,some,eq,rfl⟩
    subst d
    exact ⟨used,some⟩
  · rintro ⟨seen,pinned⟩
    exact ⟨e,seen,v,pinned,rfl,rfl⟩

theorem trial_exact {b : CNF Nat} (binary : ∀ r ∈ b,r.length ≤ 2) (e : Edge) (v : Bool) :
    trial b e v = true ↔ ∃ a : Potential,b.eval a = true ∧ a (edgeId e) = v := by
  rw [trial,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have short : ∀ r ∈ ([(edgeId e,v)] :: b),r.length ≤ 2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | used
    · simp
    · exact binary r used
  rw [and_iff_right short]
  simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_cons,Literal.eval,and_comm]

private theorem trial_of_model {b : CNF Nat} (binary : ∀ r ∈ b,r.length ≤ 2)
    {a : Potential} (model : b.eval a = true) {e : Edge} {v : Bool} (atBit : a (edgeId e) = v) :
    trial b e v = true := (trial_exact binary e v).mpr ⟨a,model,atBit⟩

theorem forced_sound {b : CNF Nat} (binary : ∀ r ∈ b,r.length ≤ 2) {a : Potential}
    (model : b.eval a = true) {e : Edge} {v : Bool} (pinned : forced b e = some v) :
    a (edgeId e) = v := by
  by_cases low : trial b e false = true
  · by_cases high : trial b e true = true
    · simp [forced,low,high] at pinned
    · have known : v = false := by simpa [forced,low,high,eq_comm] using pinned
      cases value : a (edgeId e)
      · exact known.symm
      · exact (high (trial_of_model binary model value)).elim
  · have known : v = true := by simpa [forced,low,eq_comm] using pinned
    cases value : a (edgeId e)
    · exact (low (trial_of_model binary model value)).elim
    · exact known.symm

theorem forced_complete {b : CNF Nat} (binary : ∀ r ∈ b,r.length ≤ 2) (live : b.Satisfiable)
    {e : Edge} {v : Bool} (all : ∀ a, b.eval a = true → a (edgeId e) = v) : forced b e = some v := by
  obtain ⟨w,model⟩ := live
  have possible := trial_of_model binary model (all w model)
  have impossible : trial b e (!v) ≠ true := by
    intro found
    obtain ⟨a,fit,opposite⟩ := (trial_exact binary e (!v)).mp found
    have contradiction := (all a fit).symm.trans opposite
    cases v <;> contradiction
  cases v <;> simp_all [forced]

theorem discover_sound {f : ParityCNF} (shape : Shape f) {a : Potential}
    (model : parityEval f a = true) : (equations (discover f)).Holds (ground a) := by
  have rel := (toTwoCNF_forward shape a).trans model
  apply (pins_hold _ _).mpr
  rintro ⟨e,v⟩ used
  have pinned := (discover_mem.mp used).2
  have actual := forced_sound (toTwoCNF_width shape) rel pinned
  simpa [project,edgeId] using actual

theorem representatives_independent {ns : List Nat} {left right : Pins} (same : graph left = graph right) :
    (table ns left).map (fun p => (p.1,p.2.1)) = (table ns right).map (fun p => (p.1,p.2.1)) := by
  simp only [table,List.map_map,Function.comp_def,data,same]

def make (f : ParityCNF) : Table := table (endpoints f) (discover f)

theorem quotient_sat_of_forced {f : ParityCNF} {ps : Pins} (shape : Shape f)
    (forcedPins : ∀ a, parityEval f a = true → (equations ps).Holds (ground a)) :
    (∃ a, parityEval (quotient (table (endpoints f) ps) f) a = true) ↔
      ∃ a, parityEval f a = true := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨readGround (expand (table (endpoints f) ps) a),(quotient_eval shape _ _).symm.trans yes⟩
  · rintro ⟨a,sat⟩
    have fit := forcedPins a sat
    let out := readGround (expand (table (endpoints f) ps) (ground a))
    have agree (e : Edge) (used : e ∈ supportEdges f) :
        project a (edgeId e) = edgeBit (ground out) e := by
      obtain ⟨first,last⟩ := endpoints_used used
      dsimp only [out]
      rw [edgeBit_ground_readGround]
      change project a (edgeId e) =
        (expand (table (endpoints f) ps) (ground a) e.1 ^^
          expand (table (endpoints f) ps) (ground a) e.2)
      rw [expand_model fit first,expand_model fit last]
      rcases e with ⟨u,v⟩
      simp [project,edgeId,edgeBit]
    have same := (toTwoCNF_eval shape agree).symm.trans (toTwoCNF_forward shape a)
    exact ⟨ground a,(quotient_eval shape _ _).trans (same.trans sat)⟩

theorem quotient_sat {f : ParityCNF} (shape : Shape f) :
    (∃ a, parityEval (quotient (make f) f) a = true) ↔ ∃ a, parityEval f a = true :=
  quotient_sat_of_forced shape (fun _ => discover_sound shape)

theorem quotient_lifts_pins {f : ParityCNF} (fit : XORSAT.Satisfiable (equations (discover f))) (a : Potential) :
    (equations (discover f)).Holds (expand (make f) a) := by
  obtain ⟨p,legal⟩ := fit
  apply expand_satisfies legal _ a
  rintro ⟨e,v⟩ used
  exact endpoints_used (discover_mem.mp used).1

def compile (f : ParityCNF) : Option ParityCNF :=
  if shapeCheck f then
    if TwoSAT.solve (toTwoCNF f) && XORSAT.solve (equations (discover f)) then
      some (quotient (make f) f)
    else some [[]]
  else none

theorem compile_exact {f g : ParityCNF} (found : compile f = some g) :
    Shape g ∧ ((∃ a,parityEval g a = true) ↔ ∃ a,parityEval f a = true) := by
  unfold compile at found
  split at found
  · rename_i checked
    have shape := (shapeCheck_exact f).mp checked
    split at found
    · obtain rfl := Option.some.inj found
      exact ⟨quotient_shape shape _,quotient_sat shape⟩
    · rename_i impossible
      obtain rfl := Option.some.inj found
      refine ⟨by simp [Shape],?_⟩
      have notSat : ¬ ∃ a, parityEval f a = true := by
        rintro ⟨a,h⟩
        have choose := (XORSAT.solve_eq_true_iff _).mpr ⟨ground a,discover_sound shape h⟩
        have rel := (toTwoCNF_forward shape a).trans h
        have sat : TwoSAT.solve (toTwoCNF f) = true :=
          (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨toTwoCNF_width shape,project a,rel⟩)
        exact impossible (Bool.and_eq_true_iff.mpr ⟨sat,choose⟩)
      exact iff_of_false (by rintro ⟨a,bad⟩; simp [parityEval] at bad) notSat
  · cases found

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
