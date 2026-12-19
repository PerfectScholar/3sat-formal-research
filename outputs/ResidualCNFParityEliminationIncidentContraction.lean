import ResidualCNFParityEliminationContractionInput

/-! A forced relation between incident edge labels fixes the difference of their other endpoints. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Incident

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2400000
set_option maxRecDepth 9600

def relationRows (x y : Nat) (bit : Bool) : CNF Nat :=
  [[(x,false),(y,!bit)],[(x,true),(y,bit)]]

theorem relationRows_exact (a : Potential) (x y : Nat) (bit : Bool) :
    (relationRows x y bit).eval a = true ↔ (a x ^^ a y) = bit := by
  cases hx : a x <;> cases hy : a y <;> cases bit <;>
    simp [relationRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy]

def relTrial (b : CNF Nat) (x y : Nat) (bit : Bool) : Bool :=
  TwoSAT.solve (relationRows x y bit ++ b)

theorem relTrial_exact {b : CNF Nat} (binary : ∀ r ∈ b, r.length ≤ 2) (x y : Nat) (bit : Bool) :
    relTrial b x y bit = true ↔ ∃ a : Potential, b.eval a = true ∧ (a x ^^ a y) = bit := by
  rw [relTrial,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have short : ∀ r ∈ relationRows x y bit ++ b, r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with rel | orig
    · simp [relationRows] at rel
      rcases rel with rfl | rfl <;> simp
    · exact binary r orig
  rw [and_iff_right short]
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,relationRows_exact,and_comm]

def forcedRel (b : CNF Nat) (x y : Nat) : Option Bool :=
  if relTrial b x y false then
    if relTrial b x y true then none else some false
  else some true

theorem forcedRel_sound {b : CNF Nat} (binary : ∀ r ∈ b, r.length ≤ 2) {a : Potential}
    (model : b.eval a = true) {x y : Nat} {bit : Bool} (pin : forcedRel b x y = some bit) :
    (a x ^^ a y) = bit := by
  have possible := (relTrial_exact binary x y (a x ^^ a y)).mpr ⟨a,model,rfl⟩
  cases h : a x ^^ a y <;> cases low : relTrial b x y false <;>
    cases high : relTrial b x y true <;> simp_all [forcedRel]

theorem forcedRel_complete {b : CNF Nat} (binary : ∀ r ∈ b, r.length ≤ 2) (live : b.Satisfiable)
    {x y : Nat} {bit : Bool} (fixed : ∀ a : Potential, b.eval a = true → (a x ^^ a y) = bit) :
    forcedRel b x y = some bit := by
  obtain ⟨a,model⟩ := live
  have possible := (relTrial_exact binary x y bit).mpr ⟨a,model,fixed a model⟩
  have impossible : relTrial b x y (!bit) ≠ true := by
    intro hit
    obtain ⟨w,good,bad⟩ := (relTrial_exact binary x y (!bit)).mp hit
    have clash := (fixed w good).symm.trans bad
    cases bit <;> contradiction
  cases bit <;> simp_all [forcedRel]

/-- The outer endpoint, the common endpoint, and the original abstract edge variable. -/
abbrev Arc := Nat × Nat × Nat

def orientations (e : Edge) : List Arc :=
  [(e.1,e.2,edgeId e),(e.2,e.1,edgeId e)]

def arcs (f : ParityCNF) : List Arc := (supportEdges f).flatMap orientations

theorem arc_origin {f : ParityCNF} {p : Arc} (used : p ∈ arcs f) :
    ∃ e ∈ supportEdges f, p = (e.1,e.2,edgeId e) ∨ p = (e.2,e.1,edgeId e) := by
  simpa [arcs,orientations] using used

theorem arc_project {f : ParityCNF} {p : Arc} (used : p ∈ arcs f) (a : Potential) :
    project a p.2.2 = edgeBit (ground a) (p.1,p.2.1) := by
  obtain ⟨⟨u,v⟩,_,forward | backward⟩ := arc_origin used
  · subst p
    simp [project,edgeId]
  · subst p
    simp [project,edgeId,edgeBit,Bool.xor_comm]

theorem arc_endpoint {f : ParityCNF} {p : Arc} (used : p ∈ arcs f) : p.1 ∈ endpoints f := by
  obtain ⟨e,seen,forward | backward⟩ := arc_origin used
  · subst p
    exact (endpoints_used seen).1
  · subst p
    exact (endpoints_used seen).2

def meets (p q : Arc) : Bool := (p.2.1 == q.2.1) && decide (p.1 < q.1)

def pinFor (b : CNF Nat) (p q : Arc) : Option (Edge × Bool) :=
  if meets p q then (forcedRel b p.2.2 q.2.2).map ((p.1,q.1), ·) else none

def extraPins (f : ParityCNF) : Pins :=
  let directed := arcs f
  let b := toTwoCNF f
  directed.flatMap fun p => directed.flatMap fun q => (pinFor b p q).toList

theorem extraPins_mem {f : ParityCNF} {e : Edge × Bool} :
    e ∈ extraPins f ↔ ∃ p ∈ arcs f, ∃ q ∈ arcs f, pinFor (toTwoCNF f) p q = some e := by
  simp [extraPins,List.mem_flatMap]

private theorem pinFor_exact {b : CNF Nat} {p q : Arc} {e : Edge × Bool} :
    pinFor b p q = some e ↔
    meets p q = true ∧ e.1 = (p.1,q.1) ∧ forcedRel b p.2.2 q.2.2 = some e.2 := by
  rcases e with ⟨edge,bit⟩
  cases bit <;> cases yes : meets p q <;> simp [pinFor,yes,eq_comm,and_comm]

theorem extraPins_sound {f : ParityCNF} (shape : Shape f) {a : Potential}
    (model : parityEval f a = true) : (equations (extraPins f)).Holds (ground a) := by
  have binaryModel := (toTwoCNF_forward shape a).trans model
  apply (pins_hold _ _).mpr
  intro hit used
  obtain ⟨p,hp,q,hq,yes⟩ := extraPins_mem.mp used
  obtain ⟨guard,equal,pin⟩ := pinFor_exact.mp yes
  have central : p.2.1 = q.2.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp guard).1
  have relation := forcedRel_sound (toTwoCNF_width shape) binaryModel pin
  rw [arc_project hp a,arc_project hq a,← central] at relation
  rw [equal]
  change (ground a p.1 ^^ ground a q.1) = hit.2
  change ((ground a p.1 ^^ ground a p.2.1) ^^ (ground a q.1 ^^ ground a p.2.1)) = hit.2 at relation
  have cancel (x y z : Bool) : ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) := by
    cases x <;> cases y <;> cases z <;> rfl
  exact (cancel _ _ _).symm.trans relation

theorem extraPins_complete {f : ParityCNF} (shape : Shape f) (live : (toTwoCNF f).Satisfiable)
    {p q : Arc} (hp : p ∈ arcs f) (hq : q ∈ arcs f) (guard : meets p q = true) {bit : Bool}
    (fixed : ∀ a : Potential, (toTwoCNF f).eval a = true → (a p.2.2 ^^ a q.2.2) = bit) :
    ((p.1,q.1),bit) ∈ extraPins f :=
  extraPins_mem.mpr ⟨p,hp,q,hq,pinFor_exact.mpr
    ⟨guard,rfl,forcedRel_complete (toTwoCNF_width shape) live fixed⟩⟩

theorem extraPins_endpoints {f : ParityCNF} {e : Edge × Bool} (used : e ∈ extraPins f) :
    e.1.1 ∈ endpoints f ∧ e.1.2 ∈ endpoints f := by
  obtain ⟨p,hp,q,hq,yes⟩ := extraPins_mem.mp used
  rw [(pinFor_exact.mp yes).2.1]
  exact ⟨arc_endpoint hp,arc_endpoint hq⟩

def pins (f : ParityCNF) : Pins := Contraction.discover f ++ extraPins f

theorem pins_sound {f : ParityCNF} (shape : Shape f) {a : Potential}
    (model : parityEval f a = true) : (equations (pins f)).Holds (ground a) := by
  apply (pins_hold _ _).mpr
  intro e used
  rcases List.mem_append.mp used with first | more
  · exact (pins_hold _ _).mp (discover_sound shape model) e first
  · exact (pins_hold _ _).mp (extraPins_sound shape model) e more

def signedTable (f : ParityCNF) : Table := table (endpoints f) (pins f)

theorem incident_contracts {f : ParityCNF} {e : Edge} {v : Bool} (found : (e,v) ∈ extraPins f) :
    (lookup (signedTable f) e.1).1 = (lookup (signedTable f) e.2).1 := by
  obtain ⟨near,far⟩ := extraPins_endpoints found
  have used : (e,v) ∈ pins f := List.mem_append_right _ found
  have joined : Linked (graph (pins f)) e.1 e.2 :=
    Relation.EqvGen.rel _ _ (List.mem_map_of_mem (f := Prod.fst) used)
  simp only [signedTable,table_read near,table_read far]
  exact rep_eq_of_linked near joined

def compile (f : ParityCNF) : Option ParityCNF :=
  if shapeCheck f then
    if TwoSAT.solve (toTwoCNF f) && XORSAT.solve (equations (pins f)) then
      some (quotient (signedTable f) f)
    else some [[]]
  else none

theorem compile_exact {f g : ParityCNF} (found : compile f = some g) :
    Shape g ∧ ((∃ a, parityEval g a = true) ↔ ∃ a, parityEval f a = true) := by
  unfold compile at found
  split at found
  · rename_i checked
    have shape := (shapeCheck_exact f).mp checked
    split at found
    · obtain rfl := Option.some.inj found
      exact ⟨quotient_shape shape _,quotient_sat_of_forced shape (fun _ => pins_sound shape)⟩
    · rename_i impossible
      obtain rfl := Option.some.inj found
      refine ⟨by simp [Shape],?_⟩
      have notSat : ¬ ∃ a, parityEval f a = true := by
        rintro ⟨a,h⟩
        have xorLive := (XORSAT.solve_eq_true_iff _).mpr ⟨ground a,pins_sound shape h⟩
        have rel := (toTwoCNF_forward shape a).trans h
        have binLive := (TwoSAT.solve_eq_true_iff_mem _).mpr
          (mem_TwoSAT.mpr ⟨toTwoCNF_width shape,project a,rel⟩)
        exact impossible (Bool.and_eq_true_iff.mpr ⟨binLive,xorLive⟩)
      exact iff_of_false (by rintro ⟨a,bad⟩; simp [parityEval] at bad) notSat
  · cases found

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Incident
