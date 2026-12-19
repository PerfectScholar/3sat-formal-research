import ResidualSharedXORPropagation
import ResidualAffineWidthTwoStructure
import ResidualPhaseAffineProjection
import CslibFrontier.Computability.Complexity.Problems.TwoSAT

/-! When every remaining factor offers two choices, keep one switch per factor and project the affine board to the names actually read. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Binary

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open PrivateXORProjection (Loads)

abbrev Terms := List (Clause Nat)
abbrev Blocks := List Terms
abbrev Prepared := (Equations × CNF Nat) × Blocks

def viable (p : Equations × Clause Nat) : Bool := XORSAT.solve (Propagation.pins p.2 ++ p.1)

def live (p : Equations × Loads) : Terms := ((terms p.2).filter fun t => viable (p.1,t)).dedup

def TermsTrue (ts : Terms) (a : Assignment) : Prop := ∃ t ∈ ts, ∀ l ∈ t, Literal.eval a l = true

theorem live_exact {F : Equations} (f : Loads) {a : Assignment} (board : F.Holds a) :
    TermsTrue (live (F,f)) a ↔ PrivateXORProjection.factor f a = true := by
  rw [factor_true]
  constructor
  · rintro ⟨t,h,clauses⟩
    exact ⟨t,(List.mem_filter.mp (List.mem_dedup.mp h)).1,clauses⟩
  · rintro ⟨t,h,clauses⟩
    have holds : (Propagation.pins t ++ F).Holds a := by
      simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro ((Propagation.pins_exact t a).mpr clauses) board
    exact ⟨t,List.mem_dedup.mpr (List.mem_filter.mpr ⟨h,(XORSAT.solve_eq_true_iff _).mpr ⟨a,holds⟩⟩),clauses⟩

def trim (s : State) : CNF Nat := s.1.2.map fun c => AffineCollectiveFusion.active (s.1.1,c)

def prepare (s : State) : Prepared := ((s.1.1,trim s),s.2.map fun f => live (s.1.1,f))

def Reads (p : Prepared) : List Nat := (p.1.2.flatten ++ p.2.flatten.flatten).map Prod.fst

def forget (p : Prepared) : List Nat := (XORSAT.labels p.1.1).filter fun v => !(Reads p).contains v

def boundary (p : Prepared) : Equations := AffineRows.project p.1.1 (forget p)

def ordinaryOK (p : Prepared) : Bool := p.1.2.all fun c => decide (c.length ≤ 2)

def choicesOK (p : Prepared) : Bool := p.2.all fun ts => decide (ts.length ≤ 2)

def PreparedHolds (p : Prepared) (F : Equations) (a : Assignment) : Prop :=
  F.Holds a ∧ p.1.2.eval a = true ∧ ∀ ts ∈ p.2, TermsTrue ts a

private theorem read_not_forgotten {p : Prepared} {v : Nat} (read : v ∈ Reads p) : v ∉ forget p := by
  intro denied
  have rejected : (!(Reads p).contains v) = true := (List.mem_filter.mp denied).2
  simp at rejected
  exact rejected read

private theorem trim_exact {s : State} {a : Assignment} (holds : s.1.1.Holds a) :
    (trim s).eval a = true ↔ s.1.2.eval a = true := by
  simp only [trim,CNF.eval_eq_true_iff,List.forall_mem_map,AffineCollectiveFusion.active_exact holds]

private theorem prepared_exact (s : State) (a : Assignment) : PreparedHolds (prepare s) s.1.1 a ↔ Holds s a := by
  constructor
  · rintro ⟨hF,hC,each⟩
    exact ⟨⟨hF,(trim_exact hF).mp hC⟩,fun f hf => (live_exact f hF).mp (each _ (List.mem_map_of_mem hf))⟩
  · rintro ⟨⟨hF,hC⟩,each⟩
    refine ⟨hF,(trim_exact hF).mpr hC,?_⟩
    intro ts hts
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hts
    exact (live_exact f hF).mpr (each f hf)

private theorem unchanged_on_reads {p : Prepared} {a b : Assignment}
    (agrees : Cofactor.AgreesOutside (forget p) b a) :
    (p.1.2.eval a = true ∧ ∀ ts ∈ p.2, TermsTrue ts a) ↔
      (p.1.2.eval b = true ∧ ∀ ts ∈ p.2, TermsTrue ts b) := by
  have cEq : p.1.2.eval b = p.1.2.eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨c,hc,sign,hl⟩ := CNF.mem_vars.mp hv
    exact agrees v (read_not_forgotten (List.mem_map_of_mem (List.mem_append_left _
      (List.mem_flatten.mpr ⟨c,hc,hl⟩))))
  have tEq (ts : Terms) (hts : ts ∈ p.2) : TermsTrue ts a ↔ TermsTrue ts b := by
    have eq (t : Clause Nat) (ht : t ∈ ts) (l : Literal Nat) (hl : l ∈ t) : l.eval a = l.eval b := by
      have present : l ∈ p.2.flatten.flatten := List.mem_flatten.mpr ⟨t,List.mem_flatten.mpr ⟨ts,hts,ht⟩,hl⟩
      have reads : l.1 ∈ Reads p := List.mem_map_of_mem (List.mem_append_right _ present)
      simp [Literal.eval,agrees l.1 (read_not_forgotten reads)]
    constructor <;> rintro ⟨t,ht,h⟩
    · exact ⟨t,ht,fun l hl => (eq t ht l hl).symm.trans (h l hl)⟩
    · exact ⟨t,ht,fun l hl => (eq t ht l hl).trans (h l hl)⟩
  rw [cEq]
  exact and_congr_right fun _ => ⟨fun h ts ht => (tEq ts ht).mp (h ts ht),fun h ts ht => (tEq ts ht).mpr (h ts ht)⟩

theorem boundary_sat (s : State) : (∃ a : Assignment, PreparedHolds (prepare s) (boundary (prepare s)) a) ↔ Satisfiable s := by
  let p := prepare s
  constructor
  · rintro ⟨a,model,live⟩
    obtain ⟨b,agrees,full⟩ := (AffineRows.project_exact p.1.1 (forget p) a).mp model
    have lift := (unchanged_on_reads agrees).mp live
    exact ⟨b,(prepared_exact s b).mp ⟨full,lift⟩⟩
  · rintro ⟨a,sat⟩
    obtain ⟨hF,restrictions⟩ := (prepared_exact s a).mpr sat
    refine ⟨a,(AffineRows.project_exact p.1.1 (forget p) a).mpr ⟨a,fun _ _ => rfl,hF⟩,restrictions⟩

def originalVar (v : Nat) : Nat := 2*v

def switchVar (i : Nat) : Nat := 2*i+1

def lifted (l : Literal Nat) : Literal Nat := (originalVar l.1,l.2)

def units (t : Clause Nat) : CNF Nat := t.map fun l => [lifted l]

def guardedRows (p : Literal Nat × Clause Nat) : CNF Nat := p.2.map fun l => [p.1,lifted l]

def paired (p : Terms × Nat) : CNF Nat :=
  guardedRows ((switchVar p.2,false),p.1.headD []) ++ guardedRows ((switchVar p.2,true),p.1.getD 1 [])

def emit (p : Terms × Nat) : CNF Nat :=
  if p.1.isEmpty then [[]]
  else if decide (p.1.length = 1) then units (p.1.headD [])
  else paired p

theorem emit_width (p : Terms × Nat) : ∀ c ∈ emit p, c.length ≤ 2 := by
  intro c member
  unfold emit at member
  split at member
  · simp_all
  · split at member
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp member
      simp
    · rcases List.mem_append.mp member with left | right
      · obtain ⟨l,_,rfl⟩ := List.mem_map.mp left; simp
      · obtain ⟨l,_,rfl⟩ := List.mem_map.mp right; simp

theorem pair_size (a b : Clause Nat) (i : Nat) : (emit ([a,b],i)).length = a.length + b.length := by
  simp [emit,paired,guardedRows]

private theorem units_eval (ls : Clause Nat) (b : Assignment) :
    (units ls).eval b = true ↔ ∀ l ∈ ls, l.eval (b ∘ originalVar) = true := by
  simp [units,CNF.eval_map_eq_true_iff,Clause.eval_cons,lifted,Literal.eval]

private theorem guarded_eval (i : Nat) (side : Bool) (ls : Clause Nat) (b : Assignment) :
    (guardedRows ((switchVar i,side),ls)).eval b = true ↔
      b (switchVar i) = !side → ∀ l ∈ ls, l.eval (b ∘ originalVar) = true := by
  cases hb : b (switchVar i) <;> cases side <;>
    simp [guardedRows,CNF.eval_map_eq_true_iff,Clause.eval_cons,lifted,Literal.eval,hb]

private theorem emit_sound (p : Terms × Nat) (b : Assignment) (width : p.1.length ≤ 2)
    (sat : (emit p).eval b = true) : TermsTrue p.1 (b ∘ originalVar) := by
  obtain ⟨ts,i⟩ := p
  rcases ts with _ | ⟨a,_ | ⟨c,_ | ⟨d,more⟩⟩⟩
  · simp [emit] at sat
  · exact ⟨a,List.mem_cons_self,(units_eval a b).mp sat⟩
  · have shape : emit ([a,c],i) = guardedRows ((switchVar i,false),a) ++ guardedRows ((switchVar i,true),c) := rfl
    rw [shape,CNF.eval_append,Bool.and_eq_true] at sat
    cases bit : b (switchVar i)
    · exact ⟨c,by simp,(guarded_eval i true c b).mp sat.2 bit⟩
    · exact ⟨a,List.mem_cons_self,(guarded_eval i false a b).mp sat.1 bit⟩
  · simp at width

private theorem emit_complete (p : Terms × Nat) (b : Assignment) (width : p.1.length ≤ 2)
    (term : TermsTrue p.1 (b ∘ originalVar))
    (sets : b (switchVar p.2) = (p.1.headD []).all (Literal.eval (b ∘ originalVar))) : (emit p).eval b = true := by
  obtain ⟨ts,i⟩ := p
  rcases ts with _ | ⟨a,_ | ⟨c,_ | ⟨d,more⟩⟩⟩
  · obtain ⟨t,ht,_⟩ := term; cases ht
  · obtain ⟨t,ht,all⟩ := term
    have eq : t = a := List.mem_singleton.mp ht
    subst t
    exact (units_eval a b).mpr all
  · change b (switchVar i) = a.all (Literal.eval (b ∘ originalVar)) at sets
    have shape : emit ([a,c],i) = guardedRows ((switchVar i,false),a) ++ guardedRows ((switchVar i,true),c) := rfl
    rw [shape,CNF.eval_append,Bool.and_eq_true]
    constructor
    · apply (guarded_eval i false a b).mpr
      intro on
      exact List.all_eq_true.mp (sets.symm.trans on)
    · apply (guarded_eval i true c b).mpr
      intro off
      obtain ⟨t,ht,all⟩ := term
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact Bool.noConfusion ((sets.symm.trans off).symm.trans (List.all_eq_true.mpr all))
      · exact all
  · simp at width

def blocksCNF (bs : Blocks) : CNF Nat := bs.zipIdx.flatMap emit

private def liftAssignment (bs : Blocks) (a : Assignment) : Assignment := fun v =>
  if v % 2 = 0 then a (v/2) else ((bs.getD (v/2) []).headD []).all (Literal.eval a)

private theorem lift_original (bs : Blocks) (a : Assignment) : liftAssignment bs a ∘ originalVar = a := by
  funext v
  have rem : originalVar v % 2 = 0 := by unfold originalVar; omega
  have quo : originalVar v / 2 = v := by unfold originalVar; omega
  simp [liftAssignment,Function.comp_apply,rem,quo]

private theorem lift_switch (bs : Blocks) (a : Assignment) (ts : Terms) (i : Nat) (h : (ts,i) ∈ bs.zipIdx) :
    liftAssignment bs a (switchVar i) = (ts.headD []).all (Literal.eval a) := by
  have rem : switchVar i % 2 ≠ 0 := by unfold switchVar; omega
  have quo : switchVar i / 2 = i := by unfold switchVar; omega
  obtain ⟨within,eq⟩ := List.mem_zipIdx' h
  have get : bs.getD i [] = ts := (List.getD_eq_getElem _ _ within).trans eq.symm
  simp only [liftAssignment,ite_eq_right rem,quo,get]

private theorem blocks_sound (bs : Blocks) (b : Assignment) (small : ∀ ts ∈ bs, ts.length ≤ 2)
    (sat : (blocksCNF bs).eval b = true) : ∀ ts ∈ bs, TermsTrue ts (b ∘ originalVar) := by
  intro ts ht
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  have pos : i < bs.zipIdx.length := by simpa using hi
  have atI : (bs[i],i) ∈ bs.zipIdx := by simpa using List.getElem_mem pos
  exact emit_sound (bs[i],i) b (small _ (List.getElem_mem hi))
    ((CNF.eval_flatMap_eq_true_iff ..).mp sat _ atI)

private theorem blocks_complete (bs : Blocks) (a : Assignment) (small : ∀ ts ∈ bs, ts.length ≤ 2)
    (all : ∀ ts ∈ bs, TermsTrue ts a) : (blocksCNF bs).eval (liftAssignment bs a) = true := by
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  rintro ⟨ts,i⟩ h
  obtain ⟨hi,eq⟩ := List.mem_zipIdx' h
  have member : ts ∈ bs := by rw [eq]; exact List.getElem_mem hi
  apply emit_complete _ _ (small ts member)
  · rw [lift_original]; exact all ts member
  · rw [lift_original]; exact lift_switch bs a ts i h

def compiled (p : Prepared) (G : Equations) : CNF Nat :=
  (p.1.2 ++ AffineWidthTwo.asCNF G).relabel originalVar ++ blocksCNF p.2

private theorem compiled_exact (p : Prepared) (G : Equations) (gWidth : AffineWidthTwo.Narrow G)
    (small : ∀ ts ∈ p.2, ts.length ≤ 2) : (compiled p G).Satisfiable ↔ ∃ a : Assignment, PreparedHolds p G a := by
  have reads (b : Assignment) : (compiled p G).eval b = true ↔
      p.1.2.eval (b ∘ originalVar) = true ∧ G.Holds (b ∘ originalVar) ∧ (blocksCNF p.2).eval b = true := by
    simp only [compiled,CNF.eval_append,CNF.eval_relabel,Bool.and_eq_true,AffineWidthTwo.asCNF_exact gWidth,and_assoc]
  constructor
  · rintro ⟨b,sat⟩
    obtain ⟨base,g,shrunk⟩ := (reads b).mp sat
    exact ⟨b ∘ originalVar,g,base,blocks_sound p.2 b small shrunk⟩
  · rintro ⟨a,g,base,restricted⟩
    refine ⟨liftAssignment p.2 a,(reads _).mpr ?_⟩
    rw [lift_original]
    exact ⟨base,g,blocks_complete p.2 a small restricted⟩

private theorem compiled_width (p : Prepared) (G : Equations) (ordinary : ∀ c ∈ p.1.2, c.length ≤ 2) :
    ∀ c ∈ compiled p G, c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with relabel | blocks
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp relabel
    rcases List.mem_append.mp seen with base | aff
    · simpa [Clause.relabel] using ordinary r base
    · simpa [Clause.relabel] using AffineWidthTwo.asCNF_width G r aff
  · obtain ⟨item,_,inside⟩ := List.mem_flatMap.mp blocks
    exact emit_width item c inside

def solvePrepared (p : Prepared) : Option Bool :=
  if p.2.any List.isEmpty then some false else
  if ordinaryOK p && choicesOK p then
    (AffineWidthTwo.replace (boundary p)).map fun G => TwoSAT.solve (compiled p G)
  else none

theorem solvePrepared_exact {s : State} {b : Bool} (hit : solvePrepared (prepare s) = some b) : b = true ↔ Satisfiable s := by
  let p := prepare s
  change solvePrepared p = some b at hit
  by_cases empty : p.2.any List.isEmpty = true
  · have eq : false = b := by simpa [solvePrepared,empty] using hit
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,sat⟩
    obtain ⟨ts,inside,blank⟩ := List.any_eq_true.mp empty
    have no : ts = [] := List.isEmpty_iff.mp blank
    obtain ⟨_,h, _⟩ := ((prepared_exact s a).mpr sat).2.2 ts inside
    simp [no] at h
  · by_cases allowed : (ordinaryOK p && choicesOK p) = true
    · cases narrow : AffineWidthTwo.replace (boundary p) with
      | none => simp [solvePrepared,empty,allowed,narrow] at hit
      | some G =>
        have agree := (AffineWidthTwo.replace_spec _ _).mp narrow
        have width : AffineWidthTwo.Narrow G := agree.1 ▸ AffineWidthTwo.consequences_narrow _
        have caps := Bool.and_eq_true_iff.mp allowed
        have old : ∀ c ∈ p.1.2, c.length ≤ 2 := fun c hc => decide_eq_true_eq.mp (List.all_eq_true.mp caps.1 c hc)
        have two : ∀ ts ∈ p.2, ts.length ≤ 2 := fun ts ht => decide_eq_true_eq.mp (List.all_eq_true.mp caps.2 ts ht)
        have result : TwoSAT.solve (compiled p G) = b := by simpa [solvePrepared,empty,allowed,narrow] using hit
        rw [← result,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (compiled_width p G old),compiled_exact p G width two]
        have models : (∃ a, PreparedHolds p G a) ↔ ∃ a, PreparedHolds p (boundary p) a :=
          exists_congr fun a => (agree.2 a).symm.and Iff.rfl
        exact models.trans (boundary_sat s)
    · simp [solvePrepared,empty,allowed] at hit

def finish (s : State) : Option Bool := solvePrepared (prepare s)

def solve (s : State) : Option Bool := finish (Propagation.strengthen s)

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) : b = true ↔ Satisfiable s :=
  (solvePrepared_exact hit).trans (exists_congr (Propagation.strengthen_exact s))

end CanonicalResidual.PhaseJoin.SharedXORFactors.Binary

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.boundary_sat
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.pair_size
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.solve_exact
