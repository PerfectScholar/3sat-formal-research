import ResidualContextGroundFixedFactorSeparator

/-! Keep exact boundary facts even if a different packet still needs a solver. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 680000
attribute [local irreducible] side Factor.ground Factor.collect

abbrev Profile := Option Bool × Option Bool

def resultAt (r : Profile) (bit : Bool) : Option Bool := if bit then r.2 else r.1

def ExactProfile (p : Mixed) (v : Nat) (r : Profile) : Prop :=
  ∀ b answer, resultAt r b = some answer → (answer = true ↔ Admits (p,v) b)

def report (rank cap held width : Nat) (v : Nat) (p : Mixed) : Profile :=
  (side rank cap held width v [p] false,side rank cap held width v [p] true)

private theorem singleton_models (v : Nat) (p : Mixed) (bit : Bool) :
    (∀ s ∈ sidePieces v [p] bit,Satisfiable s) ↔ Admits (p,v) bit := by
  have grounded : Satisfiable (Factor.ground (groundPin v bit p)) ↔ Satisfiable (groundPin v bit p) :=
    exists_congr (Factor.ground_exact _)
  rw [← ground_pin_sat]
  simp only [sidePieces,List.forall_mem_flatMap,List.forall_mem_singleton,refinePart,← Factor.pieces_sat,grounded]

theorem singleton_side_exact {p : Mixed} {v rank cap held width : Nat} {bit b : Bool}
    (hit : side rank cap held width v [p] bit = some b) :
    b = true ↔ Admits (p,v) bit := by
  rw [← singleton_models]
  rw [side] at hit
  cases b
  · obtain ⟨s,listed,rejected⟩ := (Factor.collect_false ..).mp hit
    exact iff_of_false (by decide) fun each =>
      Bool.false_ne_true ((Factor.ask_exact rejected).mpr (each s listed))
  · exact iff_of_true rfl fun s hs => (Factor.ask_exact ((Factor.collect_true ..).mp hit s hs)).mp rfl

theorem report_exact (rank cap held width v : Nat) (p : Mixed) :
    ExactProfile p v (report rank cap held width v p) := by
  intro b result hit
  cases b <;> exact singleton_side_exact hit

theorem singleton_side_decides_of_narrow {p : Mixed} {v rank cap held width : Nat} {bit : Bool}
    (affine : AffineWidthTwo.Narrow (groundPin v bit p).1)
    (binary : ProjectedPins.Binary (groundPin v bit p).2) :
    ∃ b, side rank cap held width v [p] bit = some b := by
  let s := Factor.ground (groundPin v bit p)
  have narrowed : AffineWidthTwo.Narrow s.1 := by
    change AffineWidthTwo.Narrow (Factor.ground (groundPin v bit p)).1
    rw [Factor.ground]
    exact Split.rewrite_narrow_of_named fun e he => .inl (affine e he)
  have thin : ProjectedPins.Binary s.2 := by
    change ProjectedPins.Binary (Factor.ground (groundPin v bit p)).2
    rw [Factor.ground]
    exact ContextGround.rewrite_binary binary _
  have settled : ∀ w ∈ sidePieces v [p] bit, ∃ b, Factor.ask rank cap held width w = some b := by
    intro w used
    have inPieces : w ∈ Factor.pieces s := by simpa [sidePieces,refinePart,s] using used
    have sub : w.1 ⊆ s.1 ∧ w.2 ⊆ s.2 := by
      rcases List.mem_cons.mp inPieces with rfl | branch
      · exact ⟨fun _ h => (List.mem_filter.mp h).1,fun _ h => (List.mem_filter.mp h).1⟩
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp branch
        exact ⟨fun _ h => (List.mem_filter.mp h).1,fun _ h => (TwoTerminal.mem_local.mp h).1⟩
    obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp ((Split.narrow_recognizes w).mpr
      ⟨fun e he => narrowed e (sub.1 he),fun r hr => thin r (sub.2 hr)⟩)
    exact ⟨b,by simp only [Factor.ask,found,Option.orElse_some]⟩
  rw [side]
  by_cases no : ∃ w ∈ sidePieces v [p] bit,Factor.ask rank cap held width w = some false
  · exact ⟨false,(Factor.collect_false ..).mpr no⟩
  · refine ⟨true,(Factor.collect_true ..).mpr fun w hw => ?_⟩
    obtain ⟨value,h⟩ := settled w hw
    cases value
    · exact (no ⟨w,hw,h⟩).elim
    · exact h

def forbid (v : Nat) (r : Profile) : CNF Nat :=
  (if r.1 == some false then [[(v,true)]] else []) ++
  (if r.2 == some false then [[(v,false)]] else [])

def complete (r : Profile) : Bool := r.1.isSome && r.2.isSome

def replace (v : Nat) (p : Mixed) (r : Profile) : Mixed :=
  if complete r then ([],forbid v r) else (p.1,p.2 ++ forbid v r)

theorem forbid_exact (v : Nat) (r : Profile) (a : Nat → Bool) :
    (forbid v r).eval a = true ↔ resultAt r (a v) ≠ some false := by
  rcases r with ⟨left,right⟩
  rcases left with _ | (_ | _) <;> rcases right with _ | (_ | _) <;>
    cases h : a v <;> simp [forbid,resultAt,h,Clause.eval_cons,Literal.eval]

theorem replace_keeps_model {p : Mixed} {v : Nat} {r : Profile} (ready : ExactProfile p v r)
    {a : Nat → Bool} (model : p.1.Holds a ∧ p.2.eval a = true) :
    (replace v p r).1.Holds a ∧ (replace v p r).2.eval a = true := by
  have allowed : (forbid v r).eval a = true := (forbid_exact ..).mpr fun rejected =>
    Bool.false_ne_true ((ready _ false rejected).mpr ⟨a,model.1,model.2,rfl⟩)
  unfold replace
  split
  · exact ⟨fun _ h => (List.not_mem_nil h).elim,allowed⟩
  · exact ⟨model.1,by rw [CNF.eval_append,model.2,allowed]; rfl⟩

theorem replace_projects {p : Mixed} {v : Nat} {r : Profile} (ready : ExactProfile p v r) (bit : Bool) :
    Admits (replace v p r,v) bit ↔ Admits (p,v) bit := by
  constructor
  · rintro ⟨a,rows,cnf,pin⟩
    by_cases closed : complete r = true
    · have valid : (forbid v r).eval a = true := by
        simpa only [replace,closed,ite_true] using cnf
      have notFalse := (forbid_exact ..).mp valid
      rw [pin] at notFalse
      have seen : (resultAt r bit).isSome = true := by
        have both := Bool.and_eq_true_iff.mp closed
        cases bit
        · exact both.1
        · exact both.2
      obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp seen
      have yes : b = true := by
        by_contra no
        exact notFalse ((Bool.eq_false_iff.mpr no) ▸ hit)
      exact (ready bit b hit).mp yes
    · have source : p.1.Holds a := by simpa only [replace,ite_eq_right closed] using rows
      have ordinary : (p.2 ++ forbid v r).eval a = true := by
        simpa only [replace,ite_eq_right closed] using cnf
      rw [CNF.eval_append] at ordinary
      exact ⟨a,source,(Bool.and_eq_true_iff.mp ordinary).1,pin⟩
  · rintro ⟨a,board,ordinary,pin⟩
    have ⟨rows,frame⟩ := replace_keeps_model ready ⟨board,ordinary⟩
    exact ⟨a,rows,frame,pin⟩

def rebuild (ps : List Mixed) : Mixed := (ps.flatMap Prod.fst,ps.flatMap Prod.snd)

theorem rebuild_models (ps : List Mixed) (a : Nat → Bool) :
    (rebuild ps).1.Holds a ∧ (rebuild ps).2.eval a = true ↔
      ∀ p ∈ ps,p.1.Holds a ∧ p.2.eval a = true := by
  simp only [rebuild,AffineSystem.Holds,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  exact ⟨fun h p hp => ⟨h.1 p hp,h.2 p hp⟩,fun h => ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩⟩

def replacement (rank cap held width : Nat) (v : Nat) (p : Mixed) : Mixed :=
  replace v p (report rank cap held width v p)

def compressAt (rank cap held width : Nat) (q : Query) : Mixed :=
  rebuild ((packets q).map (replacement rank cap held width q.2))

private theorem packet_model {q : Query} {p : Mixed} (used : p ∈ packets q)
    {a : Nat → Bool} (board : q.1.1.Holds a) (ordinary : q.1.2.eval a = true) :
    p.1.Holds a ∧ p.2.eval a = true := by
  have evals := (CNF.eval_eq_true_iff _ _).mp ordinary
  rcases List.mem_cons.mp used with rfl | other
  · exact ⟨fun e he => board e (List.mem_filter.mp he).1,
      (CNF.eval_eq_true_iff _ _).mpr fun r hr => evals r (List.mem_filter.mp hr).1⟩
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp other
    exact ⟨fun e he => board e (List.mem_filter.mp he).1,
      (CNF.eval_eq_true_iff _ _).mpr fun r hr => evals r (TwoTerminal.mem_local.mp hr).1⟩

theorem compress_admits (rank cap held width : Nat) (q : Query) (bit : Bool) :
    Admits (compressAt rank cap held width q,q.2) bit ↔ Admits q bit := by
  constructor
  · rintro ⟨a,board,ordinary,pin⟩
    apply (packets_exact q bit).mpr
    intro p hp
    apply (ground_pin_sat _ _ _).mpr
    have both := (rebuild_models _ a).mp ⟨board,ordinary⟩ _ (List.mem_map_of_mem hp)
    exact (replace_projects (report_exact rank cap held width q.2 p) bit).mp ⟨a,both.1,both.2,pin⟩
  · rintro ⟨a,board,ordinary,pin⟩
    have all : (compressAt rank cap held width q).1.Holds a ∧
        (compressAt rank cap held width q).2.eval a = true := by
      apply (rebuild_models _ a).mpr
      intro p hp
      obtain ⟨prior,found,rfl⟩ := List.mem_map.mp hp
      exact replace_keeps_model (report_exact rank cap held width q.2 prior) (packet_model found board ordinary)
    exact ⟨a,all.1,all.2,pin⟩

theorem compress_sat (rank cap held width : Nat) (q : Query) :
    Satisfiable (compressAt rank cap held width q) ↔ Satisfiable q.1 := by
  constructor
  · rintro ⟨a,e,f⟩
    obtain ⟨w,rows,cnf,_⟩ := (compress_admits rank cap held width q (a q.2)).mp ⟨a,e,f,rfl⟩
    exact ⟨w,rows,cnf⟩
  · rintro ⟨a,e,f⟩
    obtain ⟨w,rows,cnf,_⟩ := (compress_admits rank cap held width q (a q.2)).mpr ⟨a,e,f,rfl⟩
    exact ⟨w,rows,cnf⟩

def tryAt (rank cap held width : Nat) (q : Query) : Option Bool :=
  Separator.attemptMixed rank cap held width (compressAt rank cap held width q)

theorem try_at_exact {q : Query} {b : Bool} {rank cap held width : Nat}
    (hit : tryAt rank cap held width q = some b) : b = true ↔ Satisfiable q.1 :=
  (Separator.attempt_mixed_exact hit).trans (compress_sat rank cap held width q)

def scan (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (Split.candidates s).findSome? fun v => tryAt rank cap held width (s,v)

theorem scan_exact {s : Mixed} {b : Bool} {rank cap held width : Nat}
    (hit : scan rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨_,_,chosen⟩ := List.exists_of_findSome?_eq_some hit
  exact try_at_exact chosen

theorem scan_from_trial {s : Mixed} {v : Nat} {b : Bool} {rank cap held width : Nat}
    (inPool : v ∈ Split.candidates s) (trial : tryAt rank cap held width (s,v) = some b) :
    scan rank cap held width s = some b := by
  cases h : scan rank cap held width s with
  | none => cases trial.symm.trans (List.findSome?_eq_none_iff.mp h v inPool)
  | some x => exact congrArg some (Bool.eq_iff_iff.mpr ((scan_exact h).trans (try_at_exact trial).symm))

def solveDecoded (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (Separator.attemptMixed rank cap held width s).orElse fun _ => scan rank cap held width s

theorem solve_decoded_exact {s : Mixed} {b : Bool} {rank cap held width : Nat}
    (hit : solveDecoded rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases h : Separator.attemptMixed rank cap held width s with
  | none => exact scan_exact (by simpa only [solveDecoded,h,Option.orElse_none] using hit)
  | some x =>
    have same : x = b := by simpa only [solveDecoded,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ Separator.attempt_mixed_exact h

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (solveDecoded rank cap held width (Raw.decode f)).orElse fun _ => Split.solveCNF rank cap held width f

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} {rank cap held width : Nat}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases h : solveDecoded rank cap held width (Raw.decode f) with
  | none => exact Split.solve_cnf_exact (by simpa only [solveCNF,h,Option.orElse_none] using hit)
  | some x =>
    have same : x = b := by simpa only [solveCNF,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ (solve_decoded_exact h).trans (Raw.decode_sat _)

theorem solve_cnf_retains {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (old : Separator.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  cases h : solveDecoded rank cap held width (Raw.decode f) with
  | some x =>
    have same := Bool.eq_iff_iff.mpr (((solve_decoded_exact h).trans (Raw.decode_sat _)).trans
      (Separator.solve_cnf_exact old).symm)
    simp only [solveCNF,h,Option.orElse_some,same]
  | none =>
    have earlier : Separator.attempt rank cap held width f = none := by
      cases prior : Separator.attempt rank cap held width f with
      | none => rfl
      | some x =>
        change Separator.attemptMixed rank cap held width (Raw.decode f) = some x at prior
        simp only [solveDecoded,prior,Option.orElse_some] at h
        exact h
    have tail : Split.solveCNF rank cap held width f = some b :=
      by simpa only [Separator.solveCNF,earlier,Option.orElse_none] using old
    simp only [solveCNF,h,Option.orElse_none,tail]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback
