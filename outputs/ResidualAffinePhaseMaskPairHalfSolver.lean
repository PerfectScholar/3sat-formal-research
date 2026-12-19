import ResidualAffinePhaseMaskPairHalf
import ResidualRelativeAffineUnion

/-! Compile a pair of irreducible clauses into one equation before retrying
the mask decision. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable deny deny_exact)
open AffineRelativeBasis (holds_append)
open SharedXORFactors

abbrev Pair := Row × Row
abbrev Hit := Pair × Eqn

def term (r : Row) : Row := r.map AffineClauseVolume.opposite

theorem term_exact (r : Row) (a : Assignment) : AffineUnion.TermHolds (term r) a ↔ r.eval a = false := by
  have eq : Propagation.pins (term r) = deny r := by
    simp only [Propagation.pins,term,AffineClauseVolume.deny,List.map_map,Function.comp_def]
  rw [← AffineUnion.term_pins,eq,deny_exact]

private theorem live_term {F : Equations} {r : Row} (live : XORSAT.Satisfiable (deny r ++ F)) :
    ∃ a : Assignment, AffineUnion.WithTerm F (term r) a := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨denied,board⟩ := (holds_append ..).mp ha
  exact ⟨a,board,(term_exact r a).mpr ((deny_exact r a).mp denied)⟩

def eligible (p : Equations × Row) : Bool := (RankOneClosure.inspect p).isNone

def ready (p : Equations × Pair) : Bool :=
  eligible (p.1,p.2.1) && eligible (p.1,p.2.2) && !AffineClauseVolume.compatibleDenials p

theorem ready_exact (F : Equations) (c d : Row) :
    ready (F,(c,d)) = true ↔ RankOneClosure.inspect (F,c) = none ∧
      RankOneClosure.inspect (F,d) = none ∧ ¬ XORSAT.Satisfiable (deny c ++ deny d ++ F) := by
  simp only [ready,eligible,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
    Bool.eq_false_iff,AffineClauseVolume.compatibleDenials]
  constructor
  · rintro ⟨⟨mc,md⟩,off⟩
    exact ⟨mc,md,fun witness => off ((XORSAT.solve_eq_true_iff _).mpr witness)⟩
  · rintro ⟨mc,md,off⟩
    exact ⟨⟨mc,md⟩,fun yes => off ((XORSAT.solve_eq_true_iff _).mp yes)⟩

def build (F : Equations) (c d : Row) : Option Equations := AffineUnion.pair (F,(term c,term d))

def complement (p : Equations × Equations) : Option Eqn :=
  (AffineFrameRankOne.one p).map AffineWidthTwo.negate

def inspect (p : Equations × Pair) : Option Eqn :=
  if ready p then (build p.1 p.2.1 p.2.2).bind fun G => complement (p.1,G) else none

def inspectEligible (p : Equations × Pair) : Option Eqn :=
  if !AffineClauseVolume.compatibleDenials p then
    (build p.1 p.2.1 p.2.2).bind fun G => complement (p.1,G)
  else none

theorem inspect_eligible {F : Equations} {c d : Row}
    (mc : RankOneClosure.inspect (F,c) = none) (md : RankOneClosure.inspect (F,d) = none) :
    inspect (F,(c,d)) = inspectEligible (F,(c,d)) := by
  simp [inspect,inspectEligible,ready,eligible,mc,md]

theorem build_exact {F G : Equations} {c d : Row} (hit : build F c d = some G)
    (mc : RankOneClosure.inspect (F,c) = none) (md : RankOneClosure.inspect (F,d) = none)
    {a : Assignment} (board : F.Holds a) :
    G.Holds a ↔ c.eval a = false ∨ d.eval a = false := by
  have left := live_term (RankOneClosure.inspect_none_rank mc).1
  have right := live_term (RankOneClosure.inspect_none_rank md).1
  rw [← term_exact,← term_exact]
  exact AffineUnion.pair_exact hit left right board

theorem inspect_exact {F : Equations} {c d : Row} {e : Eqn}
    (hit : inspect (F,(c,d)) = some e) {a : Assignment} (board : F.Holds a) :
    e.Holds a ↔ c.eval a = true ∧ d.eval a = true := by
  by_cases good : ready (F,(c,d)) = true
  · obtain ⟨mc,md,_⟩ := (ready_exact F c d).mp good
    cases obtained : build F c d with
    | none => simp [inspect,good,obtained] at hit
    | some G =>
      cases answer : AffineFrameRankOne.one (F,G) with
      | none => simp [inspect,good,obtained,complement,answer] at hit
      | some notE =>
        have equal : AffineWidthTwo.negate notE = e := by
          simpa [inspect,good,obtained,complement,answer] using hit
        rw [← equal,AffineWidthTwo.negate_exact,← (AffineFrameRankOne.one_spec answer).2 a board,
          build_exact obtained mc md board]
        cases c.eval a <;> cases d.eval a <;> decide
  · simp [inspect,good] at hit

theorem inspect_complete {F G : Equations} {c d : Row}
    (mc : RankOneClosure.inspect (F,c) = none) (md : RankOneClosure.inspect (F,d) = none)
    (same : ∀ a : Assignment, F.Holds a → (G.Holds a ↔ c.eval a = true ∧ d.eval a = true)) :
    (inspect (F,(c,d))).isSome = true := by
  obtain ⟨e,_, law,apart⟩ := affine_pair_one mc md same
  have good := (ready_exact F c d).mpr ⟨mc,md,apart⟩
  let flipped := AffineWidthTwo.negate e
  have union (a : Assignment) (ha : F.Holds a) :
      flipped.Holds a ↔ c.eval a = false ∨ d.eval a = false := by
    rw [AffineWidthTwo.negate_exact,law a ha]
    cases c.eval a <;> cases d.eval a <;> decide
  have convertible : (build F c d).isSome = true := AffineUnion.pair_complete
    ⟨[flipped],fun a ha => by
      simp only [AffineSystem.Holds,List.forall_mem_singleton]
      rw [term_exact,term_exact]
      exact union a ha⟩
  obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp convertible
  have rank : AffineFrameRankOne.RelativeRankAtMostOne (F,out) :=
    ⟨flipped,fun a ha => (build_exact found mc md ha).trans (union a ha).symm⟩
  have live : XORSAT.Satisfiable (out ++ F) := by
    obtain ⟨a,ha⟩ := (RankOneClosure.inspect_none_rank mc).1
    obtain ⟨hc,hf⟩ := (holds_append ..).mp ha
    exact ⟨a,(holds_append ..).mpr ⟨(build_exact found mc md hf).mpr
      (Or.inl ((deny_exact c a).mp hc)),hf⟩⟩
  have reduced := AffineFrameRankOne.one_complete live rank
  simp [inspect,good,found,complement,reduced]

theorem inspect_recognizes {F : Equations} {c d : Row}
    (mc : RankOneClosure.inspect (F,c) = none) (md : RankOneClosure.inspect (F,d) = none) :
    (inspect (F,(c,d))).isSome = true ↔ ∃ G : Equations, ∀ a : Assignment,
      F.Holds a → (G.Holds a ↔ c.eval a = true ∧ d.eval a = true) := by
  constructor
  · intro found
    obtain ⟨e,eq⟩ := Option.isSome_iff_exists.mp found
    refine ⟨[e],?_⟩
    intro a board
    simpa only [AffineSystem.Holds,List.forall_mem_singleton] using (inspect_exact eq board)
  · rintro ⟨G,law⟩
    exact inspect_complete mc md law

def pairs (f : CNF Nat) : List Pair := f.flatMap fun c => f.map fun d => (c,d)

def pending (q : Query) : CNF Nat := q.2.filter fun c => eligible (q.1,c)

theorem pending_spec {q : Query} {c : Row} :
    c ∈ pending q ↔ c ∈ q.2 ∧ RankOneClosure.inspect (q.1,c) = none := by
  simp [pending,eligible]

def offer (F : Equations) (p : Pair) : Option Hit := (inspectEligible (F,p)).map (fun e => (p,e))

def offers (q : Query) : List (Option Hit) := (pairs (pending q)).map (offer q.1)

def select (q : Query) : Option Hit := (offers q).findSome? id

theorem select_spec {q : Query} {h : Hit} (found : select q = some h) :
    h.1.1 ∈ q.2 ∧ h.1.2 ∈ q.2 ∧ inspect (q.1,h.1) = some h.2 := by
  obtain ⟨front,value,rest,eq,run,_⟩ := List.findSome?_eq_some_iff.mp found
  have listed : value ∈ offers q := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain rfl := run
  obtain ⟨p,hp,eqOffer⟩ := List.mem_map.mp listed
  obtain ⟨c,hc,derived⟩ := List.mem_flatMap.mp hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp derived
  obtain ⟨hc,mc⟩ := pending_spec.mp hc
  obtain ⟨hd,md⟩ := pending_spec.mp hd
  cases answer : inspectEligible (q.1,(c,d)) with
  | none => simp [offer,answer] at eqOffer
  | some e =>
    have eqHit : ((c,d),e) = h := by simpa [offer,answer] using eqOffer
    subst h
    exact ⟨hc,hd,(inspect_eligible mc md).trans answer⟩

def insert (q : Query) (h : Hit) : Query :=
  (h.2::q.1,q.2.filter fun c => c != h.1.1 && c != h.1.2)

def fuse (q : Query) : Query := (select q).elim q (insert q)

theorem fuse_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (fuse q) a ↔ AffineUnitPropagation.Holds q a := by
  cases found : select q with
  | none => simp [fuse,found]
  | some h =>
    obtain ⟨left,right,law⟩ := select_spec found
    rw [show fuse q = insert q h from by simp [fuse,found]]
    change (AffineSystem.Holds (h.2 :: q.1) a ∧
        CNF.eval a (q.2.filter fun c => c != h.1.1 && c != h.1.2) = true) ↔
      (q.1.Holds a ∧ q.2.eval a = true)
    rw [holds_cons]
    constructor
    · rintro ⟨⟨on,base⟩,rest⟩
      obtain ⟨yesL,yesR⟩ := (inspect_exact law base).mp on
      refine ⟨base,(CNF.eval_eq_true_iff ..).mpr fun c hc => ?_⟩
      by_cases atL : c = h.1.1
      · exact atL.symm ▸ yesL
      by_cases atR : c = h.1.2
      · exact atR.symm ▸ yesR
      exact (CNF.eval_eq_true_iff ..).mp rest c (List.mem_filter.mpr ⟨hc,by simp [atL,atR]⟩)
    · rintro ⟨base,all⟩
      let valid := (CNF.eval_eq_true_iff ..).mp all
      refine ⟨⟨(inspect_exact law base).mpr ⟨valid _ left,valid _ right⟩,base⟩,
        (CNF.eval_eq_true_iff ..).mpr fun c hc => valid c (List.mem_filter.mp hc).1⟩

def solve (q : Query) : Option Bool := RankOneClosure.solve (fuse (RankOneClosure.close q))

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q :=
  (RankOneClosure.solve_exact hit).trans (exists_congr fun a =>
    (fuse_exact (RankOneClosure.close q) a).trans (RankOneClosure.close_exact q a))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i verified
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp verified)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf
