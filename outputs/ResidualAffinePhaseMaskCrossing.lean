import ResidualAffinePhaseMaskUniformDenialCover
import ResidualAffinePhaseMaskDenialSpan

/-! A single live pair intersection generates the candidates for any tight all-crossing consequence. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Apart Satisfiable deny deny_exact)
open AffineClauseVolume.BoundedOverlap (Pair pairs_all)
open AffineRelativeBasis (holds_append)
open DenialRank (Entails sums sums_represent value_zero)
open PairHalf (holds_cons)

local notation "pairList" => AffineClauseVolume.BoundedOverlap.pairs

def overlapRows (p : Pair) : Equations := deny p.1 ++ deny p.2

def overlaps (q : Query) : List Pair :=
  (pairList q.2).filter (fun p => AffineClauseVolume.compatibleDenials (q.1,p))

theorem overlaps_mem {q : Query} {p : Pair} : p ∈ overlaps q ↔
    p ∈ pairList q.2 ∧ XORSAT.Satisfiable (overlapRows p ++ q.1) := by
  rw [overlaps,List.mem_filter]
  simp only [AffineClauseVolume.compatibleDenials,overlapRows,XORSAT.solve_eq_true_iff]

theorem pair_rows {f : CNF Nat} {p : Pair} (found : p ∈ pairList f) : p.1 ∈ f ∧ p.2 ∈ f := by
  induction f with
  | nil => simp [AffineClauseVolume.BoundedOverlap.pairs,AffineClauseVolume.BoundedOverlap.tails] at found
  | cons c cs ih =>
    rw [AffineClauseVolume.BoundedOverlap.pairs_cons,List.mem_append] at found
    rcases found with near | tail
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp near
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hd⟩
    · exact (ih tail).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem overlaps_nonempty {q : Query} (existsPair : ¬ q.2.Pairwise (Apart q.1)) : overlaps q ≠ [] := by
  intro empty
  apply existsPair
  apply (pairs_all _).mp
  intro p belongs
  apply (AffineClauseVolume.compatible_false _ _ _).mp
  cases value : AffineClauseVolume.compatibleDenials (q.1,p) with
  | false => rfl
  | true =>
    have hit : p ∈ overlaps q := List.mem_filter.mpr ⟨belongs,value⟩
    simp [empty] at hit

def crosses (p : (Equations × Eqn) × Row) : Bool :=
  let G := deny p.2 ++ p.1.1
  XORSAT.solve (p.1.2 :: G) && XORSAT.solve (AffineWidthTwo.negate p.1.2 :: G)

theorem crosses_exact (F : Equations) (e : Eqn) (c : Row) :
    crosses ((F,e),c) = true ↔ Crosses F e c := by
  simp [crosses,Crosses,Bool.and_eq_true,XORSAT.solve_eq_true_iff]

def supports (p : (Equations × Eqn) × Pair) : Bool :=
  AffineWidthTwo.implies (overlapRows p.2 ++ p.1.1,p.1.2)

theorem supports_exact (F : Equations) (e : Eqn) (p : Pair) :
    supports ((F,e),p) = true ↔ Apart (AffineWidthTwo.negate e::F) p.1 p.2 := by
  simp only [supports,AffineWidthTwo.implies_exact,overlapRows,holds_append,deny_exact,Apart,
    holds_cons,AffineWidthTwo.negate_exact]
  constructor
  · rintro h a ⟨missing,base⟩ hc hd
    exact missing (h a ⟨⟨hc,hd⟩,base⟩)
  · rintro h a ⟨⟨hc,hd⟩,base⟩
    by_contra missing
    exact h a ⟨missing,base⟩ hc hd

def obeys (p : (Query × List Pair) × Eqn) : Bool :=
  (p.1.1.2.all fun c => crosses ((p.1.1.1,p.2),c)) &&
    (p.1.2.all fun r => supports ((p.1.1.1,p.2),r))

theorem obeys_exact {q : Query} {e : Eqn} : obeys ((q,overlaps q),e) = true ↔
    (∀ c ∈ q.2, Crosses q.1 e c) ∧ q.2.Pairwise (Apart (AffineWidthTwo.negate e::q.1)) := by
  simp only [obeys,Bool.and_eq_true,List.all_eq_true,crosses_exact,supports_exact,← pairs_all]
  refine and_congr_right' ⟨?_,?_⟩
  · intro on p used
    cases value : AffineClauseVolume.compatibleDenials (q.1,p) with
    | false =>
      have apart := (AffineClauseVolume.compatible_false q.1 p.1 p.2).mp (by simp [value])
      exact fun a board no other => apart a ((holds_cons ..).mp board).2 no other
    | true => exact on p (List.mem_filter.mpr ⟨used,value⟩)
  · intro on p used
    exact on p (List.mem_filter.mp used).1

def candidates (p : Pair) : Equations := sums ((overlapRows p).take 6)

theorem candidates_count (p : Pair) : (candidates p).length ≤ 64 := by
  rw [candidates,DenialRank.sums_count]
  exact Nat.pow_le_pow_right (by decide) (List.length_take_le ..)

def scan (p : Query × List Pair) : Equations :=
  match p.2.head? with
  | none => []
  | some r => (candidates r).filter (fun e => obeys (p,e))

def inspectReady (q : Query) : Equations :=
  if q.2.length == 8 then scan (q,overlaps q) else []

def inspect (q : Query) : Equations :=
  if q.2.all (fun c => Quartet.eligible (q.1,c)) then inspectReady q else []

theorem inspectReady_hit {q : Query} {e : Eqn} (hit : e ∈ inspectReady q) :
    q.2.length = 8 ∧ obeys ((q,overlaps q),e) = true := by
  unfold inspectReady at hit
  split at hit
  · rename_i size
    refine ⟨beq_iff_eq.mp size,?_⟩
    unfold scan at hit
    split at hit
    · simp at hit
    · exact (List.mem_filter.mp hit).2
  · simp at hit

theorem inspectReady_sound {q : Query} {e : Eqn}
    (ready : ∀ c ∈ q.2, Quartet.eligible (q.1,c) = true) (hit : e ∈ inspectReady q) : Entails q.1 q.2 e := by
  obtain ⟨size,test⟩ := inspectReady_hit hit
  obtain ⟨both,apart⟩ := obeys_exact.mp test
  have ranks (c : Row) (hc : c ∈ q.2) := ((Quartet.eligible_exact ..).mp (ready c hc)).2.2
  exact (crossing_cover (r := 3) size ranks both).mpr apart

theorem inspect_sound {q : Query} {e : Eqn} (hit : e ∈ inspect q) : Entails q.1 q.2 e := by
  unfold inspect at hit
  split at hit
  · rename_i ready
    exact inspectReady_sound (List.all_eq_true.mp ready) hit
  · simp at hit

theorem inspectReady_recovers {q : Query} {e : Eqn} (size : q.2.length = 8)
    (ready : ∀ c ∈ q.2, Quartet.eligible (q.1,c) = true) (both : ∀ c ∈ q.2, Crosses q.1 e c)
    (sat : Satisfiable q) (law : Entails q.1 q.2 e) :
    ∃ g ∈ inspectReady q, ∀ a : Assignment, q.1.Holds a → (g.Holds a ↔ e.Holds a) := by
  have ranks (c : Row) (hc : c ∈ q.2) := ((Quartet.eligible_exact ..).mp (ready c hc)).2.2
  have apart := (crossing_cover (r := 3) size ranks both).mp law
  have existsPair := overlaps_nonempty (live_overlap_required (r := 3) size ranks both sat)
  cases table : overlaps q with
  | nil => exact (existsPair table).elim
  | cons p ps =>
    have appears : p ∈ overlaps q := table.symm ▸ List.mem_cons_self
    obtain ⟨listed,live⟩ := overlaps_mem.mp appears
    obtain ⟨first,second⟩ := pair_rows listed
    have implies (a : Assignment) (on : q.1.Holds a) (localRows : (overlapRows p).Holds a) :
        e.Holds a := by
      have supported := (pairs_all _).mpr apart p listed
      by_contra missing
      have ⟨c,d⟩ := (holds_append ..).mp localRows
      exact supported a ((holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr missing,on⟩)
        ((deny_exact ..).mp c) ((deny_exact ..).mp d)
    obtain ⟨g,inSums,reads⟩ := sums_represent live implies
    have eq (a : Assignment) (on : q.1.Holds a) : g.Holds a ↔ e.Holds a := by
      rw [← value_zero,← value_zero,reads a on]
    have fits : (overlapRows p).length ≤ 6 := by
      simp [overlapRows,deny,((Quartet.eligible_exact ..).mp (ready _ first)).1,
        ((Quartet.eligible_exact ..).mp (ready _ second)).1]
    have member : g ∈ candidates p := by simpa [candidates,List.take_of_length_le fits] using inSums
    have agreesOutside (a : Assignment) (on : q.1.Holds a) : (AffineWidthTwo.negate g).Holds a ↔
        (AffineWidthTwo.negate e).Holds a := by simp only [AffineWidthTwo.negate_exact,eq a on]
    have crossG (c : Row) (hc : c ∈ q.2) : Crosses q.1 g c := by
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := both c hc
      obtain ⟨good,A⟩ := (holds_cons ..).mp ha
      obtain ⟨bad,B⟩ := (holds_cons ..).mp hb
      exact ⟨⟨a,(holds_cons ..).mpr ⟨(eq a ((holds_append ..).mp A).2).mpr good,A⟩⟩,
        ⟨b,(holds_cons ..).mpr ⟨(agreesOutside b ((holds_append ..).mp B).2).mpr bad,B⟩⟩⟩
    have lawG : Entails q.1 q.2 g := fun a on yes => (eq a on).mpr (law a on yes)
    have found := obeys_exact.mpr ⟨crossG,(crossing_cover (r := 3) size ranks crossG).mp lawG⟩
    refine ⟨g,?_,eq⟩
    have chosen : g ∈ (candidates p).filter (fun e => obeys ((q,overlaps q),e)) := List.mem_filter.mpr ⟨member,found⟩
    simpa only [inspectReady,size,beq_self_eq_true,ite_true,scan,table,List.head?_cons] using chosen

theorem inspect_recovers {q : Query} {e : Eqn} (size : q.2.length = 8)
    (ready : ∀ c ∈ q.2, Quartet.eligible (q.1,c) = true) (both : ∀ c ∈ q.2, Crosses q.1 e c)
    (sat : Satisfiable q) (law : Entails q.1 q.2 e) :
    ∃ g ∈ inspect q, ∀ a : Assignment, q.1.Holds a → (g.Holds a ↔ e.Holds a) := by
  simpa only [inspect,List.all_eq_true.mpr ready,ite_true] using inspectReady_recovers size ready both sat law

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing
