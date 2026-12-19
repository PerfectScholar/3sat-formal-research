import ResidualAffineDenialOrbitAffineComparison
import ResidualAffineDenialOrbitCollectiveCoverSolve
import ResidualHornPairLinearFixtures
import ResidualAffineCoverBranchHullAgenda

/-! Linear ternary clause systems expose a barrier to projection from two pinned variables. -/

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open DistinctSupports (support support_mem)
open PeriodQuotient (Good)
open AffineClauseLearning (pin pin_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf (holds_cons)

set_option maxHeartbeats 600000

def coordinateBank (c : Clause Nat) : Table :=
  (c.map (fun l => ⟨[l.1],false⟩),[c.map (fun l => !l.2)])

private theorem bank_good (c : Clause Nat) : Good (coordinateBank c) := by
  simp [coordinateBank,Good]

theorem bank_clear (c : Clause Nat) (a : Assignment) :
    signature (coordinateBank c).1 a ∉ (coordinateBank c).2 ↔ c.eval a = true := by
  have view :
      signature (coordinateBank c).1 a ∈ (coordinateBank c).2 ↔
        ∀ l ∈ c, a l.1 = !l.2 := by
    simp only [coordinateBank,List.mem_singleton,signature,List.map_map,Function.comp_def]
    rw [List.map_inj_left]
    simp [reading]
  rw [← not_iff_not,not_not,view]
  constructor
  · intro all h
    obtain ⟨l,hl,passed⟩ := (Clause.eval_eq_true_iff ..).mp h
    simpa [passed] using all l hl
  · intro no l hl
    apply Bool.eq_not_of_ne
    intro pass
    exact no ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,pass⟩)

private theorem bank_names (c : Clause Nat) : PairEscape.names (coordinateBank c) = c.map Prod.fst := by
  have scan (rs : Clause Nat) (i : Nat) (w : Word) :
      ((rs.map (fun l => (⟨[l.1],false⟩ : AffineRows.Eqn))).zipIdx i).filterMap
          (fun p => PairEscape.candidate [w] p.1 p.2) = rs.map Prod.fst := by
    induction rs generalizing i with
    | nil => rfl
    | cons l rs ih =>
      simp only [List.map_cons,List.zipIdx_cons,List.filterMap_cons]
      have first : PairEscape.candidate [w] (⟨[l.1],false⟩ : AffineRows.Eqn) i = some l.1 := by
        simp [PairEscape.candidate,PairEscape.constant]
      rw [first]
      simp only [ih]
  exact scan c 0 _

private theorem available_set (Q : Equations) (c : Clause Nat) :
    (PairEscape.available Q (coordinateBank c)).toFinset =
      support c \ (XORSAT.labels Q).toFinset := by
  ext v
  simp [PairEscape.available,bank_names,support]

private theorem available_wide {Q : Equations} {c : Clause Nat}
    (width : (support c).card = 3)
    (lose : (support c ∩ (XORSAT.labels Q).toFinset).card ≤ 1) :
    2 ≤ (PairEscape.available Q (coordinateBank c)).length := by
  have count := Finset.card_sdiff_add_card_inter (support c) (XORSAT.labels Q).toFinset
  have distinct : (PairEscape.available Q (coordinateBank c)).Nodup := List.nodup_dedup _
  rw [← available_set, List.toFinset_card_of_nodup distinct,width] at count
  omega

private theorem free_overlap {Q : Equations} {c d : Clause Nat}
    (linear : ((support c) ∩ (support d)).card ≤ 1) :
    (((PairEscape.available Q (coordinateBank c)).toFinset) ∩
      ((PairEscape.available Q (coordinateBank d)).toFinset)).card ≤ 1 := by
  rw [available_set,available_set]
  apply Nat.le_trans (Finset.card_le_card _) linear
  exact Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset

theorem pair_span_of_overlap {f : CNF Nat} {Q : Equations} (linear : HornPair.LinearThree f)
    (allowed : ∀ c ∈ f, Vacuous Q (coordinateBank c) ∨
      (support c ∩ (XORSAT.labels Q).toFinset).card ≤ 1) :
    CoversPairs Q (f.map coordinateBank) := by
  intro t ht u hu R cons
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
  have left : Vacuous Q (coordinateBank c) ∨ 2 ≤ (PairEscape.available Q (coordinateBank c)).length :=
    (allowed c hc).imp_right (available_wide (linear.1 c hc).2)
  have right : Vacuous Q (coordinateBank d) ∨ 2 ≤ (PairEscape.available Q (coordinateBank d)).length :=
    (allowed d hd).imp_right (available_wide (linear.1 d hd).2)
  refine pair_span_of_free_names left right (fun apart x y => ?_) R cons
  exact dedup_union_at_least_three (List.nodup_dedup _) (List.nodup_dedup _)
    (left.resolve_left x) (right.resolve_left y) (free_overlap (linear.2 c hc d hd (fun eq => apart (congrArg _ eq))))

private def flatInput (ts : List Table) : Feedback.Input := (Feedback.bare [],ts)

def coordinateInput (f : CNF Nat) : Feedback.Input := flatInput (f.map coordinateBank)

private def Represents (f : CNF Nat) (ts : List Table) : Prop :=
  ∀ t ∈ ts, ∃ c ∈ f, ∀ a, signature t.1 a ∉ t.2 ↔ c.eval a = true

private theorem coordinate_represents (f : CNF Nat) : Represents f (f.map coordinateBank) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact ⟨r,hr,bank_clear r⟩

private theorem coordinate_good (f : CNF Nat) : ∀ t ∈ f.map coordinateBank, Good t := by
  intro t ht
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
  exact bank_good r

theorem pairs_transfer {f : CNF Nat} {ts : List Table} {Q : Equations}
    (same : Represents f ts) (pairs : CoversPairs Q (f.map coordinateBank)) : CoversPairs Q ts := by
  intro l hl r hr R con
  obtain ⟨c,hc,left⟩ := same l hl
  obtain ⟨d,hd,right⟩ := same r hr
  refine pairs (coordinateBank c) (List.mem_map_of_mem hc) (coordinateBank d) (List.mem_map_of_mem hd) R ?_
  intro a clear
  exact con a ⟨clear.1,(left a).mpr ((bank_clear c a).mp clear.2.1),
    (right a).mpr ((bank_clear d a).mp clear.2.2)⟩

private theorem pins_scope {ps : List (Literal Nat)} {ns : Finset Nat}
    (fit : ∀ l ∈ ps, l.1 ∈ ns) : (XORSAT.labels (ps.map pin)).toFinset ⊆ ns := by
  intro v hv
  obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp (List.mem_toFinset.mp hv)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  have eq : v = l.1 := by simpa [pin] using used
  exact eq.symm ▸ fit l hl

private theorem atMostOne {C : Finset Nat} {x y : Nat}
    (single : ¬ (x ∈ C ∧ y ∈ C)) : (C ∩ {x,y}).card ≤ 1 := by
  by_cases hx : x ∈ C
  · have hy : y ∉ C := fun h => single ⟨hx,h⟩
    have sub : C ∩ {x,y} ⊆ {x} := by
      intro v hv
      obtain ⟨inC,other⟩ := Finset.mem_inter.mp hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at other ⊢
      rcases other with rfl | rfl
      · rfl
      · exact False.elim (hy inC)
    simpa using Finset.card_le_card sub
  · have sub : C ∩ {x,y} ⊆ {y} := by
      intro v hv
      obtain ⟨inC,other⟩ := Finset.mem_inter.mp hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at other ⊢
      rcases other with rfl | rfl
      · exact False.elim (hx inC)
      · rfl
    simpa using Finset.card_le_card sub

private theorem unpinnedThird {f : CNF Nat} (shape : HornPair.LinearThree f)
    {d : Clause Nat} (hd : d ∈ f) {x y : Nat} :
    ∃ l ∈ d, l.1 ≠ x ∧ l.1 ≠ y := by
  classical
  by_contra absent
  have sub : support d ⊆ {x,y} := by
    intro z hz
    obtain ⟨l,inD,rfl⟩ := support_mem.mp hz
    by_cases hx : l.1 = x
    · simp [hx]
    · by_cases hy : l.1 = y
      · simp [hy]
      · exact False.elim (absent ⟨l,inD,hx,hy⟩)
  have bound := (Finset.card_le_card sub).trans (DistinctSupports.card_pair x y)
  rw [(shape.1 d hd).2] at bound
  omega

private theorem linear_branches_open (f : CNF Nat) (shape : HornPair.LinearThree f) {ts : List Table}
    (rep : Represents f ts) (good : ∀ t ∈ ts, Good t) {x y : Nat} (apart : x ≠ y) (b c : Bool) :
    PairClosure.refutes (PairClosure.pinPair (flatInput ts) x y b c) = false := by
  let p := PairClosure.pinPair (flatInput ts) x y b c
  let ps : List (Literal Nat) := [(x,b),(y,c)]
  have board : (Feedback.origin p).1 = ps.map pin := by
    simp [p,ps,flatInput,PairClosure.pinPair,Feedback.origin]
  by_cases chosen : ∃ d ∈ f, x ∈ support d ∧ y ∈ support d
  · obtain ⟨d,hd,both⟩ := chosen
    obtain ⟨l,hl,toX,toY⟩ := unpinnedThird shape hd (x := x) (y := y)
    let Q : Equations := (l :: ps).map pin
    have within : (XORSAT.labels Q).toFinset ⊆ support d := by
      apply pins_scope
      intro k hk
      simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with same | rfl | rfl
      · rw [same]
        exact support_mem.mpr ⟨l,hl,rfl⟩
      · exact both.1
      · exact both.2
    have live : XORSAT.Satisfiable Q := by
      let a : Assignment := fun v => if v = x then b else if v = y then c else l.2
      refine ⟨a,?_⟩
      simp only [Q,ps,List.map_cons,List.map_nil,AffineSystem.Holds,List.mem_cons,List.not_mem_nil,or_false]
      intro e he
      rcases he with rfl | rfl | rfl
      · exact (pin_exact ..).mpr ((Literal.eval_eq_true_iff ..).mpr (by simp [a,toX,toY]))
      · exact (pin_exact ..).mpr ((Literal.eval_eq_true_iff ..).mpr (by simp [a]))
      · exact (pin_exact ..).mpr ((Literal.eval_eq_true_iff ..).mpr (by simp [a,Ne.symm apart]))
    have allowed : ∀ r ∈ f, Vacuous Q (coordinateBank r) ∨
        (support r ∩ (XORSAT.labels Q).toFinset).card ≤ 1 := by
      intro r hr
      by_cases same : r = d
      · subst r
        apply Or.inl
        intro a fit
        have bit := (Literal.eval_eq_true_iff ..).mp ((pin_exact ..).mp (fit (pin l) List.mem_cons_self))
        exact (bank_clear d a).mpr ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,bit⟩)
      · exact Or.inr ((Finset.card_le_card (Finset.inter_subset_inter (fun _ h => h) within)).trans
          (shape.2 r hr d hd same))
    refine pair_cannot_refute (p := p) live good (pairs_transfer rep (pair_span_of_overlap shape allowed)) ?_
    intro a h
    rw [board]
    exact ((holds_cons ..).mp h).2
  · let Q : Equations := ps.map pin
    have within : (XORSAT.labels Q).toFinset ⊆ ({x,y} : Finset Nat) := by
      apply pins_scope
      intro l hl
      simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> simp
    have live : XORSAT.Satisfiable Q := by
      let a : Assignment := fun v => if v = x then b else c
      refine ⟨a,?_⟩
      simp only [Q,ps,List.map_cons,List.map_nil,AffineSystem.Holds,List.mem_cons,List.not_mem_nil,or_false]
      intro e he
      rcases he with rfl | rfl
      · exact (pin_exact ..).mpr ((Literal.eval_eq_true_iff ..).mpr (by simp [a]))
      · exact (pin_exact ..).mpr ((Literal.eval_eq_true_iff ..).mpr (by simp [a,Ne.symm apart]))
    have allowed : ∀ r ∈ f, Vacuous Q (coordinateBank r) ∨
        (support r ∩ (XORSAT.labels Q).toFinset).card ≤ 1 := by
      intro r hr
      exact Or.inr ((Finset.card_le_card (Finset.inter_subset_inter (fun _ h => h) within)).trans
        (atMostOne (fun both => chosen ⟨r,hr,both⟩)))
    refine pair_cannot_refute (p := p) live good (pairs_transfer rep (pair_span_of_overlap shape allowed)) ?_
    intro a h
    rw [board]
    exact h

open PairClosure

private theorem linear_tables_learn_no_clause (f : CNF Nat) (shape : HornPair.LinearThree f)
    {ts : List Table} (rep : Represents f ts) (good : ∀ t ∈ ts, Good t) :
    Projection.learned (flatInput ts) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨⟨x,y⟩,scope,hit⟩ := List.mem_flatMap.mp hd
  obtain ⟨⟨b,c⟩,_,emit⟩ := List.mem_filterMap.mp hit
  have lt := (Projection.mem_orderedPairs.mp scope).2.2
  have quiet : Projection.probe (flatInput ts) (x,y) (b,c) = false :=
    linear_branches_open f shape rep good (Nat.ne_of_lt lt) b c
  simp [Projection.emit,quiet] at emit

theorem linear_learns_no_clause (f : CNF Nat) (shape : HornPair.LinearThree f) :
    Projection.learned (coordinateInput f) = [] :=
  linear_tables_learn_no_clause f shape (coordinate_represents f) (coordinate_good f)

attribute [local irreducible] Projection.scan Projection.FeedbackLoop.refineWith in
private theorem linear_tables_feedback_open (f : CNF Nat) (shape : HornPair.LinearThree f)
    {ts : List Table} (rep : Represents f ts) (good : ∀ t ∈ ts, Good t) :
    Projection.FeedbackLoop.rejects (flatInput ts) = false := by
  have rows := linear_tables_learn_no_clause f shape rep good
  have quiet : (Projection.scan (flatInput ts)).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have no := (Projection.rejects_exact (p := flatInput ts)).mp hit
    rw [rows] at no
    exact no ⟨fun _ => false,by simp [CNF.eval_nil]⟩
  have none := Projection.scan_open_rows quiet
  simp [Projection.FeedbackLoop.rejects,Projection.FeedbackLoop.finish,quiet,none,rows]

theorem linear_feedback_open (f : CNF Nat) (shape : HornPair.LinearThree f) :
    Projection.FeedbackLoop.rejects (coordinateInput f) = false :=
  linear_tables_feedback_open f shape (coordinate_represents f) (coordinate_good f)

theorem coordinateSat (f : CNF Nat) : Survives (coordinateInput f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,_,safe⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (bank_clear r a).mp (safe (coordinateBank r) (List.mem_map_of_mem hr))⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_,?_⟩
    · simp [coordinateInput,flatInput,PairHull.bare_conditioned,AffineSystem.Holds]
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      exact (bank_clear r a).mpr ((CNF.eval_eq_true_iff ..).mp ha r hr)

private theorem linear_tables_root_open (f : CNF Nat) (shape : HornPair.LinearThree f)
    {ts : List Table} (rep : Represents f ts) (good : ∀ t ∈ ts, Good t) :
    PairClosure.refutes (flatInput ts) = false := by
  have cover : CoversPairs [] (f.map coordinateBank) := by
    refine pair_span_of_overlap shape (fun r hr => Or.inr ?_)
    have empty : XORSAT.labels ([] : Equations) = [] := by decide
    simp [empty]
  exact pair_cannot_refute (p := flatInput ts) (Q := [])
    ⟨fun _ => false,by simp [AffineSystem.Holds]⟩ good (pairs_transfer rep cover)
    (by simp [flatInput,Feedback.origin,AffineSystem.Holds])

attribute [local irreducible] PairClosure.run Projection.FeedbackLoop.rejects in
private theorem linear_tables_unsat_unresolved (f : CNF Nat) (shape : HornPair.LinearThree f)
    {ts : List Table} (rep : Represents f ts) (good : ∀ t ∈ ts, Good t)
    (unsat : ¬ Survives (flatInput ts)) : CollectiveCover.closureVerdict (flatInput ts) = none := by
  have no := linear_tables_root_open f shape rep good
  have root : PairClosure.run (flatInput ts) = none := by
    cases hit : PairClosure.run (flatInput ts) with
    | none => rfl
    | some b =>
      cases b
      · simp [PairClosure.refutes,hit] at no
      · exact False.elim (unsat ((PairClosure.run_exact good hit).mp rfl))
  simp [CollectiveCover.closureVerdict,root,linear_tables_feedback_open f shape rep good]

theorem linear_unsat_unresolved (f : CNF Nat) (shape : HornPair.LinearThree f) (unsat : ¬ f.Satisfiable) :
    CollectiveCover.closureVerdict (coordinateInput f) = none :=
  linear_tables_unsat_unresolved f shape (coordinate_represents f) (coordinate_good f) (unsat ∘ (coordinateSat f).mp)

theorem verified_linear_control :
    ¬ HornPair.exampleUnsat.Satisfiable ∧
      CollectiveCover.closureVerdict (coordinateInput HornPair.exampleUnsat) = none :=
  ⟨HornPair.example_unsat,linear_unsat_unresolved _ HornPair.example_linear HornPair.example_unsat⟩

#print axioms linear_learns_no_clause
#print axioms linear_feedback_open
#print axioms linear_unsat_unresolved
#print axioms verified_linear_control

open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.AffinePrivateDenialPair
open AffineClauseVolume (deny deny_exact opposite)

private theorem directions_deny (c : Clause Nat) (a : Assignment) :
    (Parallels.directions (deny c)).Holds a ↔ ∀ v ∈ support c, a v = false := by
  have lift :
      (Parallels.directions (deny c)).Holds a ↔ ∀ l ∈ c, a l.1 = false := by
    simp only [Parallels.directions,deny,List.map_map,Function.comp_def,AffineSystem.Holds,List.forall_mem_map]
    simp [Parallels.zeroRow,pin,opposite,AffineEquation.Holds]
  rw [lift]
  constructor
  · intro all v hv
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    exact all l hl
  · intro all l hl
    exact all l.1 (support_mem.mpr ⟨l,hl,rfl⟩)

private theorem parallel_denials_same_support {c d : Clause Nat}
    (parallel : Parallels.parallel (deny c) (deny d) = true) : support c = support d := by
  classical
  have same := (Parallels.parallel_exact ..).mp parallel
  have contained (p q : Clause Nat) (transfers : ∀ a,
      (Parallels.directions (deny p)).Holds a → (Parallels.directions (deny q)).Holds a) :
      support q ⊆ support p := by
    intro v hq
    by_contra missing
    let a : Assignment := fun w => decide (w = v)
    have h : (Parallels.directions (deny p)).Holds a :=
      (directions_deny p a).mpr (fun w hw => by
        have away : w ≠ v := fun eq => missing (eq ▸ hw)
        simp [a,away])
    have endBit := (directions_deny q a).mp (transfers a h) v hq
    simp [a] at endBit
  exact Finset.Subset.antisymm
    (contained d c (fun a => (same a).mpr)) (contained c d (fun a => (same a).mp))

def rawQuery (f : CNF Nat) : AffineCoverLeaf.Query :=
  BranchHullExit.encode (f,[])

theorem raw_bank_matches_pivot {f : CNF Nat} (shape : HornPair.LinearThree f) {c : Clause Nat}
    (hc : c ∈ f) (hd : deny c ∈ Cells.liveDenials (rawQuery f)) {t : Table}
    (compiled : Cells.compile (OrderedOverlap.group (rawQuery f) (Cells.liveDenials (rawQuery f)) (deny c)) = some t) :
    ∀ a, signature t.1 a ∉ t.2 ↔ c.eval a = true := by
  obtain ⟨key,words⟩ := t
  intro a
  let q := rawQuery f
  have group : ∀ D ∈ (OrderedOverlap.group q (Cells.liveDenials q) (deny c)).2, D = deny c := by
    intro D hD
    obtain ⟨hLive,hDir⟩ := List.mem_filter.mp hD
    have inRaw : D ∈ f.map deny := by
      simpa [q,rawQuery,BranchHullExit.encode] using (Cells.live_mem.mp hLive).1
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inRaw
    have parallel : Parallels.parallel (deny c) (deny r) = true := by
      simpa [q,rawQuery,BranchHullExit.encode] using hDir
    have supports := parallel_denials_same_support parallel
    have eq : c = r := by
      by_contra diff
      have bound := shape.2 c hc r hr diff
      rw [← supports,Finset.inter_self,(shape.1 c hc).2] at bound
      omega
    rw [eq]
  have blank : (OrderedOverlap.group q (Cells.liveDenials q) (deny c)).1.Holds a := by
    simp [OrderedOverlap.group,q,rawQuery,BranchHullExit.encode,AffineSystem.Holds]
  have denyEquiv : signature key a ∈ words ↔ (deny c).Holds a := by
    rw [Cells.compile_models compiled blank]
    constructor
    · rintro ⟨D,hD,h⟩
      simpa only [group D hD] using h
    · intro h
      have self : Parallels.parallel (q.1 ++ deny c) (q.1 ++ deny c) = true :=
        (Parallels.parallel_exact ..).mpr fun _ => Iff.rfl
      exact ⟨deny c,List.mem_filter.mpr ⟨hd,self⟩,h⟩
  change (signature key a ∉ words) ↔ _
  rw [denyEquiv,deny_exact]
  cases c.eval a <;> simp

theorem raw_bank_matches (f : CNF Nat) (shape : HornPair.LinearThree f) :
    Represents f (OrderedOverlap.compileBanks (rawQuery f)) := by
  intro t ht
  obtain ⟨d,hd,compiled⟩ := OrderedOverlap.compiled_from.mp ht
  have member : d ∈ f.map deny := by
    simpa [rawQuery,BranchHullExit.encode] using (Cells.live_mem.mp hd).1
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  exact ⟨c,hc,raw_bank_matches_pivot shape hc hd compiled⟩

theorem raw_clause_has_bank {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Clause Nat}
    (hr : r ∈ f) (dead : ∃ a, r.eval a = false) :
    ∃ t ∈ OrderedOverlap.compileBanks (rawQuery f), ∀ a, signature t.1 a ∉ t.2 ↔ r.eval a = true := by
  let q := rawQuery f
  obtain ⟨a,h⟩ := dead
  have live : deny r ∈ Cells.liveDenials q := by
    apply Cells.live_mem.mpr
    refine ⟨?_,⟨a,?_⟩⟩
    · simpa [q,rawQuery,BranchHullExit.encode] using List.mem_map_of_mem (f := deny) hr
    · simpa [q,rawQuery,BranchHullExit.encode] using (deny_exact r a).mpr h
  have comp : ∃ t, Cells.compile (OrderedOverlap.group q (Cells.liveDenials q) (deny r)) = some t := by
    apply TwoKernels.compile_uniform
    intro u hu v hv
    exact TwoKernels.sameKernel_trans
      (TwoKernels.sameKernel_symm (List.mem_filter.mp (Cells.live_mem.mp hu).1).2)
      (List.mem_filter.mp (Cells.live_mem.mp hv).1).2
  obtain ⟨t,ht⟩ := comp
  exact ⟨t,OrderedOverlap.compiled_from.mpr ⟨deny r,live,ht⟩,raw_bank_matches_pivot shape hr live ht⟩

theorem raw_bank_good (f : CNF Nat) : ∀ t ∈ OrderedOverlap.compileBanks (rawQuery f), Good t := by
  intro t ht
  obtain ⟨_,_,compiled⟩ := OrderedOverlap.compiled_from.mp ht
  obtain ⟨distinct,_,width⟩ := Cells.compile_sparse compiled
  exact ⟨distinct,width⟩

theorem linear_raw_learns_no_clause (f : CNF Nat) (shape : HornPair.LinearThree f) :
    Projection.learned (CollectiveCover.closureInput (BranchHullExit.encode (f,[]))) = [] :=
  linear_tables_learn_no_clause f shape (raw_bank_matches f shape) (raw_bank_good f)

theorem linear_raw_unsat_unresolved (f : CNF Nat) (shape : HornPair.LinearThree f) (unsat : ¬ f.Satisfiable) :
    CollectiveCover.closureRun (BranchHullExit.encode (f,[])) = none := by
  refine linear_tables_unsat_unresolved f shape (raw_bank_matches f shape) (raw_bank_good f) ?_
  intro yes
  obtain ⟨a,ha⟩ := (CollectiveCover.closureInput_exact (rawQuery f)).mp yes
  have model := (BranchHullExit.encode_exact (f,[]) a).mp ha
  exact unsat ⟨a,model.1⟩

theorem verified_raw_linear_control :
    ¬ HornPair.exampleUnsat.Satisfiable ∧
      CollectiveCover.closureRun (BranchHullExit.encode (HornPair.exampleUnsat,[])) = none :=
  ⟨HornPair.example_unsat,linear_raw_unsat_unresolved _ HornPair.example_linear HornPair.example_unsat⟩

#print axioms linear_raw_learns_no_clause
#print axioms linear_raw_unsat_unresolved
#print axioms verified_raw_linear_control




end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison
