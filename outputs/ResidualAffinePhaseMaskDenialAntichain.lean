import ResidualAffinePhaseMaskCrossingScan

/-! Retain the maximal clause-denial regions under one affine background. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (opposite)
open SharedAffineDenialReplay (Book build survives survives_exact)

def Dominates (F : Equations) (holder subject : Row) : Prop :=
  ∀ a : Assignment, F.Holds a → subject.eval a = false → holder.eval a = false

theorem dominates_refl (F : Equations) (c : Row) : Dominates F c c := fun _ _ h => h

theorem dominates_trans {F : Equations} {a b c : Row}
    (left : Dominates F a b) (right : Dominates F b c) : Dominates F a c :=
  fun m on no => left m on (right m on no)

def Incomparable (F : Equations) (c d : Row) : Prop := ¬ Dominates F c d ∧ ¬ Dominates F d c

def Antichain (F : Equations) (f : CNF Nat) : Prop := f.Pairwise (Incomparable F)

abbrev Marked := Row × SharedAffineDenialReplay.Cut

def mark (b : Book) (c : Row) : Marked := (c,SharedAffineDenialReplay.condition b c)

def Prepared (F : Equations) (c : Marked) : Prop :=
  SharedAffineDenialReplay.Covers F c.1 ∧ c.2 = SharedAffineDenialReplay.condition (build F) c.1

def dominates (p : (Book × SharedAffineDenialReplay.Cut) × Row) : Bool :=
  p.2.all fun l => !survives p.1.1 p.1.2 [opposite l]

theorem dominates_exact {F : Equations} {holder : Row} {subject : Marked}
    (left : SharedAffineDenialReplay.Covers F holder) (right : Prepared F subject) :
    dominates ((build F,subject.2),holder) = true ↔ Dominates F holder subject.1 := by
  have ⟨names,tape⟩ := right
  rw [tape,dominates,List.all_eq_true]
  constructor
  · intro tests a base denied
    apply (AffineClauseVolume.deny_exact ..).mp
    intro e used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    have named : SharedAffineDenialReplay.Covers F [opposite l] := by
      simpa [SharedAffineDenialReplay.Covers,opposite] using left l hl
    by_contra fails
    have absent : Literal.eval a (opposite l) ≠ true := fun yes => fails ((AffineClauseLearning.pin_exact ..).mpr yes)
    have counter : Clause.eval a [opposite l] = false := by
      simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] using Bool.eq_false_iff.mpr absent
    have witness := (survives_exact F names named).mpr ⟨a,base,denied,counter⟩
    have tested := tests l hl
    simp [witness] at tested
  · intro sound l hl
    have named : SharedAffineDenialReplay.Covers F [opposite l] := by
      simpa [SharedAffineDenialReplay.Covers,opposite] using left l hl
    change (!survives (build F) (SharedAffineDenialReplay.condition (build F) subject.1) [opposite l]) = true
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro tested
    obtain ⟨a,base,denied,counter⟩ := (survives_exact F names named).mp tested
    have word := (AffineClauseVolume.deny_exact ..).mpr (sound a base denied)
    have on := (AffineClauseLearning.pin_exact ..).mp (word _ (List.mem_map_of_mem hl))
    have off : Literal.eval a (opposite l) = false := by
      simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] using counter
    exact Bool.false_ne_true (off.symm.trans on)

def insert (b : Book) (kept : List Marked) (c : Marked) : List Marked :=
  if kept.any (fun d => dominates ((b,c.2),d.1)) then kept
  else c :: kept.filter (fun d => !dominates ((b,d.2),c.1))

theorem insert_sublist (b : Book) (kept : List Marked) (c : Marked) : (insert b kept c).Sublist (c::kept) := by
  unfold insert
  split
  · exact (List.Sublist.refl _).cons _
  · exact List.filter_sublist.cons_cons _

theorem insert_covers {F : Equations} {kept : List Marked} {c : Marked} (ready : Prepared F c)
    (old : ∀ d ∈ kept, Prepared F d) (d : Marked) (used : d ∈ c::kept) :
    ∃ e ∈ insert (build F) kept c, Dominates F e.1 d.1 := by
  by_cases dominated : kept.any (fun e => dominates ((build F,c.2),e.1)) = true
  · rw [insert,ite_eq_left dominated]
    rcases List.mem_cons.mp used with same | past
    · subst d
      obtain ⟨e,he,hit⟩ := List.any_eq_true.mp dominated
      exact ⟨e,he,(dominates_exact (old e he).1 ready).mp hit⟩
    · exact ⟨d,past,dominates_refl _ _⟩
  · rw [insert,ite_eq_right dominated]
    rcases List.mem_cons.mp used with same | past
    · subst d
      exact ⟨c,List.mem_cons_self,dominates_refl _ _⟩
    · by_cases cuts : dominates ((build F,d.2),c.1) = true
      · exact ⟨c,List.mem_cons_self,(dominates_exact ready.1 (old d past)).mp cuts⟩
      · exact ⟨d,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨past,by simpa using cuts⟩),dominates_refl _ _⟩

theorem insert_antichain {F : Equations} {kept : List Marked} {c : Marked} (ready : Prepared F c)
    (old : ∀ d ∈ kept, Prepared F d) (anti : kept.Pairwise (fun a d => Incomparable F a.1 d.1)) :
    (insert (build F) kept c).Pairwise (fun a d => Incomparable F a.1 d.1) := by
  by_cases dominated : kept.any (fun e => dominates ((build F,c.2),e.1)) = true
  · simpa [insert,dominated] using anti
  · rw [insert,ite_eq_right dominated,List.pairwise_cons]
    refine ⟨?_,anti.filter _⟩
    intro d kept'
    obtain ⟨listed,uncut⟩ := List.mem_filter.mp kept'
    constructor
    · intro cuts
      have yes := (dominates_exact ready.1 (old d listed)).mpr cuts
      simp [yes] at uncut
    · intro beaten
      exact dominated (List.any_eq_true.mpr ⟨d,listed,(dominates_exact (old d listed).1 ready).mpr beaten⟩)

def reduce (b : Book) : List Marked → List Marked
  | [] => []
  | c::cs => insert b (reduce b cs) c

theorem reduce_sublist (b : Book) (rows : List Marked) : (reduce b rows).Sublist rows := by
  induction rows with
  | nil => exact .slnil
  | cons c cs ih => exact (insert_sublist b _ c).trans (ih.cons_cons c)

theorem reduce_invariant {F : Equations} {rows : List Marked} (ready : ∀ c ∈ rows, Prepared F c) :
    (∀ d ∈ rows, ∃ e ∈ reduce (build F) rows, Dominates F e.1 d.1) ∧
    (reduce (build F) rows).Pairwise (fun c d => Incomparable F c.1 d.1) := by
  induction rows with
  | nil => simp [reduce]
  | cons c cs ih =>
    have first := ready c List.mem_cons_self
    have old (d : Marked) (hd : d ∈ cs) := ready d (List.mem_cons_of_mem _ hd)
    obtain ⟨covered,anti⟩ := ih old
    have kept (d : Marked) (hd : d ∈ reduce (build F) cs) := old d ((reduce_sublist _ _).subset hd)
    refine ⟨?_,insert_antichain first kept anti⟩
    intro d hd
    rcases List.mem_cons.mp hd with same | tail
    · subst d
      exact insert_covers first kept c List.mem_cons_self
    · obtain ⟨r,hr,top⟩ := covered d tail
      obtain ⟨e,he,outer⟩ := insert_covers first kept r (List.mem_cons_of_mem _ hr)
      exact ⟨e,he,dominates_trans outer top⟩

theorem reduce_fixed {F : Equations} {rows : List Marked} (ready : ∀ c ∈ rows, Prepared F c)
    (anti : rows.Pairwise (fun c d => Incomparable F c.1 d.1)) : reduce (build F) rows = rows := by
  induction rows with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp anti
    have first := ready c List.mem_cons_self
    have rest (d : Marked) (hd : d ∈ cs) := ready d (List.mem_cons_of_mem _ hd)
    rw [reduce,ih rest tail,insert]
    have no : ¬ cs.any (fun d => dominates ((build F,c.2),d.1)) = true := by
      intro someRow
      obtain ⟨d,hd,yes⟩ := List.any_eq_true.mp someRow
      exact (head d hd).2 ((dominates_exact (rest d hd).1 first).mp yes)
    rw [ite_eq_right no]
    congr 1
    apply List.filter_eq_self.mpr
    intro d hd
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun yes => (head d hd).1 ((dominates_exact first.1 (rest d hd)).mp yes))

theorem reduce_reverse_fold (b : Book) (rows : List Marked) :
    reduce b rows = rows.reverse.foldl (insert b) [] := by
  induction rows with
  | nil => rfl
  | cons c cs ih => simp [reduce,ih,List.reverse_cons,List.foldl_append]

def contract (q : Query) : Query :=
  let book := build (SeedBinary.extend q)
  (q.1,(reduce book (q.2.map (mark book))).map Prod.fst)

theorem contract_sublist (q : Query) : (contract q).2.Sublist q.2 := by
  let book := build (SeedBinary.extend q)
  have result := (reduce_sublist book (q.2.map (mark book))).map Prod.fst
  simpa [contract,book,List.map_map,Function.comp_def,mark] using result

private theorem extends_dominates (q : Query) (c d : Row) :
    Dominates (SeedBinary.extend q) c d ↔ Dominates q.1 c d :=
  ⟨fun h a on => h a ((SeedBinary.extend_holds ..).mpr on),fun h a on => h a ((SeedBinary.extend_holds ..).mp on)⟩

theorem contract_invariant (q : Query) :
    (∀ c ∈ q.2, ∃ d ∈ (contract q).2, Dominates q.1 d c) ∧ Antichain q.1 (contract q).2 := by
  let F := SeedBinary.extend q
  let rows := q.2.map (mark (build F))
  have ready (r : Marked) (hr : r ∈ rows) : Prepared F r := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact ⟨fun _ hl => SeedBinary.ordinary_named hc hl,rfl⟩
  obtain ⟨covers,anti⟩ := reduce_invariant ready
  refine ⟨?_,?_⟩
  · intro c hc
    obtain ⟨e,he,top⟩ := covers (mark (build F) c) (List.mem_map_of_mem hc)
    exact ⟨e.1,List.mem_map_of_mem he,(extends_dominates ..).mp top⟩
  · change ((reduce (build F) rows).map Prod.fst).Pairwise (Incomparable q.1)
    rw [List.pairwise_map]
    apply anti.imp
    intro c d h
    exact ⟨fun yes => h.1 ((extends_dominates ..).mpr yes),fun yes => h.2 ((extends_dominates ..).mpr yes)⟩

theorem contract_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (contract q) a ↔ AffineUnitPropagation.Holds q a := by
  constructor
  · rintro ⟨base,keep⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    apply Bool.eq_true_of_not_eq_false
    intro no
    obtain ⟨d,hd,above⟩ := (contract_invariant q).1 c hc
    exact Bool.false_ne_true ((above a base no).symm.trans ((CNF.eval_eq_true_iff ..).mp keep d hd))
  · rintro ⟨base,full⟩
    exact ⟨base,(CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp full c ((contract_sublist q).subset hc)⟩

theorem contract_fixed_iff (q : Query) : contract q = q ↔ Antichain q.1 q.2 := by
  constructor
  · intro h
    simpa only [h] using (contract_invariant q).2
  · intro anti
    let F := SeedBinary.extend q
    let rows := q.2.map (mark (build F))
    have ready (r : Marked) (hr : r ∈ rows) : Prepared F r := by
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      exact ⟨fun _ hl => SeedBinary.ordinary_named hc hl,rfl⟩
    have paired : rows.Pairwise (fun c d => Incomparable F c.1 d.1) := by
      rw [show rows = q.2.map (mark (build F)) from rfl,List.pairwise_map]
      apply anti.imp
      intro c d h
      exact ⟨fun yes => h.1 ((extends_dominates ..).mp yes),fun yes => h.2 ((extends_dominates ..).mp yes)⟩
    have same := reduce_fixed ready paired
    change (q.1,(reduce (build F) rows).map Prod.fst) = q
    rw [same]
    simp [rows,List.map_map,Function.comp_def,mark]

theorem contract_idempotent (q : Query) : contract (contract q) = contract q :=
  (contract_fixed_iff (contract q)).mpr (contract_invariant q).2

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain
