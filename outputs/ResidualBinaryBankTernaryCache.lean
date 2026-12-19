import ResidualTernaryPairBinaryConsequences
import ResidualBinaryBankLearnedFrame

/-! Discover witnessed binary clauses once and retain the name of the
eliminated literal along with the two remaining literals. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs

open Cslib.Logic.PL
open BoundedInputResolution (opposite without)
open SemanticSupport.ParityCatalog (clause_eval_perm)
open PairProjection (Input outsideRows touches)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 960000
set_option maxRecDepth 12500

abbrev Evidence := Nat × Clause Nat

def mate (r : Clause Nat) (l : Literal Nat) : Clause Nat := opposite l :: without l r

def hasMate (f : CNF Nat) (r : Clause Nat) (l : Literal Nat) : Bool :=
  f.any fun s => (mate r l).all s.contains

def rowEvidence (f : CNF Nat) (r : Clause Nat) : List Evidence :=
  (r.filter (hasMate f r)).map fun l => (l.1,without l r)

def catalogue (f : CNF Nat) : List Evidence := f.flatMap (rowEvidence f)

def survives (ends : Nat × Nat) (e : Evidence) : Bool :=
  !(e.1 == ends.1 || e.1 == ends.2 || touches ends e.2)

def exterior (es : List Evidence) (ends : Nat × Nat) : CNF Nat :=
  (es.filter (survives ends)).map Prod.snd

private theorem source_perm {r : Clause Nat} (shape : r.IsExactThreeDistinct) {l : Literal Nat}
    (used : l ∈ r) : r.Perm (l :: without l r) := by
  have nodup := shape.2.of_map Prod.fst
  simpa only [without,← nodup.erase_eq_filter l] using List.perm_cons_erase used

private theorem mate_perm_of_subset {r s : Clause Nat} (hr : r.IsExactThreeDistinct)
    (hs : s.IsExactThreeDistinct) {l : Literal Nat} (used : l ∈ r) (sub : mate r l ⊆ s) :
    s.Perm (mate r l) := by
  have unique : (mate r l).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨fun appears => ?_,(without_names hr l).of_map Prod.fst⟩
    exact (without_avoids hr used appears) rfl
  exact ((List.subperm_of_subset unique sub).perm_of_length_le
    (by simp [mate,hs.1,without_size hr used])).symm

theorem evidence_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) {e : Evidence} :
    e ∈ catalogue f ↔ ∃ r ∈ f, ∃ l ∈ r, ∃ s ∈ f, s.Perm (mate r l) ∧ e = (l.1,without l r) := by
  simp only [catalogue,List.mem_flatMap,rowEvidence,List.mem_map,List.mem_filter,
    hasMate,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨r,hr,l,⟨hl,s,hs,sub⟩,rfl⟩
    exact ⟨r,hr,l,hl,s,hs,mate_perm_of_subset (shape r hr) (shape s hs) hl sub,rfl⟩
  · rintro ⟨r,hr,l,hl,s,hs,perm,rfl⟩
    exact ⟨r,hr,l,⟨hl,s,hs,perm.symm.subset⟩,rfl⟩

private theorem touches_perm {p : Nat × Nat} {r s : Clause Nat} (perm : r.Perm s) :
    touches p r = touches p s := perm.any_eq

private theorem survives_iff {r s : Clause Nat} (shape : r.IsExactThreeDistinct) {l : Literal Nat}
    (used : l ∈ r) (mirrors : s.Perm (mate r l)) (p : Nat × Nat) :
    survives p (l.1,without l r) = true ↔ touches p r = false ∧ touches p s = false := by
  rw [touches_perm (source_perm shape used),touches_perm mirrors]
  change (!(l.1 == p.1 || l.1 == p.2 || touches p (without l r))) = true ↔
    ((l.1 == p.1 || l.1 == p.2) || touches p (without l r)) = false ∧
    ((l.1 == p.1 || l.1 == p.2) || touches p (without l r)) = false
  cases h : ((l.1 == p.1 || l.1 == p.2) || touches p (without l r)) <;> decide

theorem exterior_exact {p : Input} (shape : p.1.IsExactThreeDistinct) {q : Clause Nat} :
    q ∈ exterior (catalogue p.1) p.2 ↔
      ∃ r ∈ outsideRows p, ∃ l ∈ r, ∃ s ∈ outsideRows p, s.Perm (mate r l) ∧ q = without l r := by
  constructor
  · intro found
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp found
    obtain ⟨seen,eligible⟩ := List.mem_filter.mp he
    obtain ⟨r,hr,l,hl,s,hs,mirror,rfl⟩ := (evidence_exact shape).mp seen
    have visible := (survives_iff (shape r hr) hl mirror p.2).mp eligible
    exact ⟨r,List.mem_filter.mpr ⟨hr,by simp [visible.1]⟩,l,hl,
      s,List.mem_filter.mpr ⟨hs,by simp [visible.2]⟩,mirror,rfl⟩
  · rintro ⟨r,hr,l,hl,s,hs,mirror,rfl⟩
    obtain ⟨origR,offR⟩ := List.mem_filter.mp hr
    obtain ⟨origS,offS⟩ := List.mem_filter.mp hs
    refine List.mem_map.mpr ⟨(l.1,without l r),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact (evidence_exact shape).mpr ⟨r,origR,l,hl,s,origS,mirror,rfl⟩
    · apply (survives_iff (shape r origR) hl mirror p.2).mpr
      exact ⟨by simpa using offR,by simpa using offS⟩

theorem catalogue_count {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (catalogue f).length ≤ 3 * f.length := by
  have bound (fs : CNF Nat) (all : fs.IsExactThreeDistinct) :
      (fs.flatMap (rowEvidence f)).length ≤ 3 * fs.length := by
    induction fs with
    | nil => simp
    | cons c tail count =>
      have size := List.length_filter_le (hasMate f c) c
      rw [(all c List.mem_cons_self).1] at size
      have past := count (fun s hs => all s (List.mem_cons_of_mem _ hs))
      simp only [List.flatMap_cons,List.length_append,rowEvidence,List.length_map,List.length_cons]
      omega
  exact bound f shape

theorem exterior_count (es : List Evidence) (p : Nat × Nat) : (exterior es p).length ≤ es.length := by
  simpa only [exterior,List.length_map] using List.length_filter_le (survives p) es

private theorem pure_base {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ImplicationCover.base f = [] :=
  List.filter_eq_nil_iff.mpr fun r hr => by simp [(shape r hr).1]

private theorem exterior_shape {p : Input} (shape : p.1.IsExactThreeDistinct) :
    (outsideRows p).IsExactThreeDistinct := fun r hr => shape r (List.mem_filter.mp hr).1

private theorem row_falsifiable {r : Clause Nat} (shape : (r.map Prod.fst).Nodup) :
    ∃ a : Nat → Bool, r.eval a = false := by
  classical
  let a (v : Nat) : Bool := decide ((v,false) ∈ r)
  refine ⟨a,Bool.eq_false_iff.mpr ?_⟩
  intro yes
  obtain ⟨⟨v,b⟩,used,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
  cases b
  · exact (of_decide_eq_false value) used
  · have other : (v,false) ∈ r := of_decide_eq_true value
    have eq := List.inj_on_of_nodup_map shape other used (show (v,false).1 = (v,true).1 from rfl)
    cases eq

private theorem without_mate_perm {s r : Clause Nat} (shape : s.IsExactThreeDistinct)
    {l : Literal Nat} (mirror : s.Perm (mate r l)) :
    (without (opposite l) s).Perm (without l r) := by
  have inside := mirror.mem_iff.mpr (List.mem_cons_self (a := opposite l) (l := without l r))
  exact ((source_perm shape inside).symm.trans mirror).cons_inv

theorem exterior_subframe {p : Input} (shape : p.1.IsExactThreeDistinct) :
    exterior (catalogue p.1) p.2 ⊆ Outside.frame p := by
  intro q used
  obtain ⟨r,hr,l,hl,s,hs,mirror,rfl⟩ := (exterior_exact shape).mp used
  have left := exterior_shape shape r hr
  have right := exterior_shape shape s hs
  apply List.mem_append_right
  apply (TwoClauseConsequences.learned_exact _ _).mpr
  rw [pure_base (exterior_shape shape)]
  have fromCandidate : without l r ∈ TwoClauseConsequences.candidates (outsideRows p) :=
    TwoClauseConsequences.candidates_exact.mpr ⟨(without_size left hl).le,fun v hv =>
      CNF.mem_vars.mpr ⟨r,hr,v.2,(List.mem_filter.mp hv).1⟩⟩
  obtain ⟨a,bad⟩ := row_falsifiable (without_names left l)
  have entail := (pair_entails_short left right (without_size left hl).le ⟨a,bad⟩).mpr
    ⟨l,hl,mirror.mem_iff.mpr List.mem_cons_self,List.Perm.refl _,without_mate_perm right mirror⟩
  exact ⟨fromCandidate,⟨a,rfl,bad⟩,
    r,List.mem_filter.mpr ⟨hr,by simp [left.1]⟩,
    s,List.mem_filter.mpr ⟨hs,by simp [right.1]⟩,fun a good => by
      have both : r.eval a = true ∧ s.eval a = true := by
        simpa [TwoClauseConsequences.full,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using good
      exact entail a both.1 both.2⟩

theorem subframe_covers {p : Input} (shape : p.1.IsExactThreeDistinct) {q : Clause Nat}
    (used : q ∈ Outside.frame p) : ∃ r ∈ exterior (catalogue p.1) p.2, r.Perm q := by
  have noSmall : Outside.small p = [] := pure_base (exterior_shape shape)
  have learned : q ∈ TwoClauseConsequences.learned (outsideRows p) := by
    simpa only [Outside.frame,noSmall,List.nil_append] using used
  obtain ⟨size,bad,r,hr,s,hs,law⟩ := (TwoClauseConsequences.learned_exact _ q).mp learned
  have hR := (List.mem_filter.mp hr).1
  have hS := (List.mem_filter.mp hs).1
  have left := exterior_shape shape r hR
  have right := exterior_shape shape s hS
  have width := (TwoClauseConsequences.candidates_exact.mp size).1
  obtain ⟨a,_,no⟩ := bad
  have entails (a : Nat → Bool) (yesR : r.eval a = true) (yesS : s.eval a = true) : q.eval a = true := by
    apply law
    simp [TwoClauseConsequences.full,pure_base (exterior_shape shape),
      CNF.eval_cons,CNF.eval_nil,yesR,yesS]
  obtain ⟨l,hl,hsign,permL,permR⟩ :=
    (pair_entails_short left right width ⟨a,no⟩).mp entails
  have mirror : s.Perm (mate r l) :=
    (source_perm right hsign).trans ((permR.trans permL.symm).cons (opposite l))
  exact ⟨_,(exterior_exact shape).mpr ⟨r,hR,l,hl,s,hS,mirror,rfl⟩,permL⟩

theorem exterior_eval {p : Input} (shape : p.1.IsExactThreeDistinct) (a : Nat → Bool) :
    (exterior (catalogue p.1) p.2).eval a = (Outside.frame p).eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  refine ⟨fun all q hq => ?_,fun all q hq => all q (exterior_subframe shape hq)⟩
  obtain ⟨r,hr,matchRow⟩ := subframe_covers shape hq
  rw [← clause_eval_perm matchRow]
  exact all r hr

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs
