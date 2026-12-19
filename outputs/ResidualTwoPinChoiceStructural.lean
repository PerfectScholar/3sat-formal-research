import ResidualTwoPinChoiceCopiesNative
import ResidualOppositeBinarySeparatedRank

/-! A selector disjunction can be factored using variable scopes and a
common inactive assignment. It does not depend on the numbering of roles
or on a particular internal representation of the three payloads. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.OppositeBinaryBalance.Separated (rowOn glue glue_row_left glue_row_right)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses sameClauses_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 2350000

abbrev Pair := Nat × Nat
abbrev Selectors := Pair × (Pair × Pair)
abbrev Regions := List Nat × (List Nat × List Nat)
abbrev Layout := (CNF Nat × Selectors) × Regions

def pairNames (p : Pair) : List Nat := [p.1,p.2]

def switchesOf (s : Selectors) : CNF Nat :=
  (pairNames s.1).flatMap fun x =>
    (pairNames s.2.1).flatMap fun y =>
      (pairNames s.2.2).map fun z => [(x,true),(y,true),(z,true)]

def enabled (a : Assignment) (p : Pair) : Prop := a p.1 = true ∧ a p.2 = true

theorem switchesOf_exact (s : Selectors) (a : Assignment) :
    (switchesOf s).eval a = true ↔ enabled a s.1 ∨ enabled a s.2.1 ∨ enabled a s.2.2 := by
  have miss (p : Pair) (inactive : ¬ enabled a p) : ∃ x ∈ pairNames p, a x = false := by
    cases first : a p.1
    · exact ⟨p.1,List.mem_cons_self,first⟩
    · have second : a p.2 = false := Bool.eq_false_iff.mpr (fun yes => inactive ⟨first,yes⟩)
      exact ⟨p.2,by simp [pairNames],second⟩
  have yes (p : Pair) (active : enabled a p) (x : Nat) (used : x ∈ pairNames p) : a x = true := by
    rcases (by simpa [pairNames] using used : x = p.1 ∨ x = p.2) with rfl | rfl
    · exact active.1
    · exact active.2
  constructor
  · intro fit
    by_contra missing
    push Not at missing
    obtain ⟨x,hx,bx⟩ := miss s.1 missing.1
    obtain ⟨y,hy,by'⟩ := miss s.2.1 missing.2.1
    obtain ⟨z,hz,bz⟩ := miss s.2.2 missing.2.2
    have row : [(x,true),(y,true),(z,true)] ∈ switchesOf s :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨z,hz,rfl⟩⟩⟩
    have sat := (CNF.eval_eq_true_iff ..).mp fit _ row
    simp [Clause.eval_cons,Literal.eval,bx,by',bz] at sat
  · intro active
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r found
    obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp found
    obtain ⟨y,hy,zs⟩ := List.mem_flatMap.mp ys
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp zs
    rcases active with first | second | third
    · simp [Clause.eval_cons,Literal.eval,yes _ first _ hx]
    · simp [Clause.eval_cons,Literal.eval,yes _ second _ hy]
    · simp [Clause.eval_cons,Literal.eval,yes _ third _ hz]

def inScope (ns : List Nat) (r : Clause Nat) : Bool := r.all (fun l => ns.contains l.1)

theorem inScope_exact (ns : List Nat) (r : Clause Nat) :
    inScope ns r = true ↔ rowOn (fun x => ns.contains x) r := by
  simp only [inScope,List.all_eq_true,rowOn]

def supported (f : CNF Nat) (ns : List Nat) : CNF Nat := f.filter (inScope ns)

def restrictTo (f : CNF Nat) (p : Pair) (ns : List Nat) : CNF Nat :=
  [(p.1,true)] :: [(p.2,true)] :: supported f ns

def subproblems (d : Layout) : Sources :=
  (restrictTo d.1.1 d.1.2.1 d.2.1,restrictTo d.1.1 d.1.2.2.1 d.2.2.1,
    restrictTo d.1.1 d.1.2.2.2 d.2.2.2)

def separated (a b : List Nat) : Bool := !(a.any b.contains)

theorem separated_exact (a b : List Nat) : separated a b = true ↔ ∀ n ∈ a,n ∉ b := by
  rw [separated,Bool.not_eq_true']
  constructor
  · exact fun no n x y =>
      (Bool.eq_false_iff.mp no) (List.any_eq_true.mpr ⟨n,x,List.contains_iff_mem.mpr y⟩)
  · intro disjoint
    apply Bool.eq_false_iff.mpr
    intro any
    obtain ⟨n,x,y⟩ := List.any_eq_true.mp any
    exact disjoint n x (List.contains_iff_mem.mp y)

def covers (d : Layout) : Bool :=
  d.1.1.all fun r => inScope d.2.1 r || (inScope d.2.2.1 r || inScope d.2.2.2 r)

def hasSelectors (p : Pair) (ns : List Nat) : Bool :=
  ns.contains p.1 && ns.contains p.2

def goodLayout (d : Layout) : Bool :=
  covers d && (d.1.1.eval (fun _ => false) &&
    ((hasSelectors d.1.2.1 d.2.1 && (hasSelectors d.1.2.2.1 d.2.2.1 && hasSelectors d.1.2.2.2 d.2.2.2)) &&
      (separated d.2.1 d.2.2.1 && (separated d.2.1 d.2.2.2 && separated d.2.2.1 d.2.2.2))))

private theorem restrictTo_eval (f : CNF Nat) (p : Pair) (ns : List Nat) (a : Assignment) :
    (restrictTo f p ns).eval a = true ↔ enabled a p ∧ (supported f ns).eval a = true := by
  simp [restrictTo,enabled,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.and_eq_true,and_assoc]

private theorem join_payload (f : CNF Nat) (own : List Nat) {a : Assignment}
    (fits : (supported f own).eval a = true) (off : f.eval (fun _ => false) = true)
    (foreign : ∀ r ∈ f, inScope own r = true ∨ ∀ l ∈ r, l.1 ∉ own) :
    f.eval (glue (fun n => own.contains n) a (fun _ => false)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases foreign r used with here | there
  · rw [glue_row_left ((inScope_exact ..).mp here)]
    exact (CNF.eval_eq_true_iff ..).mp fits r (List.mem_filter.mpr ⟨used,here⟩)
  · have away : rowOn (CanonicalResidual.OppositeBinaryBalance.Separated.other (fun n => own.contains n)) r := by
      intro l member
      change (!own.contains l.1) = true
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun h => there l member (List.contains_iff_mem.mp h))
    rw [glue_row_right away]
    exact (CNF.eval_eq_true_iff ..).mp off r used

private theorem fit_on_other {r : Clause Nat} {own other : List Nat}
    (place : inScope other r = true) (disjoint : ∀ n ∈ own,n ∉ other) :
    ∀ l ∈ r,l.1 ∉ own := by
  intro l used occurs
  exact disjoint _ occurs (List.contains_iff_mem.mp ((inScope_exact ..).mp place l used))

private theorem lift_enabled {p : Pair} {own : List Nat} {a : Assignment}
    (on : hasSelectors p own = true) (sat : enabled a p) :
    enabled (glue (fun n => own.contains n) a (fun _ => false)) p := by
  have ⟨x,y⟩ := Bool.and_eq_true_iff.mp on
  exact ⟨by simpa only [glue,x,ite_true] using sat.1,by simpa only [glue,y,ite_true] using sat.2⟩

theorem factor_sat {d : Layout} (valid : goodLayout d = true) :
    (switchesOf d.1.2 ++ d.1.1 : CNF Nat).Satisfiable ↔
      (subproblems d).1.Satisfiable ∨ (subproblems d).2.1.Satisfiable ∨ (subproblems d).2.2.Satisfiable := by
  obtain ⟨⟨f,s⟩,x,y,z⟩ := d
  have part : ∀ r ∈ f, inScope x r = true ∨ inScope y r = true ∨ inScope z r = true := by
    have checked := (Bool.and_eq_true_iff.mp valid).1
    simpa only [covers,List.all_eq_true,Bool.or_eq_true] using checked
  have evidence := (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨off,rest⟩ := Bool.and_eq_true_iff.mp evidence
  obtain ⟨on,disjoint⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨sx,rem⟩ := Bool.and_eq_true_iff.mp on
  obtain ⟨sy,sz⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨dx,drest⟩ := Bool.and_eq_true_iff.mp disjoint
  obtain ⟨dy,dz⟩ := Bool.and_eq_true_iff.mp drest
  have xy := (separated_exact x y).mp dx
  have xz := (separated_exact x z).mp dy
  have yz := (separated_exact y z).mp dz
  change (switchesOf s ++ f : CNF Nat).Satisfiable ↔
    (restrictTo f s.1 x).Satisfiable ∨ (restrictTo f s.2.1 y).Satisfiable ∨ (restrictTo f s.2.2 z).Satisfiable
  constructor
  · rintro ⟨a,fit⟩
    rw [CNF.eval_append,Bool.and_eq_true] at fit
    have local_fit (p : Pair) (ns : List Nat) (enabledHere : enabled a p) : (restrictTo f p ns).Satisfiable :=
      ⟨a,(restrictTo_eval ..).mpr ⟨enabledHere,(CNF.eval_eq_true_iff ..).mpr (fun r used =>
        (CNF.eval_eq_true_iff ..).mp fit.2 r ((List.mem_filter.mp used).1))⟩⟩
    rcases (switchesOf_exact s a).mp fit.1 with i | i | i
    · exact .inl (local_fit _ _ i)
    · exact .inr (.inl (local_fit _ _ i))
    · exact .inr (.inr (local_fit _ _ i))
  · have lifted (p : Pair) (own : List Nat) (active : hasSelectors p own = true)
        (a : Assignment) (fits : (restrictTo f p own).eval a = true)
        (foreign : ∀ r ∈ f, inScope own r = true ∨ ∀ l ∈ r, l.1 ∉ own)
        (whereAt : ∀ a, enabled a p → enabled a s.1 ∨ enabled a s.2.1 ∨ enabled a s.2.2) :
        (switchesOf s ++ f : CNF Nat).Satisfiable := by
      have ⟨on,localFit⟩ := (restrictTo_eval ..).mp fits
      refine ⟨glue (fun n => own.contains n) a (fun _ => false),?_⟩
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨(switchesOf_exact s _).mpr (whereAt _ (lift_enabled active on)),
        join_payload f own localFit off foreign⟩
    rintro (⟨a,fit⟩ | ⟨a,fit⟩ | ⟨a,fit⟩)
    · refine lifted _ _ sx a fit (fun r used => ?_) (fun _ => Or.inl)
      exact (part r used).elim Or.inl (fun h => .inr (h.elim
        (fun on => fit_on_other on xy) (fun on => fit_on_other on xz)))
    · refine lifted _ _ sy a fit (fun r used => ?_) (fun _ on => .inr (.inl on))
      rcases part r used with on | on | on
      · exact .inr (fit_on_other on (fun n p q => xy n q p))
      · exact .inl on
      · exact .inr (fit_on_other on yz)
    · refine lifted _ _ sz a fit (fun r used => ?_) (fun _ on => .inr (.inr on))
      rcases part r used with on | on | on
      · exact .inr (fit_on_other on (fun n p q => xz n q p))
      · exact .inr (fit_on_other on (fun n p q => yz n q p))
      · exact .inl on

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
