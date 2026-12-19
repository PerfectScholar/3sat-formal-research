import ResidualSeedDomainImplicationCover
import ResidualBinaryAutarkyHardnessNative

/-! Minimum clauses modulo the implication relation of one binary formula. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open GuardAnchorOrder (Precedes precedes_trans)
open BranchAgreement (Lit)
open ImplicationCover (Oracle check_model falsifiable falsifiable_exact forces forces_exact)

def code (l : Lit) : Nat := Hardness.flags l.1 l.2

def live (o : Oracle) (l : Lit) : Bool := ProjectedPins.Shared.check o [l]

def better (o : Oracle) (l m : Lit) : Bool :=
  GuardImplicationTable.precedes o l m &&
    (!GuardImplicationTable.precedes o m l || decide (code m < code l))

def minimum (o : Oracle) (r : Clause Nat) : Clause Nat :=
  r.dedup.filter fun l => live o l && !(r.any (better o l))

def Equivalent (f : CNF Nat) (r s : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, f.eval a = true → r.eval a = s.eval a

private def Better (f : CNF Nat) (l m : Lit) : Prop :=
  Precedes f l m ∧ (¬ Precedes f m l ∨ code m < code l)

private theorem better_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (l m : Lit) :
    better (GuardImplicationTable.build f) l m = true ↔ Better f l m := by
  simp only [better,Better,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,decide_eq_true_eq,GuardImplicationTable.precedes_exact width]
  simp only [Ne,GuardImplicationTable.precedes_exact width]

private theorem not_better_self (f : CNF Nat) (l : Lit) : ¬ Better f l l := by
  rintro ⟨self,contrary | short⟩
  · exact contrary self
  · exact Nat.lt_irrefl _ short

private theorem better_trans {f : CNF Nat} {l m n : Lit} (lm : Better f l m) (mn : Better f m n) :
    Better f l n := by
  refine ⟨precedes_trans lm.1 mn.1,?_⟩
  by_cases back : Precedes f n l
  · exact .inr ((mn.2.resolve_left (fun h => h (precedes_trans back lm.1))).trans
      (lm.2.resolve_left (fun h => h (precedes_trans mn.1 back))))
  · exact .inl back

private theorem code_injective : Function.Injective code := by
  intro l m eq
  obtain ⟨name,sign⟩ := Hardness.flags_injective eq
  exact Prod.ext name sign

private theorem finite_end (f : CNF Nat) (rs : Clause Nat) (l : Lit) :
    (∀ m ∈ rs, ¬ Better f l m) ∨ ∃ m ∈ rs, Better f l m ∧ ∀ n ∈ rs, ¬ Better f m n := by
  induction rs generalizing l with
  | nil => exact .inl (by simp)
  | cons r rs ih =>
    by_cases step : Better f l r
    · rcases ih r with blocked | ⟨m,hm,rm,done⟩
      · refine .inr ⟨r,List.mem_cons_self,step,?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | old
        · exact not_better_self f n
        · exact blocked n old
      · refine .inr ⟨m,List.mem_cons_of_mem _ hm,better_trans step rm,?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | old
        · exact fun back => not_better_self f n (better_trans rm back)
        · exact done n old
    · rcases ih l with stopped | ⟨m,hm,lm,done⟩
      · refine .inl fun n hn => ?_
        rcases List.mem_cons.mp hn with rfl | old
        · exact step
        · exact stopped n old
      · refine .inr ⟨m,List.mem_cons_of_mem _ hm,lm,?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | old
        · exact fun back => step (better_trans lm back)
        · exact done n old

private theorem live_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (l : Lit) :
    live (GuardImplicationTable.build f) l = true ↔ ∃ a, f.eval a = true ∧ l.eval a = true := by
  rw [live,check_model width]
  simp [Literal.eval_eq_true_iff]

theorem minimum_sublist (o : Oracle) (r : Clause Nat) : (minimum o r).Sublist r :=
  List.filter_sublist.trans (List.dedup_sublist r)

theorem minimum_nodup (o : Oracle) (r : Clause Nat) : (minimum o r).Nodup :=
  (List.nodup_dedup r).sublist List.filter_sublist

private theorem mem_minimum {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) {r : Clause Nat} {l : Lit} :
    l ∈ minimum (GuardImplicationTable.build f) r ↔
      l ∈ r ∧ (∃ a, f.eval a = true ∧ l.eval a = true) ∧ ∀ m ∈ r, ¬ Better f l m := by
  simp only [minimum,List.mem_filter,List.mem_dedup,Bool.and_eq_true,live_exact width,
    Bool.not_eq_true',Bool.eq_false_iff]
  simp only [Ne,List.any_eq_true,not_exists,not_and,better_exact width]

theorem minimum_covers {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) {r : Clause Nat}
    {l : Lit} (used : l ∈ r) (sat : ∃ a, f.eval a = true ∧ l.eval a = true) :
    ∃ m ∈ minimum (GuardImplicationTable.build f) r, Precedes f l m := by
  rcases finite_end f r l with stop | ⟨m,hm,lm,stop⟩
  · exact ⟨l,(mem_minimum width).mpr ⟨used,sat,stop⟩,fun _ _ h => h⟩
  · obtain ⟨a,model,hl⟩ := sat
    exact ⟨m,(mem_minimum width).mpr ⟨hm,⟨a,model,lm.1 a model hl⟩,stop⟩,lm.1⟩

theorem minimum_equivalent {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (r : Clause Nat) :
    Equivalent f r (minimum (GuardImplicationTable.build f) r) := by
  intro a model
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨l,used,sign⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have atL : l.eval a = true := beq_iff_eq.mpr sign
    obtain ⟨m,inMin,edge⟩ := minimum_covers width used ⟨a,model,atL⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨m,inMin,beq_iff_eq.mp (edge a model atL)⟩
  · intro yes
    obtain ⟨l,used,sign⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(minimum_sublist _ _).subset used,sign⟩

theorem minimum_incomparable {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {r : Clause Nat} {l m : Lit}
    (left : l ∈ minimum (GuardImplicationTable.build f) r)
    (right : m ∈ minimum (GuardImplicationTable.build f) r)
    (edge : Precedes f l m) : l = m := by
  by_contra distinct
  have notStrict := (mem_minimum width).mp left
  have notReverse := (mem_minimum width).mp right
  by_cases back : Precedes f m l
  · rcases lt_or_gt_of_ne (fun eq => distinct (code_injective eq)) with larger | smaller
    · exact notReverse.2.2 l notStrict.1 ⟨back,.inr larger⟩
    · exact notStrict.2.2 m notReverse.1 ⟨edge,.inr smaller⟩
  · exact notStrict.2.2 m notReverse.1 ⟨edge,.inl back⟩

private theorem forces_member {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2)
    {l : Lit} {r : Clause Nat} (active : ∃ a, f.eval a = true ∧ l.eval a = true)
    (openRow : falsifiable (GuardImplicationTable.build f) r = true)
    (entails : ∀ a, f.eval a = true → l.eval a = true → r.eval a = true) :
    ∃ m ∈ r, Precedes f l m := by
  have yes := (forces_exact width ((live_exact width l).mpr active) openRow).mpr
    (fun a model bit => entails a model (beq_iff_eq.mpr bit))
  obtain ⟨m,hm,edge⟩ := List.any_eq_true.mp yes
  exact ⟨m,hm,(GuardImplicationTable.precedes_exact width l m).mp edge⟩

theorem minimum_length {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2) {r s : Clause Nat}
    (openRow : falsifiable (GuardImplicationTable.build f) r = true)
    (same : Equivalent f r s) :
    (minimum (GuardImplicationTable.build f) r).length ≤ s.length := by
  classical
  let mins := minimum (GuardImplicationTable.build f) r
  have openOther : falsifiable (GuardImplicationTable.build f) s = true := by
    obtain ⟨a,model,h⟩ := (falsifiable_exact width r).mp openRow
    exact (falsifiable_exact width s).mpr ⟨a,model,(same a model).symm.trans h⟩
  have toOther (l : Lit) (used : l ∈ mins) : ∃ m ∈ s, Precedes f l m := by
    have info := (mem_minimum width).mp used
    apply forces_member width info.2.1 openOther
    intro a model yes
    exact (same a model).symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,info.1,beq_iff_eq.mp yes⟩)
  let pick (l : Lit) := if h : l ∈ mins then Classical.choose (toOther l h) else (0,false)
  have property {l : Lit} (used : l ∈ mins) : pick l ∈ s ∧ Precedes f l (pick l) := by
    simpa only [pick,dite_eq_left used] using Classical.choose_spec (toOther l used)
  have liftBack {l : Lit} (used : l ∈ mins) : ∃ q ∈ mins, Precedes f (pick l) q := by
    obtain ⟨a,model,yes⟩ := ((mem_minimum width).mp used).2.1
    have realized : (pick l).eval a = true := (property used).2 a model yes
    have active : ∃ a, f.eval a = true ∧ (pick l).eval a = true := ⟨a,model,realized⟩
    obtain ⟨m,inR,edge⟩ := forces_member width active openRow (fun b liveB signed =>
      (same b liveB).trans ((Clause.eval_eq_true_iff ..).mpr ⟨pick l,(property used).1,beq_iff_eq.mp signed⟩))
    obtain ⟨q,inMin,next⟩ := minimum_covers width inR ⟨a,model,edge a model realized⟩
    exact ⟨q,inMin,precedes_trans edge next⟩
  have count := Finset.card_le_card_of_injOn (s := mins.toFinset) (t := s.toFinset) pick
    (fun l hl => List.mem_toFinset.mpr (property (List.mem_toFinset.mp hl)).1) (by
      intro l hl m hm eq
      have left := List.mem_toFinset.mp hl
      have right := List.mem_toFinset.mp hm
      obtain ⟨q,hq,edge⟩ := liftBack left
      exact (minimum_incomparable width left hq (precedes_trans (property left).2 edge)).trans
        (minimum_incomparable width right hq (precedes_trans (property right).2 (eq ▸ edge))).symm)
  rw [show mins.toFinset.card = mins.length from List.toFinset_card_of_nodup (minimum_nodup _ _)] at count
  exact count.trans (List.toFinset_card_le s)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum
