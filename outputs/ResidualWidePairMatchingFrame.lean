import ResidualWidePairCapacitySeparation
import DistinctSupports

/-! In a binary frame with disjoint variable pairs, assigning two literals
fails only through opposite polarities or the unique two-ended clause
falsified by those assignments. Repeated copies of a clause are harmless. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

open Cslib.Logic.PL DistinctSupports
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 1800000

structure Shape (t : CNF Nat) : Prop where
  endpoints : ∀ r ∈ t, ∃ x y : Lit,r = [x,y] ∧ x.1 ≠ y.1
  separate : ∀ r ∈ t,∀ s ∈ t,r ≠ s → Disjoint (support r) (support s)

def Tracks (a : Nat → Bool) (pins : Clause Nat) : Prop :=
  ∀ l ∈ pins,a l.1 = l.2

def Consistent (pins : Clause Nat) : Prop :=
  ∀ l ∈ pins,∀ r ∈ pins,l.1 = r.1 → l.2 = r.2

def Extends (t : CNF Nat) (pins : Clause Nat) : Prop :=
  ∃ a : Nat → Bool,t.eval a = true ∧ Tracks a pins

theorem extends_of_row_choices {t : CNF Nat} {pins : Clause Nat}
    (separate : ∀ r ∈ t,∀ s ∈ t,r ≠ s → Disjoint (support r) (support s))
    (consistent : Consistent pins)
    (each : ∀ r ∈ t,∃ l ∈ r,∀ p ∈ pins,p.1 = l.1 → p.2 = l.2) :
    Extends t pins := by
  classical
  induction t with
  | nil =>
    let a (v : Nat) : Bool := decide (∃ p ∈ pins,p.1 = v ∧ p.2 = true)
    refine ⟨a,by simp,?_⟩
    intro l atPins
    cases bit : l.2
    · apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨q,hq,key,yes⟩ := of_decide_eq_true on
      exact Bool.false_ne_true (bit.symm.trans ((consistent q hq l atPins key).symm.trans yes))
    · exact decide_eq_true ⟨l,atPins,rfl,bit⟩
  | cons r rest ih =>
    have inject : ∀ s ∈ rest,s ∈ r :: rest := fun s h => List.mem_cons_of_mem r h
    obtain ⟨a,good,held⟩ := ih
      (fun s hs q hq apart => separate s (inject s hs) q (inject q hq) apart)
      (fun s hs => each s (inject s hs))
    by_cases copy : r ∈ rest
    · have rowEval := (CNF.eval_eq_true_iff ..).mp good r copy
      exact ⟨a,by simp [CNF.eval_cons,good,rowEval],held⟩
    · obtain ⟨l,hl,safe⟩ := each r List.mem_cons_self
      let out := Function.update a l.1 l.2
      have head : r.eval out = true :=
        (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [out]⟩
      have tail : CNF.eval out rest = true := by
        rw [CNF.eval_congr (τ := a) ?_,good]
        intro v used
        obtain ⟨row,hrow,b,inRow⟩ := CNF.mem_vars.mp used
        have sh := separate r List.mem_cons_self row (inject row hrow) (fun same => copy (same ▸ hrow))
        have nameR := support_mem.mpr ⟨l,hl,rfl⟩
        have nameS := support_mem.mpr ⟨(v,b),inRow,rfl⟩
        have different : v ≠ l.1 := fun eq => Finset.disjoint_left.mp sh nameR (eq ▸ nameS)
        exact Function.update_of_ne different l.2 a
      refine ⟨out,by simp [CNF.eval_cons,head,tail],?_⟩
      intro p hp
      by_cases same : p.1 = l.1
      · simp [out,same,safe p hp same]
      · simpa [out,Function.update_of_ne same] using held p hp

def JointClause (t : CNF Nat) (a b : Lit) : Prop :=
  a.1 ≠ b.1 ∧ ∃ r ∈ t,a.negate ∈ r ∧ b.negate ∈ r

def Conflict (t : CNF Nat) (a b : Lit) : Prop :=
  a = b.negate ∨ JointClause t a b

theorem opposite_exact (a b : Lit) : a = b.negate ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rcases a with ⟨x,s⟩
  rcases b with ⟨y,t⟩
  cases s <;> cases t <;> simp [Std.Sat.Literal.negate]

theorem conflict_symm {t : CNF Nat} {a b : Lit} : Conflict t a b → Conflict t b a := by
  rintro (same | ⟨apart,r,hr,ha,hb⟩)
  · obtain ⟨key,bit⟩ := (opposite_exact a b).mp same
    exact .inl ((opposite_exact b a).mpr ⟨key.symm,Ne.symm bit⟩)
  · exact .inr ⟨apart.symm,r,hr,hb,ha⟩

theorem conflict_irrefl (t : CNF Nat) (a : Lit) : ¬ Conflict t a a := by
  rintro (op | ⟨apart,_⟩)
  · exact ((opposite_exact a a).mp op).2 rfl
  · exact apart rfl

private theorem fits_one {a b : Lit} (different : a ≠ b.negate) :
    a.1 = b.1 → a.2 = b.2 := by
  intro same
  by_contra apart
  exact different ((opposite_exact a b).mpr ⟨same,apart⟩)

theorem pair_extends_iff {t : CNF Nat} (shape : Shape t) (a b : Lit) :
    Extends t [a,b] ↔ ¬ Conflict t a b := by
  constructor
  · rintro ⟨assign,model,holds⟩ (op | ⟨apart,r,hr,ha,hb⟩)
    · obtain ⟨key,bits⟩ := (opposite_exact a b).mp op
      exact bits ((holds a (by simp)).symm.trans
        ((congrArg assign key).trans (holds b (by simp))))
    · obtain ⟨x,y,rfl,_⟩ := shape.endpoints r hr
      have distinct : a.negate ≠ b.negate := fun eq => apart (show a.negate.1 = b.negate.1 from congrArg Prod.fst eq)
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ hr)
      have off (k : Lit) (used : k ∈ [a,b]) : assign k.negate.1 ≠ k.negate.2 := by
        have original := holds k used
        rcases k with ⟨v,p⟩
        cases p <;> simp_all [Std.Sat.Literal.negate]
      rcases List.mem_pair.mp ha with hx | hy <;> rcases List.mem_pair.mp hb with hxB | hyB
      · exact distinct (hx.trans hxB.symm)
      · rcases List.mem_pair.mp hl with rfl | rfl
        · exact off a (by simp) (hx.symm ▸ yes)
        · exact off b (by simp) (hyB.symm ▸ yes)
      · rcases List.mem_pair.mp hl with rfl | rfl
        · exact off b (by simp) (hxB.symm ▸ yes)
        · exact off a (by simp) (hy.symm ▸ yes)
      · exact distinct (hy.trans hyB.symm)
  · intro possible
    have nonOpp : a ≠ b.negate := fun op => possible (.inl op)
    have consistent : Consistent [a,b] := by
      intro l hl r hr
      rcases List.mem_pair.mp hl with rfl | rfl <;> rcases List.mem_pair.mp hr with rfl | rfl
      · intro _
        rfl
      · exact fits_one nonOpp
      · exact fun eq => (fits_one nonOpp eq.symm).symm
      · intro _
        rfl
    apply extends_of_row_choices shape.separate consistent
    intro row listed
    obtain ⟨x,y,rfl,different⟩ := shape.endpoints row listed
    have candidate (l : Lit) (noA : l ≠ a.negate) (noB : l ≠ b.negate) :
        ∀ p ∈ [a,b], p.1 = l.1 → p.2 = l.2 := by
      intro p used eq
      rcases List.mem_pair.mp used with rfl | rfl
      · exact (fits_one noA eq.symm).symm
      · exact (fits_one noB eq.symm).symm
    by_cases first : x ≠ a.negate ∧ x ≠ b.negate
    · exact ⟨x,by simp,candidate x first.1 first.2⟩
    · by_cases second : y ≠ a.negate ∧ y ≠ b.negate
      · exact ⟨y,by simp,candidate y second.1 second.2⟩
      · have xNo : x = a.negate ∨ x = b.negate := by
          by_contra! possibleX
          exact first possibleX
        have yNo : y = a.negate ∨ y = b.negate := by
          by_contra! possibleY
          exact second possibleY
        rcases xNo with rfl | rfl <;> rcases yNo with rfl | rfl
        · exact (different rfl).elim
        · exact (possible (.inr ⟨different,_,listed,by simp,by simp⟩)).elim
        · exact (possible (.inr ⟨different.symm,_,listed,by simp,by simp⟩)).elim
        · exact (different rfl).elim

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

