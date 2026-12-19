import ResidualAffineParityFeedback
import SupportBlindNative

/-! Put one binary implication in each ordinary component and carry the original constraints in the shared affine board. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

def pack (c j : Nat) (mirror : Bool) : Nat := 8*c + 2*j + mirror.toNat

def selector (k : Nat) : Nat := 3*k + 1

def datum (k : Nat) : Nat := 3*k + 2

def sourceName (v : Nat) : Nat := 3*v

def literalAt (f : CNF Nat) (c j : Nat) : Literal Nat :=
  (f.getD c []).getD j (0,false)

def ordinaryRow (f : CNF Nat) (c j : Nat) (mirror : Bool) : Clause Nat :=
  let k := pack c j mirror
  [(selector k,false),(datum k,(literalAt f c j).2)]

def ordinary (f : CNF Nat) : CNF Nat :=
  (List.range f.length).flatMap fun c => (List.range 3).flatMap fun j =>
    [ordinaryRow f c j false,ordinaryRow f c j true]

def parityRow (c : Nat) : Eqn :=
  ⟨[selector (pack c 0 false),selector (pack c 1 false),selector (pack c 2 false)],true⟩

def links (f : CNF Nat) (c j : Nat) : Equations :=
  let left := pack c j false
  let right := pack c j true
  let original := sourceName (literalAt f c j).1
  [⟨[selector left,selector right],false⟩,⟨[datum left,original],false⟩,⟨[datum right,original],false⟩]

def board (f : CNF Nat) : Equations :=
  (List.range f.length).flatMap fun c => parityRow c :: (List.range 3).flatMap (links f c)

def build (f : CNF Nat) : State := (board f,ordinary f)

def source (f : CNF Nat) : CNF Nat :=
  [(0,true),(0,false),(0,true)] :: SupportBlindReduction.reduceThreeSAT f

def reduce (f : CNF Nat) : State := build (source f)

theorem source_width (f : CNF Nat) : ∀ r ∈ source f, r.length = 3 := by
  intro r used
  rcases List.mem_cons.mp used with rfl | remaining
  · rfl
  · exact ((SupportBlindReduction.reduceThreeSAT_shape f).1 r remaining).1

theorem source_correct (f : CNF Nat) : (source f).Satisfiable ↔ f ∈ ThreeSAT := by
  have sat : (source f).Satisfiable ↔ (SupportBlindReduction.reduceThreeSAT f).Satisfiable := by
    apply exists_congr
    intro a
    cases h : a 0 <;> simp [source,CNF.eval_cons,Clause.eval_cons,Literal.eval,h]
  exact sat.trans ((and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm.trans
    (SupportBlindReduction.reduceThreeSAT_correct f).symm)

theorem ordinary_mem {f : CNF Nat} {r : Clause Nat} :
    r ∈ ordinary f ↔ ∃ c < f.length, ∃ j < 3, ∃ mirror, r = ordinaryRow f c j mirror := by
  simp only [ordinary,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,hc,j,hj,h | h⟩
    · exact ⟨c,hc,j,hj,false,h⟩
    · exact ⟨c,hc,j,hj,true,h⟩
  · rintro ⟨c,hc,j,hj,mirror,h⟩
    cases mirror
    · exact ⟨c,hc,j,hj,.inl h⟩
    · exact ⟨c,hc,j,hj,.inr h⟩

theorem ordinary_binary (f : CNF Nat) : ∀ r ∈ ordinary f, r.length = 2 := by
  intro r used
  obtain ⟨_,_,_,_,_,rfl⟩ := ordinary_mem.mp used
  rfl

theorem row_eval (f : CNF Nat) (a : Nat → Bool) (c j : Nat) (mirror : Bool) :
    (ordinaryRow f c j mirror).eval a = true ↔
      (a (selector (pack c j mirror)) = true → a (datum (pack c j mirror)) = (literalAt f c j).2) := by
  cases h : a (selector (pack c j mirror)) <;> simp [ordinaryRow,Literal.eval,Clause.eval_cons,h]

theorem ordinary_exact (f : CNF Nat) (a : Nat → Bool) :
    (ordinary f).eval a = true ↔ ∀ c < f.length, ∀ j < 3, ∀ mirror,
      a (selector (pack c j mirror)) = true → a (datum (pack c j mirror)) = (literalAt f c j).2 := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all c hc j hj mirror
    exact (row_eval f a c j mirror).mp (all _ (ordinary_mem.mpr ⟨c,hc,j,hj,mirror,rfl⟩))
  · intro fit r used
    obtain ⟨c,hc,j,hj,mirror,rfl⟩ := ordinary_mem.mp used
    exact (row_eval f a c j mirror).mpr (fit c hc j hj mirror)

private theorem equal_row (a : Nat → Bool) (u v : Nat) :
    (AffineEquation.mk [u,v] false).Holds a ↔ a u = a v := by
  change a u + (a v + 0) = false ↔ _
  rw [add_zero]
  cases a u <;> cases a v <;> decide

theorem board_exact (f : CNF Nat) (a : Nat → Bool) :
    (board f).Holds a ↔ ∀ c < f.length, (parityRow c).Holds a ∧ ∀ j < 3,
      a (selector (pack c j false)) = a (selector (pack c j true)) ∧
      a (datum (pack c j false)) = a (sourceName (literalAt f c j).1) ∧
      a (datum (pack c j true)) = a (sourceName (literalAt f c j).1) := by
  simp only [board,AffineSystem.Holds,List.forall_mem_flatMap,List.mem_range,List.forall_mem_cons,
    links,equal_row]
  simp

def values (f : CNF Nat) (x : Nat → Bool) (choose : Nat → Nat) (n : Nat) : Bool :=
  if n % 3 = 0 then x (n / 3)
  else if n % 3 = 1 then (n / 6) % 4 == choose (n / 24)
  else x (literalAt f (n / 24) ((n / 6) % 4)).1

theorem values_source (f : CNF Nat) (x : Nat → Bool) (choose : Nat → Nat) (v : Nat) :
    values f x choose (sourceName v) = x v := by
  unfold values sourceName
  rw [show (3*v) % 3 = 0 by omega,ite_eq_left rfl,show (3*v) / 3 = v by omega]

private theorem pack_div (c j : Nat) (mirror : Bool) (hj : j < 3) (r : Nat) (hr : r < 3) :
    (3 * pack c j mirror + r) / 24 = c ∧ ((3 * pack c j mirror + r) / 6) % 4 = j := by
  cases mirror <;> simp only [pack,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem values_select (f : CNF Nat) (x : Nat → Bool) (choose : Nat → Nat)
    (c j : Nat) (mirror : Bool) (hj : j < 3) :
    values f x choose (selector (pack c j mirror)) = (j == choose c) := by
  have ⟨row,port⟩ := pack_div c j mirror hj 1 (by decide)
  unfold values selector
  rw [show (3 * pack c j mirror + 1) % 3 = 1 by omega,ite_eq_right (by decide),ite_eq_left rfl,row,port]

theorem values_datum (f : CNF Nat) (x : Nat → Bool) (choose : Nat → Nat)
    (c j : Nat) (mirror : Bool) (hj : j < 3) :
    values f x choose (datum (pack c j mirror)) = x (literalAt f c j).1 := by
  have ⟨row,port⟩ := pack_div c j mirror hj 2 (by decide)
  unfold values datum
  rw [show (3 * pack c j mirror + 2) % 3 = 2 by omega,ite_eq_right (by decide),ite_eq_right (by decide),row,port]

theorem values_hold (f : CNF Nat) (x : Nat → Bool) (choose : Nat → Nat)
    (valid : ∀ c < f.length, choose c < 3) : (board f).Holds (values f x choose) := by
  apply (board_exact f _).mpr
  intro c hc
  refine ⟨?_,fun j hj => ?_⟩
  · change values f x choose (selector (pack c 0 false)) +
      (values f x choose (selector (pack c 1 false)) +
        (values f x choose (selector (pack c 2 false)) + 0)) = true
    rw [values_select _ _ _ _ _ _ (by decide),values_select _ _ _ _ _ _ (by decide),
      values_select _ _ _ _ _ _ (by decide)]
    have bound := valid c hc
    interval_cases choose c <;> decide
  · rw [values_select _ _ _ _ _ _ hj,values_select _ _ _ _ _ _ hj,
      values_datum _ _ _ _ _ _ hj,values_datum _ _ _ _ _ _ hj,values_source]
    exact ⟨rfl,rfl,rfl⟩

private theorem source_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (x : Nat → Bool) :
    f.eval x = true ↔ ∀ c < f.length, ∃ j < 3, x (literalAt f c j).1 = (literalAt f c j).2 := by
  rw [CNF.eval_eq_true_iff]
  have which {c : Nat} (hc : c < f.length) : (f.getD c []).length = 3 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hc,Option.getD_some]
    exact width _ (List.getElem_mem hc)
  have row {c : Nat} (hc : c < f.length) :
      (f.getD c []).eval x = true ↔ ∃ j < 3, x (literalAt f c j).1 = (literalAt f c j).2 := by
    change (f.getD c []).any (Literal.eval x) = true ↔ _
    rw [List.any_eq_true]
    have atj {j : Nat} (hj : j < (f.getD c []).length) : literalAt f c j = (f.getD c [])[j] := by
      unfold literalAt
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    constructor
    · rintro ⟨lit,used,passes⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp used
      have bound : j < 3 := by simpa only [which hc] using hj
      refine ⟨j,bound,?_⟩
      simpa [atj hj,Literal.eval] using passes
    · rintro ⟨j,bound,passes⟩
      have hj : j < (f.getD c []).length := by simpa only [which hc] using bound
      refine ⟨(f.getD c [])[j],List.getElem_mem hj,?_⟩
      simpa [atj hj,Literal.eval] using passes
  constructor
  · intro all c hc
    apply (row hc).mp
    apply all
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hc,Option.getD_some]
    exact List.getElem_mem hc
  · intro each r used
    obtain ⟨c,hc,rfl⟩ := List.mem_iff_getElem.mp used
    have model := (row hc).mpr (each c hc)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hc,Option.getD_some] using model

theorem build_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    Satisfiable (build f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,base,fit⟩
    refine ⟨fun v => a (sourceName v),(source_exact width _).mpr ?_⟩
    intro c hc
    obtain ⟨parity,attached⟩ := (board_exact f a).mp base c hc
    have selected : ∃ j < 3, a (selector (pack c j false)) = true := by
      by_contra none
      have all (j : Nat) (hj : j < 3) : a (selector (pack c j false)) = false :=
        Bool.eq_false_iff.mpr (fun yes => none ⟨j,hj,yes⟩)
      change a (selector (pack c 0 false)) +
        (a (selector (pack c 1 false)) + (a (selector (pack c 2 false)) + 0)) = true at parity
      rw [all 0 (by decide),all 1 (by decide),all 2 (by decide)] at parity
      exact Bool.noConfusion parity
    obtain ⟨j,hj,used⟩ := selected
    exact ⟨j,hj,(attached j hj).2.1.symm.trans ((ordinary_exact f a).mp fit c hc j hj false used)⟩
  · rintro ⟨x,model⟩
    have choice : ∀ c : Nat, ∃ j < 3, c < f.length →
        x (literalAt f c j).1 = (literalAt f c j).2 := by
      intro c
      by_cases hc : c < f.length
      · obtain ⟨j,hj,fit⟩ := (source_exact width x).mp model c hc
        exact ⟨j,hj,fun _ => fit⟩
      · exact ⟨0,by decide,fun h => (hc h).elim⟩
    choose pick valid usable using choice
    refine ⟨values f x pick,values_hold f x pick (fun c _ => valid c),(ordinary_exact f _).mpr ?_⟩
    intro c hc j hj mirror selected
    rw [values_select _ _ _ _ _ _ hj,beq_iff_eq] at selected
    rw [values_datum _ _ _ _ _ _ hj,selected]
    exact usable c hc

theorem reduce_exact (f : CNF Nat) : Satisfiable (reduce f) ↔ f ∈ ThreeSAT :=
  (build_exact (source_width f)).trans (source_correct f)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint
