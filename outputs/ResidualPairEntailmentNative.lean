import ResidualPairEntailment

/-! The explicit witness count is charged in unary. Formula names remain binary. -/
namespace CanonicalResidual.PairEntailment

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CrossingCore (slot)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIndexed := encPair encRow encUnary

@[fun_prop] private theorem tailName_poly : ComputableInPolyTime tailName encNat encNat := by
  unfold tailName
  fun_prop

@[fun_prop] private theorem sourceName_poly : ComputableInPolyTime sourceName encNat encNat := by
  unfold sourceName
  fun_prop

@[fun_prop] private theorem portName_poly : ComputableInPolyTime portName encUnary encNat := by
  have binary : ComputableInPolyTime portName encNat encNat := by unfold portName; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime carry encLit encLit := by
  unfold carry
  fun_prop

@[fun_prop] private theorem slot_poly (j : Nat) :
    ComputableInPolyTime (fun r => slot r j) encRow encLit := by
  unfold slot
  rw [show (fun c : Clause Nat => List.getD c j (0,true)) = (fun c => (c[j]?).getD (0,true)) by
    funext c
    rw [List.getD_eq_getElem?_getD]]
  exact listGetDWithInput id' (const j) (0,true)

private theorem tailRows_poly : ComputableInPolyTime tailRows encUnary encCNF := by
  have nm := tailName_poly.comp unary_to_binary
  have yes := nm.prod (const (encOut := encBool) true)
  have no := nm.prod (const (encOut := encBool) false)
  have one : ComputableInPolyTime visible encUnary encRow :=
    cons' (const (0,true)) (cons' (const (1,true)) (cons' yes (const [])))
  have two : ComputableInPolyTime tailTrue encUnary encRow :=
    cons' (const (4,true)) (cons' yes (const [(8,true)]))
  have three : ComputableInPolyTime tailFalse encUnary encRow :=
    cons' (const (4,false)) (cons' no (const [(9,true)]))
  exact cons' one (cons' two (cons' three (const [])))

theorem tails_poly : ComputableInPolyTime tails encUnary encCNF :=
  flatMapWithInput (encIn := encUnary) (encA := encUnary) (encB := encRow)
    (f := fun _ i => tailRows i) range (tailRows_poly.comp (snd encUnary encUnary))

private theorem gate_poly : ComputableInPolyTime gate encIndexed encCNF := by
  unfold gate front back
  fun_prop

theorem gated_poly : ComputableInPolyTime gated encCNF encCNF :=
  flatMapWithInput (encIn := encCNF) (encA := encIndexed) (encB := encRow)
    (f := fun _ p => gate p) (zipIdx encRow) (gate_poly.comp (snd encCNF encIndexed))

theorem image_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => image p.1 p.2)
    (encPair encUnary encCNF) encCNF :=
  listAppend' (listAppend' (const frame) (tails_poly.comp (fst encUnary encCNF)))
    (gated_poly.comp (snd encUnary encCNF))

def reduce (n : Nat) (f : CNF Nat) : CNF Nat := image n (SupportBlindReduction.reduceThreeSAT f)

set_option maxHeartbeats 650000 in
theorem uniform_reduce_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => reduce p.1 p.2) (encPair encUnary encCNF) encCNF := by
  have input : ComputableInPolyTime (fun p : Nat × CNF Nat => (p.1,SupportBlindReduction.reduceThreeSAT p.2))
      (encPair encUnary encCNF) (encPair encUnary encCNF) :=
    (fst encUnary encCNF).prod (SupportBlindReduction.reduceThreeSAT_poly.comp (snd encUnary encCNF))
  have run := image_poly.comp' input
  exact run.of_enc_eq (fun _ => rfl)

theorem reduce_poly (n : Nat) : ComputableInPolyTime (reduce n) encCNF encCNF := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (n,f)) encCNF (encPair encUnary encCNF) :=
    (const (encIn := encCNF) (encOut := encUnary) n).prod id'
  have run := uniform_reduce_poly.comp' input
  exact run.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 650000 in
theorem growing_poly : ComputableInPolyTime (fun f : CNF Nat => reduce (f.length + 2) f) encCNF encCNF := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f.length+2,f)) encCNF (encPair encUnary encCNF) :=
    (unary_add' (length_list encRow) (const (encIn := encCNF) (encOut := encUnary) 2)).prod id'
  have run := uniform_reduce_poly.comp' input
  exact run.of_enc_eq (fun _ => rfl)

theorem reduce_phase (n : Nat) (f : CNF Nat) (x y : Bool) :
    Extends (reduce n f) x y ↔ x = y ∨ f ∈ ThreeSAT := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have sat : (SupportBlindReduction.reduceThreeSAT f).Satisfiable ↔ f ∈ ThreeSAT :=
    (and_iff_right shape).symm.trans (SupportBlindReduction.reduceThreeSAT_correct f).symm
  exact (phase_iff n _ (fun c hc => (shape.1 c hc).1) x y).trans (or_congr Iff.rfl sat)

theorem reduce_entails (n : Nat) (f : CNF Nat) : Entails (reduce n f) ↔ f ∉ ThreeSAT := by
  constructor
  · intro every sat
    obtain ⟨a,model,x,y⟩ := (reduce_phase n f false true).mpr (Or.inr sat)
    exact Bool.false_ne_true (x.symm.trans ((every a model).trans y))
  · intro no a model
    exact ((reduce_phase n f (a 0) (a 1)).mp ⟨a,model,rfl,rfl⟩).resolve_right no

def counterQuery (f : CNF Nat) : CNF Nat :=
  [(0,true),(1,true)] :: [(0,false),(1,false)] :: f

theorem counterQuery_poly : ComputableInPolyTime counterQuery encCNF encCNF :=
  cons' (const [(0,true),(1,true)]) (cons' (const [(0,false),(1,false)]) id')

private theorem counter_eval (f : CNF Nat) (a : Nat → Bool) :
    (counterQuery f).eval a = true ↔ f.eval a = true ∧ a 0 ≠ a 1 := by
  cases x : a 0 <;> cases y : a 1 <;>
    simp [counterQuery,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]

theorem counterQuery_iff (f : CNF Nat) : (counterQuery f).Satisfiable ↔ ¬ Entails f := by
  classical
  constructor
  · rintro ⟨a,model⟩ all
    obtain ⟨yes,diff⟩ := (counter_eval f a).mp model
    exact diff (all a yes)
  · intro counter
    by_contra none
    apply counter
    intro a sat
    by_contra diff
    exact none ⟨a,(counter_eval f a).mpr ⟨sat,diff⟩⟩

end CanonicalResidual.PairEntailment

#print axioms CanonicalResidual.PairEntailment.reduce_poly
#print axioms CanonicalResidual.PairEntailment.growing_poly
