import ResidualNonGrowingPivotPacketBarrier
import ResidualNonGrowingPivotWideModeNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination (ParityCNF encParityCNF parityEval)

set_option maxHeartbeats 1950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair R U
private abbrev P := encPair L L
private abbrev T := encPair L P
private abbrev E := encPair P P
private abbrev G := encList E

private theorem visible_poly : ComputableInPolyTime (fun p : Nat × Lit => visible p.1 p.2)
    (encPair N L) L :=
  (binary_add' (fst N L) (snd N L).fst').prod (snd N L).snd'

private theorem attach_poly : ComputableInPolyTime (fun p : Nat × Indexed => attach p.1 p.2)
    (encPair N I) E := by
  let m := fst N I
  let q := snd N I
  let t := ordered_poly.comp (anchor_poly.comp q.fst')
  let first := visible_poly.comp (m.prod t.fst')
  let second := visible_poly.comp (m.prod t.snd'.fst')
  let third := visible_poly.comp (m.prod t.snd'.snd')
  let aux := (unary_to_binary.comp q.snd').prod (const (encOut := B) true)
  exact (aux.prod first).prod (second.prod third)

theorem plant_poly : ComputableInPolyTime plant C G := by
  let ctx := encPair C N
  let size := unary_to_binary.comp (length_list R)
  have rows := (zipIdx R).comp (fst C N)
  have job := (fst ctx I).snd'.prod (snd ctx I)
  have build := mapWithInput (f := fun (p : CNF Nat × Nat) row => attach p.2 row)
    rows (attach_poly.comp job)
  exact build.comp ((id' (encIn := C)).prod size)

theorem raw_poly : ComputableInPolyTime raw C C := encode_poly.comp plant_poly

theorem recognized_poly : ComputableInPolyTime recognized C B :=
  covered_poly.comp ((encode_poly.comp extract_poly).prod id')

def Language : Set (CNF Nat) :=
  {f | f.IsExactThreeDistinct ∧ recognized f = true ∧ f.Satisfiable}

def reduce (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then raw f else [[]]

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite raw_poly (const [[]])

theorem reduce_exact (f : CNF Nat) : f ∈ NAEEUThreeSAT ↔ reduce f ∈ Language := by
  change f.IsExactThreeDistinct ∧ f.NAESatisfiable ↔
    (reduce f).IsExactThreeDistinct ∧ recognized (reduce f) = true ∧ (reduce f).Satisfiable
  by_cases yes : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp yes
    simp [reduce,yes,shape,raw_shape f shape,raw_recognized f shape,raw_sat f shape]
  · have no : ¬ f.IsExactThreeDistinct := fun shape => yes ((EUThreeSAT.syntaxCheck_iff f).mpr shape)
    have unsat : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by
      rintro ⟨_,bad⟩
      exact Bool.noConfusion bad
    simp [reduce,yes,no,unsat]

theorem reduction : PolyTimeReducible C C NAEEUThreeSAT Language :=
  ⟨reduce,reduce_poly,reduce_exact⟩

theorem language_npComplete : NPComplete C Language := by
  have check := bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck recognized_poly
  have verify (f : CNF Nat) :
      f ∈ Language ↔ (EUThreeSAT.syntaxCheck f && recognized f) = true ∧ f ∈ SAT := by
    simp [Language,SAT,EUThreeSAT.syntaxCheck_iff,and_assoc]
  exact ⟨mem_NP_of_guard check SAT.mem_NP verify,NAEEUThreeSAT_npHard.trans reduction⟩

/-- The output of the actual #1632 packet detector and interface compiler. -/
def residual (f : CNF Nat) : ParityCNF :=
  Interfaces.Wide.joined (Interfaces.interfaces (extract f))

theorem residual_poly : ComputableInPolyTime residual C encParityCNF :=
  Interfaces.Wide.joined_poly.comp (Interfaces.interfaces_poly.comp extract_poly)

theorem residual_exact (f : CNF Nat) (h : recognized f = true) :
    (∃ a : Nat → Bool, parityEval (residual f) a = true) ↔ f.Satisfiable := by
  rw [residual,Interfaces.Wide.joined_exact]
  exact ⟨fun ⟨a,mod⟩ => ⟨a,covered_exact h mod⟩,fun ⟨a,mod⟩ => ⟨a,extract_sound f mod⟩⟩

def send (f : CNF Nat) : ParityCNF :=
  if EUThreeSAT.syntaxCheck f then residual (raw f) else [[]]

theorem send_poly : ComputableInPolyTime send C encParityCNF :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite (residual_poly.comp raw_poly) (const [[]])

def ResidualSAT : Set ParityCNF := {p | ∃ a : Nat → Bool, parityEval p a = true}

theorem send_exact (f : CNF Nat) : f ∈ NAEEUThreeSAT ↔ send f ∈ ResidualSAT := by
  change f.IsExactThreeDistinct ∧ f.NAESatisfiable ↔
    ∃ a : Nat → Bool, parityEval (send f) a = true
  by_cases yes : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp yes
    rw [send,ite_eq_left yes,residual_exact _ (raw_recognized f shape),raw_sat f shape]
    exact (and_iff_right shape)
  · have no : ¬ f.IsExactThreeDistinct := fun shape => yes ((EUThreeSAT.syntaxCheck_iff f).mpr shape)
    simp [send,yes,no,parityEval]

theorem residual_npHard : NPHard encParityCNF ResidualSAT :=
  NAEEUThreeSAT_npHard.trans ⟨send,send_poly,send_exact⟩

theorem P_eq_NP_of_recognized_decider (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, f.IsExactThreeDistinct → recognized f = true → (ask f = true ↔ f.Satisfiable))
    {InputType : Type} (enc : InputType ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  let decideSource (f : CNF Nat) := if EUThreeSAT.syntaxCheck f then ask (raw f) else false
  have cost : ComputableInPolyTime decideSource C B :=
    EUThreeSAT.computableInPolyTime_syntaxCheck.ite (native.comp raw_poly) (const false)
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  apply mem_P.mpr
  refine ⟨decideSource,cost,?_⟩
  intro f
  change f.IsExactThreeDistinct ∧ f.NAESatisfiable ↔ decideSource f = true
  by_cases yes : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp yes
    simp [decideSource,yes,shape,correct _ (raw_shape f shape) (raw_recognized f shape),raw_sat f shape]
  · have no : ¬ f.IsExactThreeDistinct := fun shape => yes ((EUThreeSAT.syntaxCheck_iff f).mpr shape)
    simp [decideSource,yes,no]

theorem P_eq_NP_of_compiled_decider (decideResidual : ParityCNF → Bool)
    (native : ComputableInPolyTime decideResidual encParityCNF B)
    (correct : ∀ f, f.IsExactThreeDistinct → recognized f = true →
      (decideResidual (residual f) = true ↔ residual f ∈ ResidualSAT))
    {InputType : Type} (enc : InputType ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  refine P_eq_NP_of_recognized_decider (fun f => decideResidual (residual f))
    (native.comp residual_poly) (fun f shape cover => ?_) enc
  exact (correct f shape cover).trans (residual_exact f cover)

theorem P_eq_NP_of_entry_total
    (total : ∀ f, f.IsExactThreeDistinct → recognized f = true →
      ∃ v : Bool, Interfaces.Wide.attemptCNF f = some v)
    {InputType : Type} (enc : InputType ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  let ask (f : CNF Nat) := (Interfaces.Wide.attemptCNF f).getD false
  have native : ComputableInPolyTime ask C B :=
    optionGetDWithInput Interfaces.Wide.attemptCNF_poly (const false)
  apply P_eq_NP_of_recognized_decider ask native _ enc
  intro f shape recognized
  obtain ⟨v,result⟩ := total f shape recognized
  simpa [ask,result] using Interfaces.Wide.attemptCNF_exact result

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier
