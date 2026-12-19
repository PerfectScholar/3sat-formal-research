import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip

open Cslib.Logic.PL
open Cslib.Complexity (EUThreeSAT)

set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

def mix (x y z : Bool) : Bool := (x || y || z) && (!x || !y || !z)

theorem mix_iff : ∀ x y z : Bool, mix x y z = true ↔ ¬ (x = y ∧ y = z) := by
  decide

theorem mix_flip : ∀ x y z : Bool, mix (!x) (!y) (!z) = mix x y z := by
  decide

theorem eval_triple_nae (a : Nat → Bool) (x y z : Literal Nat) :
    (CNF.evalNAE a [[x,y,z]]) = mix (x.eval a) (y.eval a) (z.eval a) := by
  simp only [CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.and_true,Bool.or_false,Literal.eval_complement,mix,Bool.or_assoc]

private theorem nae_cons (a : Nat → Bool) (r : Clause Nat) (f : CNF Nat) :
    CNF.evalNAE a (r::f) = (CNF.evalNAE a [r] && f.evalNAE a) := by
  simp only [CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  ac_rfl

private theorem opposite_inactive :
    ∀ x y z s u v : Bool,
      mix x y u = true → mix (!u) z v = true → mix (!v) s false = true →
        (x || y || z || s) = true := by
  decide

def choice₁ (x y : Bool) : Bool := !(x || y)
def choice₂ (x y z : Bool) : Bool := !(x || y || z)

private theorem witnesses :
    ∀ x y z s : Bool, (x || y || z || s) = true →
      mix x y (choice₁ x y) = true ∧
        mix (!(choice₁ x y)) z (choice₂ x y z) = true ∧
          mix (!(choice₂ x y z)) s false = true := by
  decide

def sourceName (x : Nat) : Nat := 3*x+3
def firstAux (i : Nat) : Nat := 3*i+4
def secondAux (i : Nat) : Nat := 3*i+5

def lift (l : Literal Nat) : Literal Nat := (sourceName l.1,l.2)

def firstLiteral (r : Clause Nat) : Literal Nat := r.getD 0 (0,false)
def secondLiteral (r : Clause Nat) : Literal Nat := r.getD 1 (0,false)
def thirdLiteral (r : Clause Nat) : Literal Nat := r.getD 2 (0,false)

def gate (r : Clause Nat) (i : Nat) : CNF Nat :=
  [[lift (firstLiteral r),lift (secondLiteral r),(firstAux i,true)],
   [(firstAux i,false),lift (thirdLiteral r),(secondAux i,true)],
   [(secondAux i,false),(1,true),(0,true)]]

def body (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap (fun (r,i) => gate r i)

def probe : Clause Nat := [(2,true),(1,true),(0,true)]

def image (f : CNF Nat) : CNF Nat := probe :: body f

def assignment (a : Nat → Bool) (s b : Bool) (f : CNF Nat) (v : Nat) : Bool :=
  if v = 0 then false
  else if v = 1 then s
  else if v = 2 then b
  else
    let i := v/3-1
    if v%3 = 0 then a i
    else
      let r := f.getD i []
      let x := (firstLiteral r).eval a
      let y := (secondLiteral r).eval a
      if v%3 = 1 then choice₁ x y else choice₂ x y ((thirdLiteral r).eval a)

private theorem assignment_source (a : Nat → Bool) (s b : Bool) (f : CNF Nat) (v : Nat) :
    assignment a s b f (sourceName v) = a v := by
  have residue : (3*v+3)%3 = 0 := by omega
  have off1 : 3*v+3 ≠ 1 := by omega
  have off2 : 3*v+3 ≠ 2 := by omega
  simp [assignment,sourceName,residue,off1,off2]

private theorem assignment_first (a : Nat → Bool) (s b : Bool) (f : CNF Nat) (i : Nat) :
    assignment a s b f (firstAux i) =
      choice₁ ((firstLiteral (f.getD i [])).eval a) ((secondLiteral (f.getD i [])).eval a) := by
  have index : (3*i+4)/3-1 = i := by omega
  have residue : (3*i+4)%3 = 1 := by omega
  have off1 : 3*i+4 ≠ 1 := by omega
  have off2 : 3*i+4 ≠ 2 := by omega
  simp [assignment,firstAux,index,residue,off1,off2]

private theorem assignment_second (a : Nat → Bool) (s b : Bool) (f : CNF Nat) (i : Nat) :
    assignment a s b f (secondAux i) =
      choice₂ ((firstLiteral (f.getD i [])).eval a) ((secondLiteral (f.getD i [])).eval a)
        ((thirdLiteral (f.getD i [])).eval a) := by
  have index : (3*i+5)/3-1 = i := by omega
  have residue : (3*i+5)%3 = 2 := by omega
  have off1 : 3*i+5 ≠ 1 := by omega
  have off2 : 3*i+5 ≠ 2 := by omega
  simp [assignment,secondAux,index,residue,off1,off2]

private theorem lift_eval (a : Nat → Bool) (l : Literal Nat) :
    (lift l).eval a = l.eval (fun x => a (sourceName x)) := rfl

theorem gate_value (a : Nat → Bool) (r : Clause Nat) (i : Nat) :
    (gate r i).evalNAE a =
      (mix ((lift (firstLiteral r)).eval a) ((lift (secondLiteral r)).eval a) (a (firstAux i)) &&
       mix (!(a (firstAux i))) ((lift (thirdLiteral r)).eval a) (a (secondAux i)) &&
       mix (!(a (secondAux i))) (a 1) (a 0)) := by
  simp only [gate,nae_cons a _ (_::_),eval_triple_nae,Literal.eval,beq_true,beq_false,Bool.and_assoc]

private theorem clause_read {r : Clause Nat} (width : r.length = 3) (a : Nat → Bool) :
    r.eval a = ((firstLiteral r).eval a || (secondLiteral r).eval a || (thirdLiteral r).eval a) := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  simp [firstLiteral,secondLiteral,thirdLiteral,Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]

theorem lift_assignment {f : CNF Nat} (width : f.IsExactThreeDistinct) (a : Nat → Bool) (s b : Bool)
    (active : f.eval a || s) (gateProbe : mix b s false = true) :
    (image f).evalNAE (assignment a s b f) = true := by
  let m := assignment a s b f
  rw [image,nae_cons,show CNF.evalNAE m [probe] = mix b s false by
    rw [probe,eval_triple_nae]
    simp [m,assignment,Literal.eval]]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨gateProbe,?_⟩
  rw [body,CNF.evalNAE_flatMap_eq_true_iff]
  rintro ⟨r,i⟩ used
  have index : f[i]? = some r := List.mem_zipIdx_iff_getElem?.mp used
  have source : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,index⟩
  have get : f.getD i [] = r := by rw [List.getD_eq_getElem?_getD,index]; rfl
  have premise : ((firstLiteral r).eval a || (secondLiteral r).eval a || (thirdLiteral r).eval a || s) = true := by
    rw [← clause_read (width r source).1]
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp active).imp
      (fun yes => (CNF.eval_eq_true_iff ..).mp yes r source) id)
  have reads : (fun x => m (sourceName x)) = a := funext (assignment_source a s b f)
  rw [gate_value,lift_eval,lift_eval,lift_eval,reads,assignment_first,assignment_second,get]
  change (mix ((firstLiteral r).eval a) ((secondLiteral r).eval a)
      (choice₁ ((firstLiteral r).eval a) ((secondLiteral r).eval a)) &&
    mix (!(choice₁ ((firstLiteral r).eval a) ((secondLiteral r).eval a))) ((thirdLiteral r).eval a)
      (choice₂ ((firstLiteral r).eval a) ((secondLiteral r).eval a) ((thirdLiteral r).eval a)) &&
    mix (!(choice₂ ((firstLiteral r).eval a) ((secondLiteral r).eval a) ((thirdLiteral r).eval a))) s false) = true
  obtain ⟨one,two,three⟩ := witnesses _ _ _ _ premise
  simp [one,two,three]

theorem decode_active {f : CNF Nat} (width : f.IsExactThreeDistinct) {a : Nat → Bool}
    (pinned : a 0 = false) (active : a 1 = false) (model : (image f).evalNAE a = true) :
    f.eval (fun x => a (sourceName x)) = true := by
  rw [image,nae_cons] at model
  have retained := (Bool.and_eq_true_iff.mp model).2
  rw [body,CNF.evalNAE_flatMap_eq_true_iff] at retained
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp used
  have numbered : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr index
  have yes : (gate r i).evalNAE a = true := retained (r,i) numbered
  rw [gate_value,lift_eval,lift_eval,lift_eval,pinned,active] at yes
  obtain ⟨top,three⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp top
  rw [clause_read (width r used).1]
  simpa using opposite_inactive _ _ _ _ _ _ one two three

theorem image_satisfiable {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    (image f).NAESatisfiable :=
  ⟨assignment (fun _ => false) true false f,
    lift_assignment width _ true false (by simp) (by decide)⟩

theorem active_iff_source_sat {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    (∃ a, (image f).evalNAE a = true ∧ a 0 = a 1) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model,agree⟩
    cases pin : a 0
    · exact ⟨_,decode_active width pin (agree.symm.trans pin) model⟩
    · have model' : (image f).evalNAE (fun x => !(a x)) = true := by
        simpa [CNF.evalNAE,Bool.and_comm] using model
      exact ⟨_,decode_active width (by simp [pin]) (by simp [← agree,pin]) model'⟩
  · rintro ⟨a,model⟩
    exact ⟨assignment a false true f,lift_assignment width a false true (by simp [model]) (by decide),rfl⟩

private theorem gate_exact_three {r : Clause Nat} (width : r.IsExactThreeDistinct) (i : Nat) :
    (gate r i).IsExactThreeDistinct := by
  obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp width
  intro row used
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_,?_,?_⟩
    · change 3*x.1+3 ≠ 3*y.1+3
      omega
    · change 3*x.1+3 ≠ 3*i+4
      omega
    · change 3*y.1+3 ≠ 3*i+4
      omega
  · apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_,?_,?_⟩
    · change 3*i+4 ≠ 3*z.1+3
      omega
    · change 3*i+4 ≠ 3*i+5
      omega
    · change 3*z.1+3 ≠ 3*i+5
      omega
  · apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_,?_,?_⟩
    all_goals simp only [secondAux]; omega

theorem image_exact_three {f : CNF Nat} (width : f.IsExactThreeDistinct) : (image f).IsExactThreeDistinct := by
  intro row used
  rcases List.mem_cons.mp used with rfl | other
  · decide
  · obtain ⟨⟨r,i⟩,indexed,localRow⟩ := List.mem_flatMap.mp other
    have index : f[i]? = some r := List.mem_zipIdx_iff_getElem?.mp indexed
    exact gate_exact_three (width _ (List.mem_iff_getElem?.mpr ⟨i,index⟩)) i row localRow

private theorem gate_no_probe {r : Clause Nat} {i : Nat} {row : Clause Nat}
    (used : row ∈ gate r i) {l : Literal Nat} (seen : l ∈ row) : l.1 ≠ 2 := by
  have sourceOff (a : Literal Nat) : (lift a).1 ≠ 2 := by
    change 3*a.1+3 ≠ 2
    omega
  have firstOff : firstAux i ≠ 2 := by unfold firstAux; omega
  have secondOff : secondAux i ≠ 2 := by unfold secondAux; omega
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  · rcases seen with rfl | rfl | rfl
    · exact sourceOff _
    · exact sourceOff _
    · exact firstOff
  · rcases seen with rfl | rfl | rfl
    · exact firstOff
    · exact sourceOff _
    · exact secondOff
  · rcases seen with rfl | rfl | rfl
    · exact secondOff
    · decide
    · decide

theorem body_has_no_probe (f : CNF Nat) : 2 ∉ (body f).vars := by
  intro used
  obtain ⟨row,inside,b,atProbe⟩ := CNF.mem_vars.mp used
  obtain ⟨⟨r,i⟩,_,localRow⟩ := List.mem_flatMap.mp inside
  exact gate_no_probe localRow atProbe rfl

theorem one_probe (f : CNF Nat) : (image f).vars.count 2 = 1 := by
  have absent : (body f).vars.count 2 = 0 := List.count_eq_zero_of_not_mem (body_has_no_probe f)
  change ([2,1,0] ++ (body f).vars).count 2 = 1
  simp [absent]

def flipProbe (a : Nat → Bool) (x : Nat) : Bool := if x = 2 then !(a x) else a x

theorem flip_involution (a : Nat → Bool) : flipProbe (flipProbe a) = a := by
  funext x
  by_cases hit : x = 2 <;> simp [flipProbe,hit]

def Stable (f : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, f.evalNAE a = true → f.evalNAE (flipProbe a) = true

private theorem body_flip (f : CNF Nat) (a : Nat → Bool) :
    (body f).evalNAE (flipProbe a) = (body f).evalNAE a :=
  CNF.evalNAE_congr (fun x used => ite_eq_right (fun eq : x = 2 => body_has_no_probe f (eq ▸ used)))

private theorem probe_value (a : Nat → Bool) : (CNF.evalNAE a [probe]) = mix (a 2) (a 1) (a 0) := by
  rw [probe,eval_triple_nae]
  simp [Literal.eval]

private theorem other_two :
    ∀ x y z : Bool, mix x y z = true → (mix (!x) y z = true ↔ y ≠ z) := by decide

theorem image_model_after_flip {f : CNF Nat} {a : Nat → Bool} (model : (image f).evalNAE a = true) :
    (image f).evalNAE (flipProbe a) = true ↔ a 1 ≠ a 0 := by
  rw [image,nae_cons,probe_value] at model
  obtain ⟨localFit,rest⟩ := Bool.and_eq_true_iff.mp model
  rw [image,nae_cons,probe_value,body_flip,rest,Bool.and_true]
  exact other_two (a 2) (a 1) (a 0) localFit

theorem stable_iff_source_unsat {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    Stable (image f) ↔ ¬ f.Satisfiable := by
  constructor
  · intro invariant source
    obtain ⟨a,model,pin⟩ := (active_iff_source_sat width).mpr source
    exact ((image_model_after_flip model).mp (invariant a model)) pin.symm
  · intro no a model
    apply (image_model_after_flip model).mpr
    exact fun eq => no ((active_iff_source_sat width).mp ⟨a,model,eq.symm⟩)

theorem probe_locally_noninvariant : ¬ Stable [probe] := by
  intro invariant
  let onlyProbe (x : Nat) := x == 2
  have yes : CNF.evalNAE onlyProbe [probe] = true := by decide
  have no : CNF.evalNAE (flipProbe onlyProbe) [probe] = false := by decide
  exact Bool.false_ne_true (no.symm.trans (invariant onlyProbe yes))

def rejectingSource : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

theorem rejectingSource_width : rejectingSource.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide)

theorem rejectingSource_unsat : ¬ rejectingSource.Satisfiable := by
  rintro ⟨a,model⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [rejectingSource,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2] at model

def guarded (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then image f else image rejectingSource

theorem guarded_in_promise (f : CNF Nat) :
    (guarded f).IsExactThreeDistinct ∧ (guarded f).NAESatisfiable ∧ (guarded f).vars.count 2 = 1 := by
  by_cases syntaxOK : EUThreeSAT.syntaxCheck f = true
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp syntaxOK
    simpa only [guarded,ite_eq_left syntaxOK] using
      And.intro (image_exact_three width) (And.intro (image_satisfiable width) (one_probe f))
  · simpa only [guarded,ite_eq_right syntaxOK] using
      And.intro (image_exact_three rejectingSource_width)
        (And.intro (image_satisfiable rejectingSource_width) (one_probe rejectingSource))

theorem guarded_unstable_iff (f : CNF Nat) : ¬ Stable (guarded f) ↔ f ∈ EUThreeSAT := by
  classical
  by_cases syntaxOK : EUThreeSAT.syntaxCheck f = true
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp syntaxOK
    rw [guarded,ite_eq_left syntaxOK,stable_iff_source_unsat width,not_not]
    exact ⟨fun model => ⟨width,model⟩,And.right⟩
  · rw [guarded,ite_eq_right syntaxOK,stable_iff_source_unsat rejectingSource_width]
    exact iff_of_false (fun h => h rejectingSource_unsat)
      (fun h => syntaxOK ((EUThreeSAT.syntaxCheck_iff f).mpr h.1))

#print axioms lift_assignment
#print axioms decode_active
#print axioms image_satisfiable
#print axioms active_iff_source_sat
#print axioms image_exact_three
#print axioms one_probe
#print axioms stable_iff_source_unsat
#print axioms probe_locally_noninvariant
#print axioms guarded_in_promise
#print axioms guarded_unstable_iff

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
