import ResidualColourNeighbourhoodBoundaryNAEFourBoundary

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def parityGadget : Formula :=
  [[(0,true),(1,true),(4,false)],
   [(0,true),(1,false),(5,false)],
   [(0,true),(3,false),(4,false)],
   [(0,true),(3,false),(5,false)],
   [(1,true),(2,true),(4,false)],
   [(1,true),(2,true),(5,true)],
   [(2,true),(3,false),(4,false)],
   [(2,true),(3,true),(5,true)]]

def two (p : Ports) (u v : Bool) (x : Nat) : Bool :=
  one p (if x == 4 then u else v) x

theorem parity_gadget_exact (p : Ports) :
    even p = true ↔ ∃ u v : Bool, parityGadget.evalNAE (two p u v) = true := by
  obtain ⟨a,b,c,d,rfl⟩ := ports_cases p
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem parity_gadget_width : Ternary parityGadget := by
  have facts : parityGadget.all (fun r => decide (r.length ≤ 3)) = true := rfl
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp facts r used)

theorem parity_gadget_scope {x : Nat} (used : x ∈ parityGadget.vars) : x < 6 := by
  have facts : parityGadget.vars.all (fun x => decide (x < 6)) = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp facts x used)

theorem parity_gadget_projects : ProjectsOn parityGadget even := by
  intro p
  rw [parity_gadget_exact]
  constructor
  · rintro ⟨u,v,model⟩
    exact ⟨two p u v,fun i => by simp [two,one,i.isLt],model⟩
  · rintro ⟨a,agrees,model⟩
    refine ⟨a 4,a 5,(CNF.evalNAE_congr (fun x used => ?_)).trans model⟩
    by_cases terminal : x < 4
    · simpa only [two,one,dite_eq_left terminal] using (agrees ⟨x,terminal⟩).symm
    · have bound := parity_gadget_scope used
      have privateName : x = 4 ∨ x = 5 := by omega
      rcases privateName with rfl | rfl <;> rfl

def fourNAE (p : Ports) : Bool :=
  !( (p 0 == p 1) && (p 0 == p 2) && (p 0 == p 3))

def oneGadget : Formula :=
  [[(0,true),(1,true),(4,true)],[(4,false),(2,true),(3,true)]]

theorem four_nae_one_aux : RepresentsOne oneGadget fourNAE := by
  intro p
  obtain ⟨a,b,c,d,rfl⟩ := ports_cases p
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

def label (names : List Nat) (i : Nat) : Nat := (names[i]?).getD 0

def emitParity (names : List Nat) : Formula := parityGadget.relabel (label names)

def portValues (names : List Nat) (a : Nat → Bool) : Ports := fun i => a (label names i.val)

theorem emit_eval (names : List Nat) (a : Nat → Bool) :
    (emitParity names).evalNAE a =
      parityGadget.evalNAE (two (portValues names a) (a (label names 4)) (a (label names 5))) := by
  rw [emitParity,CNF.evalNAE_relabel]
  apply CNF.evalNAE_congr
  intro x used
  have bound := parity_gadget_scope used
  by_cases terminal : x < 4
  · simp [two,one,terminal,portValues]
  · have privateName : x = 4 ∨ x = 5 := by omega
    rcases privateName with rfl | rfl <;> rfl

theorem emit_projects {names : List Nat}
    (distinct : Function.Injective (fun i : Fin 6 => label names i.val)) (a : Nat → Bool) :
    even (portValues names a) = true ↔
      ∃ b : Nat → Bool, (∀ x, x ≠ label names 4 → x ≠ label names 5 → b x = a x) ∧
        (emitParity names).evalNAE b = true := by
  have apart : label names 4 ≠ label names 5 := fun eq => by
    have impossible : (4 : Fin 6) = 5 := distinct eq
    exact (by decide : (4 : Fin 6) ≠ 5) impossible
  have portsApart (i : Fin 4) :
      label names i.val ≠ label names 4 ∧ label names i.val ≠ label names 5 := by
    have helper (j : Fin 6) (jHigh : 4 ≤ j.val) :
        label names i.val ≠ label names j.val := by
      intro equal
      have eq : (⟨i.val,by omega⟩ : Fin 6) = j := distinct equal
      have values := congrArg Fin.val eq
      change i.val = j.val at values
      have iLow := i.isLt
      omega
    exact ⟨helper 4 (by decide),helper 5 (by decide)⟩
  constructor
  · intro yes
    obtain ⟨u,v,model⟩ := (parity_gadget_exact _).mp yes
    let b := Function.update (Function.update a (label names 4) u) (label names 5) v
    have agrees (x : Nat) (off4 : x ≠ label names 4) (off5 : x ≠ label names 5) : b x = a x := by
      simp [b,Function.update_of_ne off4,Function.update_of_ne off5]
    have same : portValues names b = portValues names a := by
      funext i
      exact agrees _ (portsApart i).1 (portsApart i).2
    have four : b (label names 4) = u := by simp [b,Function.update_of_ne apart]
    have five : b (label names 5) = v := by simp [b]
    exact ⟨b,agrees,by rwa [emit_eval,same,four,five]⟩
  · rintro ⟨b,agrees,model⟩
    have same : portValues names b = portValues names a := by
      funext i
      exact agrees _ (portsApart i).1 (portsApart i).2
    rw [emit_eval,same] at model
    exact (parity_gadget_exact _).mpr ⟨b (label names 4),b (label names 5),model⟩

theorem emit_resources (names : List Nat) :
    (emitParity names).length = 8 ∧ (emitParity names).vars.length = 24 :=
  ⟨rfl,rfl⟩

attribute [local irreducible] ComputableInPolyTime

theorem emit_poly : ComputableInPolyTime emitParity (encList encNat) encCNF := by
  let K := encList encNat
  let U := encUnary
  let B := encBool
  let ru := encClause U
  let arg := fst (encPair K ru) (encPair U B)
  let lit := snd (encPair K ru) (encPair U B)
  have atIndex : ComputableInPolyTime (fun p : List Nat × Nat => label p.1 p.2) (encPair K U) encNat :=
    listGetDWithInput (fst K U) (snd K U) 0
  let changed := (atIndex.comp (arg.fst'.prod lit.fst')).prod lit.snd'
  have row : ComputableInPolyTime (fun p : List Nat × Row => p.2.relabel (label p.1))
      (encPair K ru) (encClause encNat) :=
    mapWithInput (snd K ru) changed
  exact mapWithInput (const parityGadget (encOut := encCNFOver U)) row

#print axioms parity_gadget_exact
#print axioms parity_gadget_width
#print axioms parity_gadget_projects
#print axioms four_nae_one_aux
#print axioms emit_projects
#print axioms emit_resources
#print axioms emit_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
