import ResidualThreePortQuotient

/-! The diagnosed fixed points remain NP-complete after composing signed quotient and three-port projection. -/
namespace CanonicalResidual.ThreePortPrimalBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

structure JointFixed (f : CNF Nat) : Prop where
  previous : PortedCube.Stalled f
  degree : DegreeFloor 8 f
  nonempty : f ≠ []

abbrev Frozen := {f : CNF Nat // JointFixed f}

def encFrozen : Frozen ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def frozenSAT : Set Frozen := {p | p.1.Satisfiable}

theorem frozen_declines (p : Frozen) : ThreePortQuotient.run p.1 = none :=
  ThreePortQuotient.run_declines p.2.previous.linear (fun v h => (by decide : 6 ≤ 8).trans (p.2.degree v h)) p.2.nonempty

theorem frozen_border_lower (p : Frozen) {inside : List Nat} (size : inside.length = 3)
    (active : inside ⊆ p.1.distinctVars) :
    6 ≤ (ThreePortEdges.boundary (TwoTerminal.localRows p.1 inside) inside).length := by
  obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil inside (fun empty => by simp [empty] at size)
  have many := p.2.degree v (active used)
  have bound := boundary_degree_bound (f := p.1) used
  omega

private def seed : CNF Nat := [[(0,true),(1,true),(2,true)]]

private theorem seed_linear : HornPair.LinearThree seed := by
  constructor
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    decide +kernel
  · intro r hr s hs diff
    exact (diff ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hs).symm)).elim

def nonemptyInput (f : CNF Nat) : CNF Nat := if f.isEmpty then seed else f

private theorem nonempty_get (f : CNF Nat) : nonemptyInput f ≠ [] := by
  cases f <;> simp [nonemptyInput,seed]

private theorem nonempty_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (nonemptyInput f) := by
  cases f with
  | nil => exact seed_linear
  | cons r rs => exact shape

private theorem nonempty_sat (f : CNF Nat) : (nonemptyInput f).Satisfiable ↔ f.Satisfiable := by
  cases f with
  | nil => exact ⟨fun _ => ⟨fun _ => true,rfl⟩,fun _ => ⟨fun _ => true,by decide +kernel⟩⟩
  | cons r rs => rfl

def toFrozen (p : PortedCube.Fixed) : Frozen :=
  let f := nonemptyInput p.1
  ⟨PortedCube.pad f,PortedCube.pad_stalled (nonempty_linear p.2.linear),cube_pad_degree f,by
    intro empty
    have size := congrArg List.length empty
    rw [PortedCube.clause_count] at size
    have pos := List.length_pos_iff.mpr (nonempty_get p.1)
    change 0 < f.length at pos
    simp only [List.length_nil] at size
    omega⟩

theorem toFrozen_exact (p : PortedCube.Fixed) : (toFrozen p).1.Satisfiable ↔ p.1.Satisfiable :=
  (PortedCube.sat _).trans (nonempty_sat _)

private theorem nonemptyInput_poly : ComputableInPolyTime nonemptyInput encCNF encCNF :=
  (listIsEmpty' BatchBinary.encRow).ite (const seed) id'

theorem toFrozen_poly : ComputableInPolyTime toFrozen PortedCube.encFixed encFrozen := by
  have forget : ComputableInPolyTime (fun p : PortedCube.Fixed => p.1) PortedCube.encFixed encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have pad := PortedLinearPadding.pad_poly 32 PortedCube.table
  exact ((pad.comp nonemptyInput_poly).comp forget).of_enc_eq (fun _ => rfl)

theorem frozen_complete : NPComplete encFrozen frozenSAT := by
  have down : PolyTimeReducible PortedCube.encFixed encFrozen PortedCube.fixedSAT frozenSAT :=
    ⟨toFrozen,toFrozen_poly,fun p => (toFrozen_exact p).symm⟩
  have forget : ComputableInPolyTime (fun p : Frozen => p.1) encFrozen encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have up : PolyTimeReducible encFrozen encCNF frozenSAT ThreeSAT :=
    ⟨Subtype.val,forget,fun p =>
      (and_iff_right (fun r hr => (p.2.previous.linear.1 r hr).1.le)).symm⟩
  exact ⟨up.mem_NP ThreeSAT_npComplete.1,PortedCube.fixed_complete.2.trans down⟩

theorem P_eq_NP_of_frozen_solver (ask : Frozen → Bool)
    (native : ComputableInPolyTime ask encFrozen encBool)
    (correct : ∀ p, ask p = true ↔ p.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  frozen_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.ThreePortPrimalBarrier
