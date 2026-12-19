import ResidualCNFParityEliminationConditionalHullPairStability

/-! Four disjoint triangles whose zero-labelled edges would give four different colours. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability.TrianglePacking

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open ConditionalHull.Controls (replace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 14000

abbrev Block := Fin 4
abbrev Colour := Fin 3
abbrev Slot := Block × Colour
abbrev Pin := Slot × Bool

def slots : List Slot :=
  (List.ofFn (id : Block → Block)).flatMap fun i => (List.ofFn (i, ·) : List Slot)

theorem slots_all (s : Slot) : s ∈ slots := by
  rcases s with ⟨i,b⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨b,rfl⟩⟩

def ends (s : Slot) : Edge :=
  let u := 3 * s.1.val
  match s.2.val with
  | 0 => (u,u+1)
  | 1 => (u,u+2)
  | _ => (u+1,u+2)

def edge (s : Slot) : Edge := ((ends s).1+1,(ends s).2+1)

def name (s : Slot) : Nat := Fundamental.key (edge s)

theorem name_injective : Function.Injective name := by
  have checked : ∀ i : Block, ∀ c : Colour, ∀ j : Block, ∀ d : Colour,
      name (i,c) = name (j,d) → (i,c) = (j,d) := by decide +kernel
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  exact checked i c j d h

theorem name_sides (s : Slot) : (ends s).1 < (ends s).2 := by
  obtain ⟨i,c⟩ := s
  have checked : ∀ i : Block, ∀ c : Colour, (ends (i,c)).1 < (ends (i,c)).2 := by decide +kernel
  exact checked i c

def Conflict (x y : Slot) : Prop := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

instance (x y : Slot) : Decidable (Conflict x y) := by
  unfold Conflict
  infer_instance

theorem conflict_symm {x y : Slot} (h : Conflict x y) : Conflict y x :=
  ⟨Ne.symm h.1,h.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

def relations : List (Slot × Slot) :=
  slots.flatMap fun x => (slots.filter fun y => decide (Conflict x y ∧ name x < name y)).map (x, ·)

theorem relations_mem {x y : Slot} : (x,y) ∈ relations ↔ Conflict x y ∧ name x < name y := by
  simp [relations,List.mem_flatMap,List.mem_filter,slots_all]

def input : ParityCNF :=
  relations.map fun (x,y) => [([(ends x).1,(ends x).2],true), ([(ends y).1,(ends y).2],true)]

def state : State := Fundamental.prepare input

theorem shape : Shape input := (shapeCheck_exact _).mp (by decide +kernel)

private theorem tagged_frame :
    labelFrame input = relations.map fun (x,y) => [(name x,true),(name y,true)] := by
  decide +kernel

private theorem support_catalog :
    (supportEdges input).toFinset = (slots.map edge).toFinset := by decide +kernel

theorem slot_support (s : Slot) : edge s ∈ supportEdges input := by
  apply List.mem_toFinset.mp
  rw [support_catalog]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (slots_all s))

theorem frame_eval (a : Potential) :
    (labelFrame input).eval a = true ↔
      ∀ x y, Conflict x y → a (name x) = true ∨ a (name y) = true := by
  rw [tagged_frame,CNF.eval_eq_true_iff]
  have atPair (x y : Slot) :
      Clause.eval a [(name x,true),(name y,true)] = true ↔
        a (name x) = true ∨ a (name y) = true := by
    simp [Clause.eval_cons,Literal.eval,Bool.or_eq_true]
  constructor
  · intro valid x y related
    have different : name x ≠ name y := fun same => related.1 (name_injective same)
    rcases lt_or_gt_of_ne different with now | rev
    · exact (atPair x y).mp (valid _ (List.mem_map_of_mem (relations_mem.mpr ⟨related,now⟩)))
    · exact ((atPair y x).mp
        (valid _ (List.mem_map_of_mem (relations_mem.mpr ⟨conflict_symm related,rev⟩)))).symm
  · intro valid r hr
    obtain ⟨⟨x,y⟩,seen,rfl⟩ := List.mem_map.mp hr
    exact (atPair x y).mpr (valid x y (relations_mem.mp seen).1)

theorem frame_name {v : Nat} (seen : v ∈ (labelFrame input).vars) : ∃ d : Slot, v = name d := by
  obtain ⟨r,used,sign,bit⟩ := CNF.mem_vars.mp seen
  rw [tagged_frame] at used
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp used
  rcases List.mem_cons.mp bit with here | other
  · exact ⟨x,(Prod.mk.inj here).1⟩
  · exact ⟨y,(Prod.mk.inj (List.mem_singleton.mp other)).1⟩

private theorem triangle_has_zero (p : Potential) (i : Block) :
    ∃ c : Colour, edgeBit p (edge (i,c)) = false := by
  let x := 3*i.val + 1
  let y := 3*i.val + 2
  let z := 3*i.val + 3
  have a : edge (i,(0 : Colour)) = (x,y) := rfl
  have b : edge (i,(1 : Colour)) = (x,z) := rfl
  have c : edge (i,(2 : Colour)) = (y,z) := rfl
  by_cases fit : edgeBit p (x,y) = false
  · exact ⟨0,a ▸ fit⟩
  by_cases next : edgeBit p (x,z) = false
  · exact ⟨1,b ▸ next⟩
  have last : edgeBit p (y,z) = false := by
    cases hx : p x <;> cases hy : p y <;> cases hz : p z <;> simp_all [edgeBit]
  exact ⟨2,c ▸ last⟩

theorem state_unsatisfiable : ¬ Satisfiable state := by
  rintro ⟨a,cyc,plain⟩
  obtain ⟨p,labels⟩ := (Fundamental.build_exact (supportEdges_nodup _) a).mp cyc
  choose colour low using triangle_has_zero p
  have lowName (i : Block) : a (name (i,colour i)) = false :=
    (labels _ (slot_support _)).symm.trans (low i)
  have distinct : Function.Injective colour := by
    intro i j equal
    by_contra apart
    have conflict : Conflict (i,colour i) (j,colour j) :=
      ⟨fun h => apart (Prod.mk.inj h).1,Or.inr equal⟩
    have one := (frame_eval a).mp plain _ _ conflict
    simp [lowName] at one
  have impossible := Fintype.card_le_of_injective colour distinct
  simp at impossible

theorem input_unsatisfiable : ¬ ∃ a, parityEval input a = true := by
  intro model
  exact state_unsatisfiable (((Fundamental.prepare_equiv input).trans (prepare_sat shape)).mpr model)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability.TrianglePacking
