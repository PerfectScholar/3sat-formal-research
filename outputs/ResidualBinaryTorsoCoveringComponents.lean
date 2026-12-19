import ResidualBinaryTorsoCoveringPhases
import ResidualPhaseHullSplit
import ResidualClosedComponentSqueeze

/-! Independent incidence components may use different pivot pairs.
Preserve every definitive global pair result when some component remains open. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.HullSplit (meet)

set_option maxHeartbeats 1550000

abbrev Piece := List Nat × CNF Nat

def pieces (f : CNF Nat) : List Piece :=
  (ClosedComponentSqueeze.components f).map fun names => (names,TwoTerminal.localRows f names)

theorem pieces_exact {f : CNF Nat} (noEmpty : [] ∉ f) :
    f.Satisfiable ↔ ∀ p ∈ pieces f,p.2.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩ p used
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (TwoTerminal.mem_local.mp hr).1⟩
  · intro all
    let groups := ClosedComponentSqueeze.components f
    have safe (names : List Nat) (used : names ∈ groups) : OneTerminalBatch.Free f names :=
      ClosedComponentSqueeze.component_free used (all _ (List.mem_map_of_mem used))
    have covered (v : Nat) (used : v ∈ f.distinctVars) : v ∈ groups.flatten := by
      have closed : ∀ r ∈ TwoTerminal.localRows f f.distinctVars,∀ l ∈ r,l.1 ∈ f.distinctVars :=
        fun r hr l hl => CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,l.2,hl⟩)
      obtain ⟨names,found,there,_,_⟩ := ClosedComponentSqueeze.component_within used used closed
      exact List.mem_flatten.mpr ⟨names,found,there⟩
    have outside : TwoTerminal.outsideRows f groups.flatten = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r held
      obtain ⟨source,disjoint⟩ := TwoTerminal.mem_outside.mp held
      obtain ⟨l,listed⟩ := List.exists_mem_of_ne_nil r (fun empty => noEmpty (empty ▸ source))
      exact disjoint l listed (covered l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,source,l.2,listed⟩)))
    obtain ⟨a,_,model⟩ := (OneTerminalBatch.batch_exact safe (fun _ => false)).mp (by rw [outside]; rfl)
    exact ⟨a,model⟩

def localAnswers (ps : List Piece) : List (Option Bool) :=
  ps.map (fun p => CoveringPhases.solve p.2)

private theorem meet_sound {f : CNF Nat} (noEmpty : [] ∉ f) {b : Bool}
    (out : meet (localAnswers (pieces f)) = some b) : b = true ↔ f.Satisfiable := by
  unfold meet at out
  split at out
  · rename_i denied
    obtain rfl := Option.some.inj out
    obtain ⟨p,hp,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp denied)
    constructor
    · intro impossible
      cases impossible
    · intro model
      exact (Bool.false_ne_true ((CoveringPhases.solve_sound failed).mpr ((pieces_exact noEmpty).mp model p hp))).elim
  · split at out
    · rename_i everyone
      obtain rfl := Option.some.inj out
      refine ⟨fun _ => (pieces_exact noEmpty).mpr ?_,fun _ => rfl⟩
      intro p hp
      have out : CoveringPhases.solve p.2 = some true :=
        beq_iff_eq.mp (List.all_eq_true.mp everyone _ (List.mem_map_of_mem hp))
      exact (CoveringPhases.solve_sound out).mp rfl
    · contradiction

def finish (p : CNF Nat × List Piece) : Option Bool :=
  if p.2.length ≤ 1 then CoveringPhases.solve p.1 else
    (meet (localAnswers p.2)).orElse (fun _ => CoveringPhases.solve p.1)

def solve (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else finish (f,pieces f)

theorem solve_sound {f : CNF Nat} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable := by
  unfold solve at out
  split at out
  · rename_i empty
    obtain rfl := Option.some.inj out
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨a,model⟩
      have bad := (CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp empty)
      cases bad
  · rename_i empty
    have noEmpty : [] ∉ f := fun h => empty (List.contains_iff_mem.mpr h)
    unfold finish at out
    split at out
    · exact CoveringPhases.solve_sound out
    · cases tested : meet (localAnswers (pieces f)) with
      | none =>
        have global : CoveringPhases.solve f = some b := by simpa only [tested,Option.orElse_none] using out
        exact CoveringPhases.solve_sound global
      | some a =>
        have localResult : meet (localAnswers (pieces f)) = some b :=
          tested.trans (by simpa only [tested,Option.orElse_some] using out)
        exact meet_sound noEmpty localResult

theorem solve_retains {f : CNF Nat} {b : Bool} (old : CoveringPhases.solve f = some b) :
    solve f = some b := by
  cases now : solve f with
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((solve_sound now).trans (CoveringPhases.solve_sound old).symm)
    exact congrArg some same
  | none =>
    unfold solve at now
    split at now
    · simp at now
    · unfold finish at now
      split at now
      · rw [old] at now
        cases now
      · cases decided : meet (localAnswers (pieces f)) <;> simp [decided,old] at now

theorem components_suffice {f : CNF Nat} (many : 1 < (pieces f).length)
    (decided : ∀ p ∈ pieces f,(CoveringPhases.solve p.2).isSome = true) :
    ∃ b : Bool,solve f = some b := by
  by_cases empty : f.contains [] = true
  · exact ⟨false,by rw [solve,ite_eq_left empty]⟩
  · rw [solve,ite_eq_right empty,finish,ite_eq_right (Nat.not_le_of_gt many)]
    unfold meet
    split
    · exact ⟨false,rfl⟩
    · rename_i no
      have yes : (localAnswers (pieces f)).all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro r hit
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
        cases res : CoveringPhases.solve p.2 with
        | none =>
          have expected := decided p hp
          simp [res] at expected
        | some b =>
          cases b
          · exact (no (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,hp,res⟩))).elim
          · rfl
      exact ⟨true,by rw [ite_eq_left yes]; rfl⟩

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev R := BatchBinary.encRow
private abbrev L := encPair (encList encNat) C
private abbrev G := encList L
private abbrev E := encPair C G
private abbrev T := encList O

theorem pieces_poly : ComputableInPolyTime pieces C G := by
  let V := encList encNat
  let scope := encPair C (encList V)
  let p := fst scope V
  let names := snd scope V
  have make := mapWithInput (f := fun (p : CNF Nat × List (List Nat)) s => (s,TwoTerminal.localRows p.1 s))
    (snd C (encList V)) (names.prod (TwoTerminal.localRows_poly.comp (p.fst'.prod names)))
  exact (make.comp (id'.prod ClosedComponentSqueeze.components_poly)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] CoveringPhases.solve ComputableInPolyTime encList encPair in
theorem local_answers_poly : ComputableInPolyTime localAnswers G T :=
  map (CoveringPhases.solve_poly.comp (snd (encList encNat) C))

private theorem meet_poly : ComputableInPolyTime meet T O := by
  have refuted := contains (id' (encIn := T)) (const (some false))
  have all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id'
    (beq (snd T O) (const (some true)))
  exact refuted.ite (const (some false)) (all.ite (const (some true)) (const none))

attribute [local irreducible] CoveringPhases.solve localAnswers meet ComputableInPolyTime encList encPair in
theorem finish_poly : ComputableInPolyTime finish E O := by
  let groups := snd C G
  have small := unary_le' ((length_list L).comp groups) (const 1)
  have prior := CoveringPhases.solve_poly.comp (fst C G)
  have split := meet_poly.comp (local_answers_poly.comp groups)
  have merged := optionElimWithInput (body := fun (_ : CNF Nat × List Piece) b => some b) split prior
    ((optionSome B).comp (snd E B))
  exact (small.ite prior merged).of_enc_eq (fun p => by
    unfold finish
    dsimp only [Function.comp_apply]
    by_cases h : p.2.length ≤ 1
    · simp [h]
    · simp only [h,ite_false,decide_false,Bool.false_eq_true]
      cases meet (localAnswers p.2) <;> rfl)

attribute [local irreducible] finish pieces ComputableInPolyTime encList encPair in
theorem solve_poly : ComputableInPolyTime solve C O := by
  have empty := contains (id' (encIn := C)) (const (encOut := R) ([] : Clause Nat))
  exact (empty.ite (const (some false)) (finish_poly.comp
    (id'.prod pieces_poly))).of_enc_eq (fun _ => rfl)

end Native

private def opposedTriple (u v w : Nat) : CNF Nat :=
  [[(u,true),(v,true),(w,true)],[(u,false),(v,false),(w,false)]]

private def impossible (off : Nat) : CNF Nat :=
  TwoTerminal.bits.flatMap fun b => [[(off,b.1),(off+1,b.2),(off+2,false)],[(off,b.1),(off+1,b.2),(off+2,true)]]

-- Both components retain both signs and no binary clause.
#eval [opposedTriple 0 1 2 ++ opposedTriple 3 4 5,opposedTriple 0 1 2 ++ impossible 3].map fun f =>
  (CoveringPhases.solve f,(pieces f).map (fun p => p.2.length),localAnswers (pieces f),solve f)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
