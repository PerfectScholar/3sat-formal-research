import ResidualBinaryTorsoPathDiscoveryNative
import ResidualBinaryTorsoPathDiscoveryCoverage

set_option maxHeartbeats 1800000

/-! Add discovered bag chains to the verified residual and closed-component entries. -/
namespace CanonicalResidual.BinaryTorsoPath.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open Components (Piece pieces pieces_exact pieces_poly)

def pieceAnswer (f : CNF Nat) : Option Bool :=
  (PairSearch.ComponentSearch.pieceAnswer f).orElse (fun _ => Discovery.attempt f)

def replies (f : CNF Nat) : List (Option Bool) := (pieces f).map (fun p => pieceAnswer p.2)

def later (f : CNF Nat) : Option Bool :=
  (Discovery.attempt f).orElse (fun _ => meet (replies f))

def solve (f : CNF Nat) : Option Bool :=
  (PairSearch.ComponentSearch.solve f).orElse (fun _ => later f)

theorem orElse_sound {a c : Option Bool} {P : Prop} {b : Bool}
    (accept : ∀ r,a = some r → (r = true ↔ P))
    (backup : ∀ r,c = some r → (r = true ↔ P))
    (out : a.orElse (fun _ => c) = some b) : b = true ↔ P := by
  cases a with
  | none => exact backup b out
  | some r => exact (Option.some.inj out) ▸ accept r rfl

theorem orElse_later {a c : Option Bool} (h : ∃ r,c = some r) :
    ∃ r,a.orElse (fun _ => c) = some r := by
  cases a with
  | none => exact h
  | some a => exact ⟨a,rfl⟩

theorem piece_answer_exact {f : CNF Nat} {b : Bool} (out : pieceAnswer f = some b) :
    b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ => PairSearch.ComponentSearch.piece_answer_sound) (fun _ => Discovery.attempt_exact) out

theorem meet_exact_for {f : CNF Nat} (answer : CNF Nat → Option Bool)
    (sound : ∀ {r b},answer r = some b → (b = true ↔ r.Satisfiable))
    (ok : [] ∉ f) {b : Bool}
    (out : meet ((pieces f).map fun p => answer p.2) = some b) : b = true ↔ f.Satisfiable := by
  unfold meet at out
  split at out
  · rename_i denied
    obtain rfl := Option.some.inj out
    obtain ⟨p,hp,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp denied)
    constructor
    · intro impossible
      cases impossible
    · intro model
      exact Bool.noConfusion ((sound failed).mpr ((pieces_exact ok).mp model p hp))
  · split at out
    · rename_i everyone
      obtain rfl := Option.some.inj out
      refine ⟨fun _ => (pieces_exact ok).mpr ?_,fun _ => rfl⟩
      intro p hp
      exact (sound (beq_iff_eq.mp (List.all_eq_true.mp everyone _ (List.mem_map_of_mem hp)))).mp rfl
    · contradiction

theorem solve_exact {f : CNF Nat} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases old : PairSearch.ComponentSearch.solve f with
  | some c =>
    have eq : c = b := by simpa only [solve,old,Option.orElse_some,Option.some.injEq] using out
    exact eq ▸ PairSearch.ComponentSearch.solve_sound old
  | none =>
    have noEmpty : [] ∉ f := by
      intro has
      rw [PairSearch.ComponentSearch.solve,ite_eq_left (List.contains_iff_mem.mpr has)] at old
      contradiction
    have adjusted : later f = some b := by simpa only [solve,old,Option.orElse_none] using out
    exact orElse_sound (fun _ => Discovery.attempt_exact)
      (fun _ => meet_exact_for pieceAnswer piece_answer_exact noEmpty) adjusted

theorem solve_retains {f : CNF Nat} {b : Bool} (out : PairSearch.ComponentSearch.solve f = some b) : solve f = some b := by
  simp only [solve,out,Option.orElse_some]

def LocalCover (f : CNF Nat) : Prop := Discovery.HasChain f ∨ ∃ e,PairSearch.Covers f e

def Coverage (f : CNF Nat) : Prop := LocalCover f ∨ ∀ p ∈ pieces f,LocalCover p.2

theorem piece_total {f : CNF Nat} (width : WidthThree f) (cover : LocalCover f) :
    ∃ r,pieceAnswer f = some r := by
  rcases cover with chain | pair
  · obtain ⟨r,hr,_⟩ := Discovery.attempt_complete chain
    exact orElse_later ⟨r,hr⟩
  · obtain ⟨r,hr⟩ := PairSearch.attempt_of_cover width pair
    exact ⟨r,by simp only [pieceAnswer,PairSearch.ComponentSearch.pieceAnswer,hr,Option.orElse_some]⟩

theorem meet_total_for {f : CNF Nat} (answer : CNF Nat → Option Bool)
    (known : ∀ p ∈ pieces f,∃ b,answer p.2 = some b) :
    ∃ r,meet ((pieces f).map fun p => answer p.2) = some r := by
  unfold meet
  split
  · exact ⟨false,rfl⟩
  · rename_i no
    have all : ((pieces f).map fun p => answer p.2).all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      obtain ⟨b,hb⟩ := known p hp
      cases b
      · exact (no (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,hp,hb⟩))).elim
      · simp [hb]
    exact ⟨true,by rw [ite_eq_left all]⟩

theorem solve_total {f : CNF Nat} (width : WidthThree f) (cover : Coverage f) :
    ∃ r,solve f = some r := by
  rcases cover with (chain | pair) | component
  · obtain ⟨b,h,_⟩ := Discovery.attempt_complete chain
    have hit : later f = some b := by simp only [later,h,Option.orElse_some]
    exact orElse_later ⟨b,hit⟩
  · obtain ⟨r,hr⟩ := PairSearch.ComponentSearch.solve_of_whole_cover width pair
    exact ⟨r,solve_retains hr⟩
  · have total : ∀ p ∈ pieces f,∃ b,pieceAnswer p.2 = some b := by
      intro p hp
      have small : WidthThree p.2 := by
        obtain ⟨names,_,rfl⟩ := List.mem_map.mp hp
        exact fun r hr => width r (TwoTerminal.mem_local.mp hr).1
      exact piece_total small (component p hp)
    have hit : ∃ r,later f = some r := orElse_later (meet_total_for pieceAnswer total)
    exact orElse_later hit

private abbrev C := encCNF
private abbrev O := encOption encBool
private abbrev T := encList O

attribute [local irreducible] ComputableInPolyTime encList encPair in
theorem orElse_poly {A : Type} {enc : A ↪ List Bool} {f g : A → Option Bool}
    (h : ComputableInPolyTime f enc O) (k : ComputableInPolyTime g enc O) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) enc O :=
  (optionElimWithInput (body := fun (_ : A) b => some b) h k
    ((optionSome encBool).comp (snd enc encBool))).of_enc_eq (fun x => by cases f x <;> rfl)

theorem piece_answer_poly : ComputableInPolyTime pieceAnswer C O :=
  orElse_poly PairSearch.ComponentSearch.piece_answer_poly Discovery.attempt_poly

theorem replies_poly : ComputableInPolyTime replies C T :=
  (map (piece_answer_poly.comp (snd (encList encNat) C))).comp pieces_poly

theorem meet_poly : ComputableInPolyTime meet T O := by
  have no := contains (id' (encIn := T)) (const (some false))
  have all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id'
    (beq (snd T O) (const (some true)))
  exact no.ite (const (some false)) (all.ite (const (some true)) (const none))

theorem solve_poly : ComputableInPolyTime solve C O :=
  orElse_poly PairSearch.ComponentSearch.solve_poly (orElse_poly Discovery.attempt_poly (meet_poly.comp replies_poly))

open PairSearch (path)
open PairSearch.PathBarrier (enlarged_solver_open)

theorem path_new_coverage {n : Nat} (large : 5 ≤ n) :
    PairSearch.ComponentSearch.solve (path n) = none ∧ solve (path n) = some true := by
  have old := enlarged_solver_open large
  have here := Discovery.rearranged_path_accepted (ρ := id) Function.injective_id (by simp : (path n).Perm ((path n).relabel id))
  exact ⟨old,by simp only [solve,old,Option.orElse_none,later,here,Option.orElse_some]⟩

private def mixed : CNF Nat := (path 5).reverse ++ [[(50,true),(51,false)],[(50,false),(51,true)]]

#eval (PairSearch.ComponentSearch.solve mixed,Discovery.attempt mixed,solve mixed)

end CanonicalResidual.BinaryTorsoPath.Mixed

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)

def withPathSearch (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => BinaryTorsoPath.Mixed.solve (directHardResidual g f))

theorem path_search_exact {g : Gadget} {f : CNF Nat} {b : Bool} (out : withPathSearch g f = some b) :
    b = true ↔ f ∈ EUThreeSAT := by
  cases prior : hardCoveringResult g f with
  | some c =>
    have eq : c = b := by simpa only [withPathSearch,prior,Option.orElse_some,Option.some.injEq] using out
    exact eq ▸ hard_covering_result_exact prior
  | none =>
    have hit : BinaryTorsoPath.Mixed.solve (directHardResidual g f) = some b := by
      simpa only [withPathSearch,prior,Option.orElse_none] using out
    exact (BinaryTorsoPath.Mixed.solve_exact hit).trans (hard_table_exact g f)

theorem path_search_retains {g : Gadget} {f : CNF Nat} {b : Bool} (old : withPairSearch g f = some b) :
    withPathSearch g f = some b := by
  cases prior : hardCoveringResult g f with
  | some c => simpa only [withPathSearch,withPairSearch,prior,Option.orElse_some] using old
  | none =>
    have hit := BinaryTorsoPath.Mixed.solve_retains
      (by simpa only [withPairSearch,prior,Option.orElse_none] using old)
    simpa only [withPathSearch,prior,Option.orElse_none] using hit

attribute [local irreducible] hardCoveringResult directHardResidual BinaryTorsoPath.Mixed.solve
  ComputableInPolyTime encList encPair in
theorem path_search_poly (g : Gadget) :
    ComputableInPolyTime (withPathSearch g) encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly (hard_covering_result_poly g)
    (ComputableInPolyTime.comp BinaryTorsoPath.Mixed.solve_poly (hard_table_poly g))

theorem P_eq_NP_of_covered_paths_and_pairs (g : Gadget)
    (cover : ∀ f,hardCoveringResult g f = none → BinaryTorsoPath.Mixed.Coverage (directHardResidual g f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let ask (r : CNF Nat) : Bool := (BinaryTorsoPath.Mixed.solve r).getD false
  have cost : ComputableInPolyTime ask encCNF encBool :=
    optionGetDWithInput BinaryTorsoPath.Mixed.solve_poly (const false)
  apply P_eq_NP_of_unresolved_table_solver g ask cost _ enc
  intro f prior
  obtain ⟨b,hit⟩ := BinaryTorsoPath.Mixed.solve_total (actual_direct_width g f) (cover f prior)
  simpa only [ask,hit,Option.getD_some] using BinaryTorsoPath.Mixed.solve_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
