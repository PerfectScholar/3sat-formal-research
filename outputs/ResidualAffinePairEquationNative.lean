import ResidualAffinePairEquation
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Eqn Equations)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev B := encBool
private abbrev D := encOption B
private abbrev M := encPair G C
private abbrev P := encPair R R
private abbrev Q := encPair G P
private abbrev J := encPair R E
private abbrev H := encPair R J
private abbrev S := encPair M R

set_option maxHeartbeats 1250000

attribute [local irreducible] AffineClauseLearning.compatible AffineWidthTwo.implies

theorem checks_poly : ComputableInPolyTime (fun p : Query × Eqn => checks p.1 p.2) (encPair Q E) B := by
  let q := fst Q E
  let neg := AffineWidthTwo.negate_poly.comp (snd Q E)
  let one := listAppend' (AffineClauseVolume.deny_poly.comp q.snd'.fst') q.fst'
  let two := listAppend' (AffineClauseVolume.deny_poly.comp q.snd'.snd') q.fst'
  let pre := AffineWidthTwo.implies_poly.comp (one.prod neg)
  let post := AffineWidthTwo.implies_poly.comp (two.prod neg)
  let pair := AffineClauseLearning.compatible_poly.comp ((cons' neg q.fst').prod q.snd')
  exact bool_and' (bool_and' pre post) (bool_not.comp pair)

theorem candidates_poly : ComputableInPolyTime candidates R G := by
  let names := map (fst N B)
  let supports := AffineWidthTwo.supports_poly.comp names
  exact flatMapWithInput (f := fun (_ : Clause Nat) vs => AffineWidthTwo.alternatives vs)
    supports (AffineWidthTwo.alternatives_poly.comp (snd R V))

theorem replace_poly : ComputableInPolyTime replace Q (encOption E) := by
  let first := candidates_poly.comp (snd G P).fst'
  let second := candidates_poly.comp (snd G P).snd'
  exact findWithInput (test := fun (q : Query) e => checks q e) (listAppend' first second) checks_poly

private theorem offer_poly :
    ComputableInPolyTime (fun p : (State × Clause Nat) × Clause Nat => offer p.1.1 p.1.2 p.2)
      (encPair S R) (encOption J) := by
  let p := fst S R
  let d := snd S R
  let choice := replace_poly.comp (p.fst'.fst'.prod (p.snd'.prod d))
  exact optionMapWithInput (f := fun (p : (State × Clause Nat) × Clause Nat) e => (p.2,e))
    choice ((fst (encPair S R) E).snd'.prod (snd (encPair S R) E))

private theorem probe_poly : ComputableInPolyTime (fun p : State × Clause Nat => probe p.1 p.2) S (encOption H) := by
  let choice := findSome_poly (offer := fun (p : State × Clause Nat) d => offer p.1 p.2 d) (fst M R).snd' offer_poly
  exact optionMapWithInput (f := fun (p : State × Clause Nat) h => (p.2,h)) choice
    ((fst S J).snd'.prod (snd S J))

theorem select_poly : ComputableInPolyTime select M (encOption H) :=
  findSome_poly (offer := probe) (snd G C) probe_poly

private theorem remove_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => Peel.remove p.1 p.2) (encPair C R) C := by
  let first := (fst (encPair C R) R).snd'
  let second := snd (encPair C R) R
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) r => r != p.2) (fst C R)
    (bool_not.comp (beq second first))

theorem absorb_poly : ComputableInPolyTime (fun p : State × Hit => absorb p.1 p.2) (encPair M H) M := by
  let h := snd M H
  let g := cons' h.snd'.snd' (fst M H).fst'
  let once := remove_poly.comp ((fst M H).snd'.prod h.fst')
  let rest := remove_poly.comp (once.prod h.snd'.fst')
  exact ((fst G C).prod Peel.close_poly).comp (g.prod rest)

theorem step_poly : ComputableInPolyTime step M M :=
  optionElimWithInput (body := absorb) select_poly id' absorb_poly

private def growth (s : State) : Nat := 32*(C s.2).length + 30

private theorem one_eq_length {e : Eqn} {f : CNF Nat}
    (short : e.vars.length ≤ 2) (scope : e.vars ⊆ f.vars) :
    (E e).length ≤ 8*(C f).length + 6 := by
  have each (v : Nat) (used : v ∈ e.vars) : (N v).length ≤ (C f).length := by
    obtain ⟨r,listed,b,literal⟩ := CNF.mem_vars.mp (scope used)
    exact (length_le_encPair_left N B (v,b)).trans
      ((length_le_encList_of_mem L literal).trans (length_le_encList_of_mem R listed))
  have names := (length_encList_le N e.vars each).trans (Nat.mul_le_mul_right _ short)
  rw [show E = encAffineEquation N from rfl,encAffineEquation_apply,length_encPair]
  simp only [encBool_apply,List.length_singleton]
  omega

private theorem step_growth {start t : State} (kept : t.2.Sublist start.2) :
    (M (step t)).length ≤ (M t).length + growth start := by
  cases hit : select t with
  | none => simp [step,hit]
  | some h =>
    have scope := select_scope hit
    have s : h.2.2.vars ⊆ start.2.vars := by
      intro v used
      obtain ⟨r,hr,p,hl⟩ := CNF.mem_vars.mp (scope.2 used)
      exact CNF.mem_vars.mpr ⟨r,kept.subset hr,p,hl⟩
    have cost := one_eq_length scope.1 s
    have rest := length_encList_sublist R (step_sublist t)
    change (C (step t).2).length ≤ (C t.2).length at rest
    change (encPair G C (step t)).length ≤ (encPair G C t).length + growth start
    rw [length_encPair,length_encPair]
    have aug : (step t).1 = h.2.2 :: t.1 := by simp [step,hit,absorb]
    rw [aug]
    change 2 * (encList E (h.2.2 :: t.1)).length + 1 + (C (step t).2).length ≤ _
    simp only [encList_cons,List.length_append,length_frame]
    change 2 * (2 * (E h.2.2).length + 1 + (G t.1).length) + 1 + (C (step t).2).length ≤ _
    unfold growth
    omega

theorem close_poly : ComputableInPolyTime close M M := by
  let budget := (length_list R).comp (snd G C)
  have cost : PolyBounded (fun s : State => (M s).length) growth :=
    ((PolyBounded.const 32).mul (snd G C).polyBounded_length).add (.const 30)
  let inv (s : State) (i : Nat) (t : State) :=
    t.2.Sublist s.2 ∧ (M t).length ≤ (M s).length + i * growth s
  have start (s : State) : inv s 0 s := ⟨List.Sublist.refl _,by simp⟩
  have next (s : State) (i : Nat) (t : State) (_ : i < s.2.length) (ok : inv s i t) :
      inv s (i+1) (step t) := by
    refine ⟨(step_sublist t).trans ok.1,?_⟩
    have room := (step_growth ok.1).trans (Nat.add_le_add_right ok.2 _)
    simpa [Nat.add_mul,Nat.add_assoc] using room
  exact (iterate_spec budget id' step_poly inv start next
    (PolyBounded.self.add (budget.polyBounded.mul cost))
    (fun s i t le ok => ok.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (growth s) le) _))).1

theorem attempt_poly : ComputableInPolyTime attempt M D := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd G C)
  exact (width.ite (JointHull.decide_prepared_poly.comp (close_poly.comp Peel.after_projection_poly))
    (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation
