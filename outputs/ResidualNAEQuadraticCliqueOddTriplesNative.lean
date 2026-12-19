import ResidualNAEQuadraticCliqueOddTriplesRetract
import ResidualNAEQuadraticCliqueParityQuotientNative
import ResidualNAEQuadraticCliqueResidualHardness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 6800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev E := encEnergy

private theorem copies_poly : ComputableInPolyTime copies N Ns := by
  let base := binary_mul' (const 3) (id' (encIn := N))
  exact cons' base (cons' (binary_add' base (const 1)) (cons' (binary_add' base (const 2)) (const [])))

private theorem allocation_poly : ComputableInPolyTime (fun p : Coupling × Nat => allocation p.1 p.2)
    (encPair W N) I := by
  let r := fst W N
  let v := snd W N
  let value := intBin_natCast.comp (intBin_natAbs.comp r.snd')
  let left := (beq v r.fst'.fst').ite value (const 0)
  let right := (beq v r.fst'.snd').ite value (const 0)
  exact (intBin_add' left right).of_enc_eq (fun p => by simp [allocation])

private theorem diagonal_poly : ComputableInPolyTime (fun p : List Coupling × Nat => diagonalWeight p.1 p.2)
    (encPair Ws N) I := by
  let T := encPair Ws N
  let input := (snd T W).prod (fst T W).snd'
  have rows := mapWithInput (f := fun (q : List Coupling × Nat) r => allocation r q.2)
    (fst Ws N) (allocation_poly.comp input)
  exact intBin_add' (const 1) (intBin_sum.comp rows)

private theorem charge_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => charge p.1 p.2)
    (encPair Ws Ns) I := by
  let T := encPair Ws Ns
  let input := (fst T N).fst'.prod (snd T N)
  have vals := mapWithInput (f := fun (q : List Coupling × List Nat) v => diagonalWeight q.1 v)
    (snd Ws Ns) (diagonal_poly.comp input)
  exact intBin_sum.comp vals

private theorem internal_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => internal p.1 p.2)
    (encPair Ws Ns) Ws := by
  let T := encPair Ws Ns
  let input := (fst T N).fst'.prod (snd T N)
  let rows := uniform_poly.comp ((copies_poly.comp (snd T N)).prod (diagonal_poly.comp input))
  exact flatMapWithInput (f := fun (q : List Coupling × List Nat) v => uniform (copies v) (diagonalWeight q.1 v))
    (snd Ws Ns) rows

private theorem across_poly : ComputableInPolyTime across Ws Ws := by
  let r := snd Ws W
  let copiesAt := (copies_poly.comp r.fst'.fst').prod (copies_poly.comp r.fst'.snd')
  let rows := TwoClasses.crossing_poly.comp (copiesAt.prod r.snd')
  exact flatMapWithInput (f := fun (_ : List Coupling) (r : Coupling) =>
    TwoClasses.crossing (copies r.1.1) (copies r.1.2) r.2)
    (id' (encIn := Ws)) rows

theorem expand_core_poly : ComputableInPolyTime expandCore E E := by
  let es := snd I Ws
  let payload := es.prod (live_poly.comp es)
  let target := intBin_sub' (fst I Ws) (charge_poly.comp payload)
  let edges := listAppend' (internal_poly.comp payload) (across_poly.comp es)
  exact target.prod edges

theorem expand_poly : ComputableInPolyTime expand E E := expand_core_poly.comp Recover.normalize_poly

private theorem anchor_poly : ComputableInPolyTime anchorMark W B := by
  let k := fst encKey I
  let left := binary_mod' k.fst' (const 3)
  let right := binary_mod' k.snd' (const 3)
  exact bool_and' (beq left (const 0)) (beq right (const 0))

private theorem credit_mark_poly : ComputableInPolyTime creditMark W B := by
  let k := fst encKey I
  let left := binary_mod' k.fst' (const 3)
  let right := binary_mod' k.snd' (const 3)
  let same := beq (binary_div' k.fst' (const 3)) (binary_div' k.snd' (const 3))
  exact bool_and' (bool_and' (beq left (const 0)) (beq right (const 1))) same

private theorem lower_row_poly : ComputableInPolyTime lowerRow W W := by
  let k := fst encKey I
  let owners := (binary_div' k.fst' (const 3)).prod (binary_div' k.snd' (const 3))
  exact owners.prod (snd encKey I)

theorem retract_poly : ComputableInPolyTime retract E E := by
  let tagged := filterWithInput (test := fun (_ : List Coupling) r => anchorMark r)
    (id' (encIn := Ws)) (anchor_poly.comp (snd Ws W))
  let weighted := credit_mark_poly.ite (snd encKey I) (const 0)
  let paid := intBin_sum.comp (map weighted)
  let es := snd I Ws
  exact (intBin_add' (fst I Ws) (paid.comp es)).prod ((map lower_row_poly).comp (tagged.comp es))

theorem image_check_poly : ComputableInPolyTime imageCheck E B :=
  beq (expand_poly.comp retract_poly) (id' (encIn := E))

theorem image_reduction : PolyTimeReducible encCNF E NAEEUThreeSAT ImageFeasible := by
  let middle := (snd encUnary E).comp Residual.source_poly
  refine ⟨fun f => expand (Residual.source f).2,expand_poly.comp middle,fun f => ?_⟩
  exact ((image_expand_exact _).trans (Residual.source_exact f)).symm

theorem image_mem_NP : ImageFeasible ∈ NP E := by
  let q : Energy → Residual.Query := fun e => if imageCheck e then (0,e) else (0,(-1,[]))
  have time : ComputableInPolyTime q E Residual.encQuery :=
    image_check_poly.ite ((const (0 : Nat) (encOut := encUnary)).prod id') (const (0,(-1,[])))
  have back : PolyTimeReducible E Residual.encQuery ImageFeasible {q | Feasible q.2} := by
    refine ⟨q,time,fun e => ?_⟩
    by_cases h : imageCheck e = true
    · simp [ImageFeasible,q,h]
    · have no : ¬ Feasible (-1,[]) := by
        rintro ⟨a,h⟩
        norm_num [energyCost] at h
      simp [ImageFeasible,q,h,no]
  exact back.mem_NP Residual.feasible_mem_NP

theorem image_npComplete : NPComplete E ImageFeasible :=
  ⟨image_mem_NP,NAEEUThreeSAT_npHard.trans image_reduction⟩

theorem P_eq_NP_of_image_solver (decider : Energy → Bool) (time : ComputableInPolyTime decider E B)
    (correct : ∀ e, imageCheck e = true → (decider e = true ↔ Feasible e))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply image_npComplete.P_eq_NP_of_mem_P _ enc
  refine ⟨fun e => imageCheck e && decider e,bool_and' image_check_poly time,fun e => ?_⟩
  change e ∈ ImageFeasible ↔ (imageCheck e && decider e) = true
  rw [Bool.and_eq_true_iff]
  exact and_congr_right (fun h => (correct e h).symm)

theorem image_mem_P_iff : ImageFeasible ∈ P E ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  constructor
  · intro h α enc
    exact image_npComplete.P_eq_NP_of_mem_P h enc
  · intro equal
    exact (equal E).symm ▸ image_mem_NP

#print axioms expand_core_poly
#print axioms expand_poly
#print axioms retract_poly
#print axioms image_check_poly
#print axioms image_reduction
#print axioms image_npComplete
#print axioms P_eq_NP_of_image_solver
#print axioms image_mem_P_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples
