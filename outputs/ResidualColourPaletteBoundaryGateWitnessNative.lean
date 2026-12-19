import ResidualColourPaletteBoundaryGateWitness
import ResidualColourPaletteBoundaryGateSupportNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Witness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Table Scope Setup Probe)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev I := encPair (encList (encPair (encPair L L) R)) C
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev P := encPair S L
private abbrev J := encPair (encPair H L) R
private abbrev A := encPair R C
private abbrev K := encPair D R

private theorem raw_neighborhoods_poly : ComputableInPolyTime rawNeighborhoods P C := by
  have scan := mapWithInput (f := fun (q : Scope × Clause Nat) l => Support.liveNeighbors (q,l))
    (snd H R) Support.live_neighbors_poly
  exact (scan.comp (((fst S L).fst').prod Support.close_poly)).of_enc_eq (fun _ => rfl)

theorem neighborhoods_poly : ComputableInPolyTime neighborhoods P C :=
  (CanonicalResidual.AutarkyProfile.dedup_poly R).comp raw_neighborhoods_poly

private theorem pick_one_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.2.find? p.1.contains)
      (encPair R R) (encOption L) :=
  findWithInput (snd R R) (contains (fst (encPair R R) L).fst' (snd (encPair R R) L))

private theorem picks_poly : ComputableInPolyTime picks A R := by
  have singleton : ComputableInPolyTime (Option.toList (α := Literal Nat)) (encOption L) R :=
    (optionElimWithInput (body := fun (_ : Option (Literal Nat)) l => [l])
      (id' (encIn := encOption L)) (const [])
      (cons' (snd (encOption L) L) (const []))).of_enc_eq (fun a => by cases a <;> rfl)
  have pick := pick_one_poly.comp ((fst A R).fst'.prod (snd A R))
  have scan := flatMapWithInput
    (f := fun (q : Selection) c => (c.find? q.1.contains).toList) (snd R C) (singleton.comp pick)
  have same (n : Clause Nat) (f : CNF Nat) :
      (f.filterMap fun r => r.find? n.contains) = f.flatMap (fun r => (r.find? n.contains).toList) := by
    induction f with
    | nil => rfl
    | cons r f ih =>
      cases h : r.find? n.contains <;>
        simp only [List.filterMap_cons,h,List.flatMap_cons,Option.toList,List.nil_append,
          List.singleton_append,ih]
  exact scan.of_enc_eq (fun q => congrArg R (same q.1 q.2))

theorem clique_poly : ComputableInPolyTime clique K B := by
  let join := encPair R R
  have allContained : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.2.all p.1.contains)
      join B := allWithInput (snd R R) (contains (fst join L).fst' (snd join L))
  let query := fst K L
  let read := GuardImplicationTable.read_poly.comp (query.fst'.prod (snd K L))
  exact allWithInput (snd D R) (allContained.comp (read.prod query.snd'))

theorem certifies_poly : ComputableInPolyTime certifies J B := by
  let q := fst J R
  let chosen := snd J R
  let rows := q.fst'.fst'.snd'
  let size := length_list L
  let full := beq (size.comp chosen) ((length_list R).comp rows)
  let holds := clique_poly.comp (q.fst'.fst'.fst'.prod
    ((CanonicalResidual.AutarkyProfile.dedup_poly L).comp (cons' q.fst'.snd' chosen)))
  let choose := picks_poly.comp ((snd (encPair H L) R).prod (fst (encPair H L) R).fst'.snd')
  have machine := (bool_and' full holds).comp ((id' (encIn := J)).prod choose)
  exact machine.of_enc_eq (fun _ => rfl)

theorem confirms_poly : ComputableInPolyTime confirms P B :=
  anyWithInput neighborhoods_poly
    (certifies_poly.comp (((fst P R).fst'.fst'.prod (fst P R).snd').prod (snd P R)))

theorem any_seed_poly : ComputableInPolyTime anySeed S B := by
  exact anyWithInput (test := fun (s : Setup) (p : Literal Nat) => confirms (s,p)) (snd H R) confirms_poly

theorem run_bank_poly : ComputableInPolyTime runBank E (encOption B) := by
  let canLift := any_seed_poly.comp (Support.setup_poly.comp (flatten R))
  have machine := canLift.ite (const (some true)) Support.run_bank_poly
  exact machine.of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E (encOption B)) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I (encOption B) := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := encOption B) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

private def row (x y z : Bool) : Clause Nat := [(0,x),(1,y),(2,z)]

private def cube (s : Bool) : Bank :=
  [[row s true true,row false true true,row true false true,row true true false,
    row false false true,row false true false,row true false false,row false false false]]

private theorem full_cube_unsat : ¬ CNF.Satisfiable (cube true).flatten := by
  rintro ⟨a,model⟩
  let c := row (!a 0) (!a 1) (!a 2)
  have seen : c ∈ (cube true).flatten := by
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> simp [c,x,y,z,cube,row]
  have bad : c.eval a = false := by
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> simp [c,row,Clause.eval_cons,Literal.eval,x,y,z]
  have good := (CNF.eval_eq_true_iff ..).mp model c seen
  exact Bool.false_ne_true (bad.symm.trans good)

theorem repaired_witness :
    confirms (Support.setup (cube false).flatten,(0,false)) = true := by
  decide +kernel

theorem cube_controls : Support.runBank (cube false) = none ∧ runBank (cube false) = some true ∧
    runBank (cube true) = none ∧ ¬ CNF.Satisfiable (cube true).flatten := by
  have former : Support.runBank (cube false) = none := by decide +kernel
  have blocked : Support.runBank (cube true) = none := by decide +kernel
  have used : (0,false) ∈ (Support.setup (cube false).flatten).2 := by decide +kernel
  have yes : anySeed (Support.setup (cube false).flatten) = true :=
    List.any_eq_true.mpr ⟨(0,false),used,repaired_witness⟩
  have no : anySeed (Support.setup (cube true).flatten) = false :=
    Bool.eq_false_iff.mpr (fun h => full_cube_unsat (any_seed_sound h))
  exact ⟨former,by simp [runBank,yes],by simp [runBank,no,blocked],full_cube_unsat⟩

private def twins : CNF Nat :=
  [[(0,false),(1,true)],[(1,false),(0,true)],[(0,true),(1,true),(2,true)]]

theorem merged_control :
    (rawNeighborhoods (Support.setup twins,(2,true))).length = 5 ∧
    (neighborhoods (Support.setup twins,(2,true))).length = 3 := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Witness
