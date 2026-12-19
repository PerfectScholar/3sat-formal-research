import ResidualProbeSharedSeedPairCrownClosure

/-! Account for candidate screening, matching, and a scan that reuses its first successful packet. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair Es U
private abbrev O := encOption P
private abbrev D := encPair Es Ns
private abbrev A := encPair Es N

set_option maxHeartbeats 1750000

private theorem incident_poly : ComputableInPolyTime (fun p : Edges × List Nat => incident p.1 p.2) D Es := by
  let side := (fst D E).snd'
  let pair := snd D E
  exact filterWithInput (test := fun (p : Edges × List Nat) e =>
    p.2.contains e.1 || p.2.contains e.2) (fst Es Ns)
    (bool_or' (contains side pair.fst') (contains side pair.snd'))

private theorem head_poly : ComputableInPolyTime (fun p : Edges × List Nat => head p.1 p.2) D Ns := by
  let keep := bool_not.comp (contains (fst D N).snd' (snd D N))
  exact filterWithInput (test := fun (p : Edges × List Nat) v => !p.2.contains v)
    (vertices_poly.comp (fst Es Ns)) (keep.of_enc_eq (fun _ => rfl))

private theorem independent_poly : ComputableInPolyTime
    (fun p : Edges × List Nat => independent p.1 p.2) D B := by
  let side := (fst D E).snd'
  let pair := snd D E
  let clear := bool_not.comp (bool_and' (contains side pair.fst') (contains side pair.snd'))
  exact allWithInput (test := fun (p : Edges × List Nat) e =>
    !(p.2.contains e.1 && p.2.contains e.2)) (fst Es Ns) (clear.of_enc_eq (fun _ => rfl))

theorem profile_poly : ComputableInPolyTime (fun p : Edges × List Nat => profile p.1 p.2) D D := by
  have prepare := incident_poly.prod (snd Es Ns)
  exact ((fst Es Ns).prod head_poly).comp prepare

theorem accept_poly : ComputableInPolyTime (fun p : Edges × List Nat => accept p.1 p.2) D O := by
  let Q := encPair D D
  let source := fst D D
  let info := snd D D
  let originalSide := source.snd'
  let pins := info.snd'
  let costs := (length_list N).comp pins
  let sideCount := (length_list N).comp originalSide
  let empty := (listIsEmpty' N).comp pins
  let insufficient := bool_not.comp (unary_le' costs sideCount)
  let notIndependent := bool_not.comp (independent_poly.comp source)
  let screened := bool_or' (bool_or' empty insufficient) notIndependent
  let confirms := beq (pair_minimum_poly.comp info.fst') ((optionSome U).comp costs)
  let finish := ((optionSome P).comp ((Components.drop_poly.comp (source.fst'.prod pins)).prod costs))
  let both := (screened.ite (const none) (confirms.ite finish (const none))).comp (id'.prod profile_poly)
  exact both.of_enc_eq (fun p => by simp [accept,Function.comp_apply,Bool.or_assoc])

theorem probe_poly : ComputableInPolyTime (fun p : Edges × Nat => probe p.1 p.2) A O :=
  accept_poly.comp ((fst Es N).prod Components.neighbors_poly)

private def scan (es : Edges) (seen : Option Packet) (v : Nat) : Option Packet :=
  seen.orElse (fun _ => probe es v)

private theorem scan_poly : ComputableInPolyTime (fun p : (Edges × Option Packet) × Nat =>
    scan p.1.1 p.1.2 p.2) (encPair (encPair Es O) N) O := by
  let Y := encPair Es O
  let data := fst Y N
  let v := snd Y N
  let fallback := probe_poly.comp (data.fst'.prod v)
  have run := optionElimWithInput (body := fun (_ : (Edges × Option Packet) × Nat) q => some q)
    data.snd' fallback ((optionSome P).comp (snd (encPair Y N) P))
  exact run.of_enc_eq (fun p => by cases p.1.2 <;> simp [scan])

private theorem fold_scan (es : Edges) (names : List Nat) (seen : Option Packet) :
    names.foldl (scan es) seen = seen.orElse (fun _ => names.findSome? (probe es)) := by
  induction names generalizing seen with
  | nil => cases seen <;> rfl
  | cons v names ih =>
    rw [List.foldl_cons,ih]
    cases seen with
    | some p => simp [scan]
    | none => cases j : probe es v <;> simp [scan,j]

private theorem probe_bits (es : Edges) (v : Nat) :
    (O (probe es v)).length ≤ 2*(Es es).length+(vertices es).length+2 := by
  cases result : probe es v with
  | none => simp [encOption_none]
  | some q =>
    have rule := accept_rule result
    obtain ⟨pins,eq⟩ := accept_names result
    have bound : q.2 ≤ (vertices es).length := by have charge := rule.charge; omega
    have sub : q.1.Sublist es := by
      rw [eq]
      exact List.filter_sublist
    have bits : (Es q.1).length ≤ (Es es).length := length_encList_sublist E sub
    simp only [encOption_some,List.length_cons,P,length_encPair,encUnary_apply,List.length_replicate]
    omega

theorem extra_poly : ComputableInPolyTime extra Es O := by
  have vertexCount : PolyBounded (fun es => (Es es).length) (fun es => (vertices es).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list N).comp vertices_poly).polyBounded_length
  have space : PolyBounded (fun es => (Es es).length)
      (fun es => 2*(Es es).length+(vertices es).length+2) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add vertexCount).add (.const 2)
  have execute := foldlWith_of_bounded_growth (step := scan)
    (id' (encIn := Es)) vertices_poly (const (encOut := O) none) scan_poly space (fun es seen v _ => by
      cases seen with
      | some q => simp [scan]
      | none => simpa [scan,encOption_none] using probe_bits es v)
  exact execute.of_enc_eq (fun es => by
    rw [fold_scan]
    rfl)

theorem simplify_poly : ComputableInPolyTime simplify Es O := by
  have useOld := optionElimWithInput (body := fun (_ : Edges) q => some q) Neighborhood.simplify_poly
    extra_poly ((optionSome P).comp (snd Es P))
  exact useOld.of_enc_eq (fun es => by cases h : Neighborhood.simplify es <;> simp [simplify,h])

theorem close_poly : ComputableInPolyTime close Es P := run_poly simplify_poly simplify_valid

theorem minimum_poly : ComputableInPolyTime minimum Es (encOption U) := by
  let T := encPair Es P
  let pack := snd Es P
  let count := (fst T U).snd'.snd'
  have value := optionMapWithInput (f := fun (p : Edges × Packet) n => p.2.2+n)
    (Star.minimum_poly.comp pack.fst') (unary_add' count (snd T U))
  let original := Neighborhood.minimum_poly.comp (fst Es P)
  have withFallback := optionElimWithInput (body := fun (_ : Edges × Packet) n => some n)
    value original ((optionSome U).comp (snd T U))
  have result := ((beq pack.snd' (const 0)).ite original withFallback).comp (id'.prod close_poly)
  exact result.of_enc_eq (fun es => by
    by_cases z : (close es).2 = 0 <;> cases h : Star.minimum (close es).1 <;> simp [minimum,z,h])

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let rows := normalized_poly.comp (fst Q N)
  let fixed := singles_poly.comp rows
  let rest := residual_poly.comp (rows.prod fixed)
  have empty : ComputableInPolyTime (fun gs : Groups => gs.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let cost := minimum_poly.comp (edges_poly.comp rest)
  let used := (length_list N).comp (fixed.comp (fst Z U))
  let combined := unary_add' used (snd Z U)
  have compare := binary_le' (unary_to_binary.comp combined) (fst Z U).snd'
  have result := optionMapWithInput (f := fun (q : Input × Nat) n => decide
    ((singles (normalized q.1)).length+n ≤ q.2)) cost compare
  exact (empty.comp rows).ite Neighborhood.within_poly ((pair_only_poly.comp rest).ite result (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood.Crown
