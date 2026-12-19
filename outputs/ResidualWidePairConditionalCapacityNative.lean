import ResidualWidePairConditionalCapacity
import ResidualWidePairCachedDenialsNative
import ResidualWidePairCachedDenialsBudget

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (candidates denial)
open CachedDenials (key keys viable viable_poly keys_poly)

set_option maxHeartbeats 1850000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev W := encList C
private abbrev O := GuardImplicationTable.encOracle
private abbrev FO := encPair C O
private abbrev Q := encPair FO R
private abbrev J := encPair R (encOption C)
private abbrev Js := encList J
private abbrev OB := encOption B

theorem residual_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => residual p.1 p.2)
    (encPair C R) C := by
  have switch : ComputableInPolyTime denial R R := map ((fst N B).prod (bool_not.comp (snd N B)))
  exact WidePairSupport.unitPrep_poly.comp (SemanticSupport.FloodClosure.restrictList_poly.comp
    ((fst C R).prod (switch.comp (snd C R))))

private theorem frame_poly : ComputableInPolyTime (fun f : CNF Nat => GuardImplicationTable.build
    (ImplicationCover.base f)) C O :=
  GuardImplicationTable.build_poly.comp (filter (unary_le' (length_list L) (const 2)))

attribute [local irreducible] residual viable

theorem stage_poly : ComputableInPolyTime (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat =>
    stage p.1.1 p.1.2 p.2) Q J := by
  let header := fst FO R
  let clause := snd FO R
  have alive : ComputableInPolyTime (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat =>
      viable p.1.2 p.2) Q B := viable_poly.comp (header.snd'.prod clause)
  have input : ComputableInPolyTime (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat =>
      (p.1.1,p.2)) Q (encPair C R) := header.fst'.prod clause
  have finish := (optionSome C).comp (residual_poly.comp input)
  unfold stage
  exact clause.prod (ite' alive finish (const none))

theorem jobs_poly : ComputableInPolyTime jobs C Js := by
  have mp := mapWithInput (f := fun (p : CNF Nat × GuardImplicationTable.Oracle) q => stage p.1 p.2 q)
    (keys_poly.comp (fst C O)) stage_poly
  exact (mp.comp (id'.prod frame_poly)).of_enc_eq (fun _ => rfl)

private theorem optionalList_poly : ComputableInPolyTime (Option.toList (α := CNF Nat)) (encOption C) W := by
  let x := snd (encOption C) C
  refine (optionElimWithInput (body := fun (_ : Option (CNF Nat)) f => [f]) id' (const [])
    (cons' x (const []))).of_enc_eq ?_
  intro f
  cases f <;> rfl

theorem worlds_poly : ComputableInPolyTime worlds Js W := by
  have gather := flatMapWithInput (f := fun (_ : Jobs) (j : Job) => j.2.toList)
    id' (optionalList_poly.comp (snd Js J).snd')
  exact ((AutarkyProfile.dedup_poly C).comp gather).of_enc_eq
    (fun xs => by rw [worlds,List.filterMap_eq_flatMap_toList]; rfl)

theorem refutes_poly : ComputableInPolyTime refutes C B :=
  beq Capacity.inspect_poly (const (encOut := OB) (some false))

theorem negative_poly : ComputableInPolyTime negative Js W :=
  (filter refutes_poly).comp worlds_poly

theorem responds_poly : ComputableInPolyTime (fun p : List (CNF Nat) × Job => responds p.1 p.2)
    (encPair W J) B := by
  let H := encPair W J
  let input := fst H C
  let x := snd H C
  refine (optionElimWithInput (body := fun (p : List (CNF Nat) × Job) f => p.1.contains f)
    (snd W J).snd' (const true) (contains input.fst' x)).of_enc_eq ?_
  rintro ⟨book,p,loaded⟩
  cases loaded <;> rfl

theorem hits_poly : ComputableInPolyTime hits C C := by
  have kept := filterWithInput (test := fun (p : List (CNF Nat) × Jobs) j => responds p.1 j)
    (snd W Js) (responds_poly.comp ((fst (encPair W Js) J).fst'.prod (snd (encPair W Js) J)))
  have compress := (map (fst R (encOption C))).comp
    (kept.comp (negative_poly.prod (id' : ComputableInPolyTime id Js Js)))
  exact (compress.comp jobs_poly).of_enc_eq (fun _ => rfl)

theorem learned_poly : ComputableInPolyTime learned C C := by
  have deck : ComputableInPolyTime candidates C C :=
    (ConsequenceClosure.shortWords_poly L 2).comp GuardImplicationTable.vertices_poly
  let K := encPair C C
  have query := contains (fst K R).snd' (CachedDenials.key_poly.comp (snd K R))
  have restore := filterWithInput (test := fun (p : CNF Nat × CNF Nat) q => p.2.contains (key q))
    (deck.comp (fst C C)) query
  exact restore.comp (id'.prod hits_poly)

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' learned_poly

theorem afterLearn_poly (k cap : Nat) : ComputableInPolyTime (afterLearn k cap) C OB := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Capacity.inspect_poly (TwoWideBinaryClosure.Cached.decideCNF_poly k cap)
    ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold afterLearn
  cases Capacity.inspect f <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let pass := (optionSome B).comp (snd C B)
  let fallback := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    ((afterLearn_poly k cap).comp enrich_poly) (CachedDenials.afterInspect_poly k cap) pass
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Capacity.inspect_poly fallback pass).of_enc_eq ?_
  intro f
  let x := Capacity.inspect f
  let y := afterLearn k cap (enrich f)
  let z := CachedDenials.afterInspect k cap f
  change OB (x.orElse fun _ => y.orElse fun _ => z) = OB (x.elim (y.elim z some) some)
  cases x <;> cases y <;> rfl

theorem unique_worlds_bound (f : CNF Nat) :
    (worlds (jobs f)).length ≤ 1 + 2 * f.numVars ^ 2 :=
  (worlds_bound f).trans (CachedDenials.keys_bound f)

end CanonicalResidual.WidePairSupport.ConditionalCapacity
