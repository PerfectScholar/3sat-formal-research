import ResidualPhaseChoiceHellyProductGlobalFailure

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data)
open Barrier (encData)

set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary L
private abbrev VV := encList V
private abbrev T := encList (encPair V V)
private abbrev D := encPair R encUnary
private abbrev C := encCNF
private abbrev X := encData

theorem pool_poly : ComputableInPolyTime pool X VV :=
  (AutarkyProfile.dedup_poly V).comp (snd (encPair T D) (encPair T VV)).snd'

theorem witnesses_poly : ComputableInPolyTime witnesses X R :=
  (AutarkyProfile.dedup_poly L).comp (fst (encPair T D) (encPair T VV)).snd'.fst'

private theorem missing_poly : ComputableInPolyTime (fun p : Data × Lit => missing p.1 p.2)
    (encPair X L) R := by
  let args := fst (encPair X L) V
  let a := snd (encPair X L) V
  have blocked := bool_not.comp (Anchored.supports_poly.comp (args.fst'.fst'.prod (args.snd'.prod a)))
  have fail := filterWithInput (test := fun (p : Data × Lit) a => !Anchored.supports p.1.1 p.2 a)
    (pool_poly.comp (fst X L)) blocked
  exact (map (Barrier.Entry.key_poly.prod (const (encOut := B) true))).comp fail

private theorem forbidden_poly : ComputableInPolyTime (fun p : Data × Choice => forbidden p.1 p.2)
    (encPair X V) VV := by
  let args := fst (encPair X V) V
  let b := snd (encPair X V) V
  have denied := bool_not.comp (coherent_choices_poly.comp (args.fst'.snd'.fst'.prod (args.snd'.prod b)))
  exact filterWithInput (test := fun (p : Data × Choice) b => !ChoiceHelly.coherent p.1.2.1 p.2 b)
    (pool_poly.comp (fst X V)) denied

private theorem denied_pair_poly : ComputableInPolyTime (fun p : Choice × Choice => deniedPair p.1 p.2)
    (encPair V V) R := by
  let lit := Barrier.Entry.key_poly.prod (const (encOut := B) false)
  exact cons' (lit.comp (fst V V)) (cons' (lit.comp (snd V V)) (const (encOut := R) []))

private theorem binary_poly : ComputableInPolyTime binary X C := by
  let args := fst (encPair X V) V
  let b := snd (encPair X V) V
  have row := denied_pair_poly.comp (args.snd'.prod b)
  have block := mapWithInput (f := fun (p : Data × Choice) b => deniedPair p.2 b) forbidden_poly row
  exact flatMapWithInput (f := fun (d : Data) a => (forbidden d a).map (deniedPair a)) pool_poly block

private theorem demands_poly : ComputableInPolyTime demands X C :=
  mapWithInput (f := missing) witnesses_poly missing_poly

theorem compile_poly : ComputableInPolyTime compile X C :=
  listAppend' binary_poly demands_poly

def hardCNF (f : CNF Nat) : CNF Nat := toThreeSAT (compile (Barrier.DistinctEntry.reduceDistinct f))

theorem hard_cnf_exact (f : CNF Nat) : hardCNF f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (mem_ThreeSAT_toThreeSAT_iff _).trans (hard_image_exact f)

theorem hard_cnf_width (f : CNF Nat) : ∀ r ∈ hardCNF f,r.length ≤ 3 := by
  intro r hr
  obtain ⟨s,used,rfl⟩ := List.mem_map.mp hr
  simpa using CNF.length_le_three_of_mem_to3CNF used

attribute [local irreducible] compile Barrier.DistinctEntry.reduceDistinct toThreeSAT

theorem hard_cnf_poly : ComputableInPolyTime hardCNF C C := by
  have first : ComputableInPolyTime (fun f => compile (Barrier.DistinctEntry.reduceDistinct f)) C C :=
    compile_poly.comp Barrier.DistinctEntry.reduce_distinct_poly
  exact computableInPolyTime_toThreeSAT.comp first

attribute [local irreducible] hardCNF

theorem P_eq_NP_of_global_image_solver (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve C B)
    (exact : ∀ f, solve (hardCNF f) = true ↔ (hardCNF f).Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => solve (hardCNF f))
    (time.comp hard_cnf_poly) _ enc
  intro f
  exact (exact f).trans ((and_iff_right (hard_cnf_width f)).symm.trans (hard_cnf_exact f))

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure

