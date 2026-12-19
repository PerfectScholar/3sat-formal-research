import ResidualPhaseChoiceHellyProductGlobalSigned
import ResidualPhaseChoiceHellyProductGlobalFailureNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data)
open Barrier (encData)
open Barrier.Entry (key)

set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary L
private abbrev Vs := encList V
private abbrev T := encList (encPair V V)
private abbrev X := encData
private abbrev C := encCNF
private abbrev Ps := encList R
private abbrev K := encPair V Ps
private abbrev Ks := encList K

private theorem blockers_poly : ComputableInPolyTime (fun p : Data × Choice => blockers p.1 p.2)
    (encPair X V) R := by
  let p := fst (encPair X V) L
  let w := snd (encPair X V) L
  let tested := Anchored.supports_poly.comp (p.fst'.fst'.prod (w.prod p.snd'))
  exact filterWithInput (test := fun (p : Data × Choice) w => !Anchored.supports p.1.1 w p.2)
    (witnesses_poly.comp (fst X V)) (bool_not.comp tested)

private theorem keys_from_poly : ComputableInPolyTime keys T Vs :=
  (AutarkyProfile.dedup_poly V).comp (map (fst V V))

private theorem block_from_poly : ComputableInPolyTime (fun p : Tagged × Choice => block p.1 p.2)
    (encPair T V) Vs := by
  let args := fst (encPair T V) (encPair V V)
  let item := snd (encPair T V) (encPair V V)
  have kept := filterWithInput (test := fun (p : Tagged × Choice) a => a.1 == p.2)
    (fst T V) (beq item.fst' args.snd')
  exact (map (snd V V)).comp kept

private theorem profiles_poly : ComputableInPolyTime (fun p : Data × Choice => profiles p.1 p.2)
    (encPair X V) Ps := by
  let blockNames := block_from_poly.comp ((tagged_poly.comp (fst X V)).prod (snd X V))
  let p := fst (encPair X V) V
  let a := snd (encPair X V) V
  have all := mapWithInput (f := fun (p : Data × Choice) a => blockers p.1 a) blockNames
    (blockers_poly.comp (p.fst'.prod a))
  exact (AutarkyProfile.dedup_poly R).comp all

theorem book_poly : ComputableInPolyTime book X Ks :=
  mapWithInput (f := fun (d : Data) k => (k,profiles d k)) (keys_from_poly.comp tagged_poly)
    ((snd X V).prod profiles_poly)

theorem binary_profiles_poly : ComputableInPolyTime binaryProfiles X B := by
  let r := snd X K
  exact allWithInput (test := fun (_ : Data) r => decide (r.2.length ≤ 2)) book_poly
    (unary_le' ((length_list R).comp r.snd') (const (encOut := encUnary) 2))

private theorem read_poly : ComputableInPolyTime (fun p : List Profile × Bool => read p.1 p.2)
    (encPair Ps B) R := by
  let ps := fst Ps B
  let bit := snd Ps B
  let first := (headD (encA := R) (encL := Ps) []).comp ps
  have second : ComputableInPolyTime (fun p : List Profile × Bool => p.1[1]?.getD [])
      (encPair Ps B) R := listGetDWithInput ps (const 1) []
  let active := bool_and' bit (unary_lt' (const (encOut := encUnary) 1) ((length_list R).comp ps))
  apply (active.ite second first).of_enc_eq
  rintro ⟨xs,b⟩
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> cases b <;> rfl

private theorem literals_poly : ComputableInPolyTime (fun p : Lit × Class => literals p.1 p.2)
    (encPair L K) R := by
  let args := fst (encPair L K) B
  let b := snd (encPair L K) B
  let profile := read_poly.comp (args.snd'.snd'.prod b)
  have kept := filterWithInput (test := fun (p : Lit × Class) b => (read p.2.2 b).contains p.1)
    (const (encOut := encList B) [false,true]) (contains profile args.fst')
  let name := Barrier.Entry.key_poly.comp args.snd'.fst'
  exact mapWithInput (f := fun (p : Lit × Class) b => (key p.2.1,b)) kept (name.prod b)

private theorem clause_poly : ComputableInPolyTime (fun p : Data × Lit => clause p.1 p.2)
    (encPair X L) R := by
  let args := fst (encPair X L) K
  let r := snd (encPair X L) K
  exact flatMapWithInput (f := fun (p : Data × Lit) r => literals p.2 r) (book_poly.comp (fst X L))
    (literals_poly.comp (args.snd'.prod r))

theorem signed_poly : ComputableInPolyTime signed X C :=
  mapWithInput (f := clause) witnesses_poly clause_poly

def guarded (d : Data) : Option (CNF Nat) :=
  if shape d (tagged d) && binaryProfiles d then some (signed d) else none

theorem guarded_exact {d : Data} {f : CNF Nat} (hit : guarded d = some f) :
    f.Satisfiable ↔ (compile d).Satisfiable := by
  unfold guarded at hit
  split at hit
  · next yes =>
    have eq := Option.some.inj hit
    subst f
    have ⟨shapeHere,small⟩ := Bool.and_eq_true_iff.mp yes
    exact signed_global shapeHere small
  · contradiction

theorem guarded_poly : ComputableInPolyTime guarded X (encOption C) :=
  (bool_and' (shape_poly.comp (id'.prod tagged_poly)) binary_profiles_poly).ite
    ((optionSome C).comp signed_poly) (const none)

attribute [local irreducible] signed Barrier.DistinctEntry.reduceDistinct

theorem signed_image_poly : ComputableInPolyTime
    (fun f : CNF Nat => signed (Barrier.DistinctEntry.reduceDistinct f)) C C :=
  signed_poly.comp Barrier.DistinctEntry.reduce_distinct_poly

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

