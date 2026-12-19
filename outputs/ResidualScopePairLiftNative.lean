import ResidualScopePairLift
import ResidualScopeConsistencyNative

namespace CanonicalResidual.ScopePairLift

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word)

private abbrev C := encCNF
private abbrev O := encOption encBool
private abbrev N := encList encNat
private abbrev W := encList encBool
private abbrev WS := encList W
private abbrev T := encPair N WS
private abbrev TS := encList T
private abbrev P := encPair T T
private abbrev J := encPair P (encPair W W)

theorem names_poly : ComputableInPolyTime (fun p : Table × Table => names p.1 p.2) P N :=
  (AutarkyProfile.dedup_poly encNat).comp (listAppend' (fst T T).fst' (snd T T).fst')

private theorem mergedValue_poly :
    ComputableInPolyTime (fun p : ((Table × Table) × (Word × Word)) × Nat =>
      mergedValue p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) (encPair J encNat) encBool := by
  let p := fst J encNat
  let x := snd J encNat
  let left := p.fst'.fst'.fst'
  let right := p.fst'.snd'.fst'
  let a := SameScopeTrim.value_poly.comp ((left.prod p.snd'.fst').prod x)
  let b := SameScopeTrim.value_poly.comp ((right.prod p.snd'.snd').prod x)
  exact (contains left x).ite a b

theorem mergeWord_poly :
    ComputableInPolyTime (fun p : (Table × Table) × (Word × Word) =>
      mergeWord p.1.1 p.1.2 p.2.1 p.2.2) J W :=
  mapWithInput (f := fun (p : (Table × Table) × (Word × Word)) v =>
    mergedValue p.1.1 p.1.2 p.2.1 p.2.2 v)
    (names_poly.comp (fst P (encPair W W))) mergedValue_poly

theorem fuse_poly : ComputableInPolyTime (fun p : Table × Table => fuse p.1 p.2) P T := by
  let A := encPair P W
  let current := fst A W
  let joined := current.fst'.prod (current.snd'.prod (snd A W))
  let rows := (fst P W).snd'.snd'
  let kept := filterWithInput (test := fun (p : (Table × Table) × Word) z =>
    ScopeConsistency.agrees p.1.1 p.1.2 p.2 z) rows (ScopeConsistency.agrees_poly.comp joined)
  let combined := mapWithInput (f := fun (p : (Table × Table) × Word) z => mergeWord p.1.1 p.1.2 p.2 z)
    kept (mergeWord_poly.comp joined)
  exact names_poly.prod (flatMapWithInput (f := fun (p : Table × Table) w =>
    (p.2.2.filter (ScopeConsistency.agrees p.1 p.2 w)).map (mergeWord p.1 p.2 w)) (fst T T).snd' combined)

private abbrev I := encPair T encUnary

private theorem tailJoins_poly :
    ComputableInPolyTime (fun p : Tables × (Table × Nat) => tailJoins p.1 p.2) (encPair TS I) TS := by
  let A := encPair TS I
  let entry := snd TS I
  let tail := listDropWithInput (fst TS I) (unary_add' entry.snd' (const 1))
  let input := ((fst A T).snd'.fst').prod (snd A T)
  exact mapWithInput (f := fun (p : Tables × (Table × Nat)) t => fuse p.2.1 t) tail (fuse_poly.comp input)

theorem lift_poly : ComputableInPolyTime lift TS TS :=
  listAppend' id' (flatMapWithInput (f := tailJoins) (zipIdx T) tailJoins_poly)

theorem reject_poly : ComputableInPolyTime reject TS encBool := by
  let dead := anyWithInput (test := fun (_ : Tables) (t : Table) => t.2.isEmpty) id'
    ((listIsEmpty' W).comp (snd TS T).snd')
  exact dead.comp (ScopeConsistency.close_poly.comp lift_poly)

def attempt (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f && reject (ScopeConsistency.tables f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i yes
    obtain rfl := Option.some.inj hit
    obtain ⟨shape,ans⟩ := Bool.and_eq_true_iff.mp yes
    have width : ∀ r ∈ f, r.length ≤ 3 := by
      simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using shape
    have bad : ¬ f.Satisfiable := fun ⟨a,model⟩ =>
      reject_sound ans a ((ScopeConsistency.tables_exact width a).mpr model)
    simp [bad]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime NAE.SharedSelectors.widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact (bool_and' width (reject_poly.comp ScopeConsistency.tables_poly)).ite (const (some false)) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopeConsistency.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases earlier : attempt f with
  | none => exact ScopeConsistency.run_exact (by simpa [run,earlier] using hit)
  | some _ => exact attempt_exact (earlier.trans (by simpa [run,earlier] using hit))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopeConsistency.run_poly
    ((optionSome encBool).comp (snd C encBool))).of_enc_eq (fun f => by cases h : attempt f <;> simp [run,h])

end CanonicalResidual.ScopePairLift
