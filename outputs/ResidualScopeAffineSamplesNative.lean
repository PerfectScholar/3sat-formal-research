import ResidualScopeAffineBoard
import ResidualScopePairLiftNative

namespace CanonicalResidual.ScopeAffineSamples

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopeConsistency (Tables Names Word)
open SameScopeTrim (Table value)
open PhaseJoin.AffineRows (encEqn encSystem)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev O := encOption encBool
private abbrev NS := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev T := encPair NS WS
private abbrev TS := encList T
private abbrev P := encPair T T
private abbrev Q := encPair W W
private abbrev QS := encList Q

theorem shared_poly :
    ComputableInPolyTime (fun p : Table × Table => ScopePairLift.shared p.1 p.2) P NS :=
  filterWithInput (test := fun (p : Table × Table) v => p.2.1.contains v) (fst T T).fst'
    (contains (fst P N).snd'.fst' (snd P N))

private theorem signature_poly :
    ComputableInPolyTime (fun p : (Table × Names) × Word => ScopePairLift.signature p.1.1 p.1.2 p.2)
      (encPair (encPair T NS) W) W := by
  let A := encPair T NS
  let X := encPair A W
  let p := fst X N
  let key := p.fst'.fst'.fst'
  let row := p.snd'
  exact mapWithInput (f := fun (p : (Table × Names) × Word) v => value p.1.1.1 p.2 v)
    (fst A W).snd' (SameScopeTrim.value_poly.comp ((key.prod row).prod (snd X N)))

theorem stamp_poly : ComputableInPolyTime (fun p : Table × Names => stamp p.1 p.2)
    (encPair T NS) QS :=
  mapWithInput (f := fun (p : Table × Names) w => (ScopePairLift.signature p.1 p.2 w,w))
    (fst T NS).snd' (signature_poly.prod (snd (encPair T NS) W))

private theorem arm_poly : ComputableInPolyTime (fun p : List Stamped × List Stamped => arm p.1 p.2)
    (encPair QS QS) QS := by
  let A := encPair QS QS
  let X := encPair A Q
  let ctx := fst X Q
  let keep := beq (snd X Q).fst' ctx.snd'.fst'
  let found := findWithInput (test := fun (p : (List Stamped × List Stamped) × Stamped) q => q.1 == p.2.1)
    (fst A Q).snd' keep
  let result := cons' (ctx.snd'.snd'.prod (snd X Q).snd') (const [])
  let flat := optionElimWithInput
    (body := fun (p : (List Stamped × List Stamped) × Stamped) (q : Stamped) => [(p.2.2,q.2)])
    found (const []) result
  have one : ComputableInPolyTime (fun p : (List Stamped × List Stamped) × Stamped =>
      ((leader p.2.1 p.1.2).map fun q => (p.2.2,q.2)).toList) X QS :=
    flat.of_enc_eq (fun p => by
      change _ = QS ((leader p.2.1 p.1.2).elim [] (fun q => [(p.2.2,q.2)]))
      cases leader p.2.1 p.1.2 <;> rfl)
  exact (flatMapWithInput (fst QS QS) one).of_enc_eq (fun p => by
    rw [arm,List.filterMap_eq_flatMap_toList])

private theorem corners_poly : ComputableInPolyTime (fun p : Table × Table => corners p.1 p.2) P QS := by
  let x := stamp_poly.comp ((fst T T).prod shared_poly)
  let y := stamp_poly.comp ((snd T T).prod shared_poly)
  let swap := (snd W W).prod (fst W W)
  exact listAppend' (arm_poly.comp (x.prod y)) ((map swap).comp (arm_poly.comp (y.prod x)))

theorem sample_poly : ComputableInPolyTime (fun p : Table × Table => sample p.1 p.2) P T :=
  ScopePairLift.names_poly.prod (mapWithInput (f := fun (p : Table × Table) q =>
    ScopePairLift.mergeWord p.1 p.2 q.1 q.2) corners_poly ScopePairLift.mergeWord_poly)

private abbrev I := encPair T U

private theorem tailSamples_poly :
    ComputableInPolyTime (fun p : Tables × (Table × Nat) => tailSamples p.1 p.2) (encPair TS I) TS := by
  let X := encPair TS I
  let suffix := listDropWithInput (fst TS I) (unary_add' (snd TS I).snd' (const 1))
  let pair := (fst X T).snd'.fst'.prod (snd X T)
  exact mapWithInput (f := fun (p : Tables × (Table × Nat)) t => sample p.2.1 t) suffix (sample_poly.comp pair)

theorem pairSamples_poly : ComputableInPolyTime pairSamples TS TS :=
  listAppend' id' (flatMapWithInput (f := tailSamples) (zipIdx T) tailSamples_poly)

private theorem visible_poly : ComputableInPolyTime visible N N := binary_mul' (const 2) id'

private theorem coefficient_poly :
    ComputableInPolyTime (fun p : Nat × Nat => coefficient p.1 p.2) (encPair U U) N :=
  binary_add' (binary_mul' (const 2) (binary_pair' (unary_to_binary.comp (fst U U))
    (unary_to_binary.comp (snd U U)))) (const 1)

private theorem makeEq (b : Bool) :
    ComputableInPolyTime (fun vs : List Nat => AffineEquation.mk vs b) NS encEqn := by fun_prop

private theorem equationAt_poly :
    ComputableInPolyTime (fun p : (Table × Nat) × Nat => equationAt p.1.1 p.1.2 p.2)
      (encPair I N) encEqn := by
  let X := encPair I N
  let E := encPair W U
  let p := fst X E
  let v := (snd I N)
  let w := (snd X E).fst'
  let valid := SameScopeTrim.value_poly.comp ((p.fst'.fst'.fst'.prod w).prod p.snd')
  let offered := (zipIdx W).comp (fst I N).fst'.snd'
  let selected := filterWithInput
    (test := fun (p : (Table × Nat) × Nat) (row : Word × Nat) => value p.1.1.1 row.1 p.2)
    offered valid
  let fields := coefficient_poly.comp (p.fst'.snd'.prod (snd X E).snd')
  let tags := mapWithInput (f := fun (p : (Table × Nat) × Nat) (row : Word × Nat) => coefficient p.1.2 row.2)
    selected fields
  exact ((makeEq false).comp (cons' (visible_poly.comp v) tags)).of_enc_eq
    (fun _ => by simp [equationAt,positions,List.map_map,Function.comp_def])

private theorem block_poly : ComputableInPolyTime (fun p : Table × Nat => block p.1 p.2) I encSystem := by
  let E := encPair W U
  let t := fst T U
  let available := (zipIdx W).comp t.snd'
  let ids := mapWithInput (f := fun (p : Table × Nat) (r : Word × Nat) => coefficient p.2 r.2) available
    (coefficient_poly.comp ((fst I E).snd'.prod (snd I E).snd'))
  let head := (makeEq true).comp ids
  let body := mapWithInput (f := fun (p : Table × Nat) v => equationAt p.1 p.2 v) t.fst' equationAt_poly
  exact (cons' head body).of_enc_eq (fun p => by
    apply congrArg encSystem
    change block p.1 p.2 = ⟨p.1.2.zipIdx.map (fun r => coefficient p.2 r.2),true⟩ ::
      p.1.1.map (equationAt p.1 p.2)
    simp only [block,positions,List.filter_true,List.map_map,Function.comp_def])

theorem board_poly : ComputableInPolyTime board TS encSystem :=
  flatMapWithInput (f := fun (_ : Tables) (p : Table × Nat) => block p.1 p.2) (zipIdx T)
    (block_poly.comp (snd TS I))

theorem refutes_poly : ComputableInPolyTime refutes TS B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp (board_poly.comp pairSamples_poly))

def attempt (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f && refutes (ScopeConsistency.tables f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i good
    have ⟨shape,dead⟩ := Bool.and_eq_true_iff.mp good
    have width : ∀ r ∈ f, r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using shape
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,model⟩
      exact refutes_sound dead a ((ScopeConsistency.tables_exact width a).mpr model)
    obtain rfl := Option.some.inj hit
    simp [no]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime NAE.SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact (bool_and' width (refutes_poly.comp ScopeConsistency.tables_poly)).ite (const (some false)) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopePairLift.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases earlier : attempt f with
  | none => exact ScopePairLift.run_exact (by simpa [run,earlier] using hit)
  | some _ => exact attempt_exact (earlier.trans (by simpa [run,earlier] using hit))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopePairLift.run_poly
    ((optionSome encBool).comp (snd C encBool))).of_enc_eq
    (fun f => by cases h : attempt f <;> simp [run,h])

end CanonicalResidual.ScopeAffineSamples
