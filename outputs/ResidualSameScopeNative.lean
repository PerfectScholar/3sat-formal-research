import ResidualSameScopeCache
import ResidualChoicePairMergeNative
import ResidualHornOrientationNative

namespace CanonicalResidual.SameScopeTrim

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open ProjectionWidth.ChoiceBipartite.SideProjection

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encList encNat
private abbrev W := encList encBool
private abbrev WS := encList W
private abbrev T := encPair N WS
private abbrev E := encPair R T
private abbrev EC := encList E
private abbrev P := encPair T (encPair R R)

private theorem scope_poly : ComputableInPolyTime scope R N :=
  map (fst encNat encBool)

private theorem namesSubset_poly :
    ComputableInPolyTime (fun p : Names × Names => p.1.all p.2.contains) (encPair N N) encBool := by
  let input := encPair N N
  have present : ComputableInPolyTime (fun p : (Names × Names) × Nat => p.1.2.contains p.2)
      (encPair input encNat) encBool := contains (fst input encNat).snd' (snd input encNat)
  exact allWithInput (test := fun (p : Names × Names) x => p.2.contains x) (fst N N) present

private theorem equalScope_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => equalScope p.1 p.2)
      (encPair R R) encBool := by
  let a := scope_poly.comp (fst R R)
  let b := scope_poly.comp (snd R R)
  exact bool_and' (namesSubset_poly.comp (a.prod b)) (namesSubset_poly.comp (b.prod a))

private theorem group_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => group p.1 p.2)
      (encPair C R) C := by
  let viewed := encPair C R
  have test : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat => equalScope p.1.2 p.2)
      (encPair viewed R) encBool :=
    equalScope_poly.comp ((fst viewed R).snd'.prod (snd viewed R))
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) s => equalScope p.2 s)
    (fst C R) test

theorem value_poly :
    ComputableInPolyTime (fun p : (Names × List Bool) × Nat => value p.1.1 p.1.2 p.2)
      (encPair (encPair N W) encNat) encBool := by
  let names := (fst (encPair N W) encNat).fst'
  let bits := (fst (encPair N W) encNat).snd'
  let index := idxOfWithInput names (snd (encPair N W) encNat)
  exact listGetDWithInput bits index false

private theorem permitted_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Names) × List Bool => p.1.1.eval (value p.1.2 p.2))
      (encPair (encPair C N) W) encBool := by
  let input := encPair (encPair C N) W
  let arg := fst input encNat
  let selected := arg.fst'.snd'.prod arg.snd'
  have lookup := value_poly.comp (selected.prod (snd input encNat))
  exact CNF.computableInPolyTime_eval (encV := encNat)
    (σ := fun p : (CNF Nat × Names) × List Bool => value p.1.2 p.2)
    (fst (encPair C N) W).fst' lookup

private theorem table_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => table p.1 p.2) (encPair C R) T := by
  let index := scope_poly.comp (snd C R)
  let records := filterWithInput
    (test := fun (p : CNF Nat × Names) w => p.1.eval (value p.2 w))
    (const words) permitted_poly
  exact index.prod (records.comp (group_poly.prod index))

private theorem consequence_poly :
    ComputableInPolyTime (fun p : Table × Clause Nat => consequence p.1 p.2)
      (encPair T R) encBool := by
  let input := encPair T R
  let per := encPair input W
  let arg := fst per encNat
  let combined := arg.fst'.fst'.fst'.prod arg.snd'
  have lookup := value_poly.comp (combined.prod (snd per encNat))
  have yes := Clause.computableInPolyTime_eval (encV := encNat)
    (σ := fun p : (Table × Clause Nat) × List Bool => value p.1.1.1 p.2)
    (fst input W).snd' lookup
  exact allWithInput (test := fun (p : Table × Clause Nat) w => p.2.eval (value p.1.1 w))
    (fst T R).snd' yes

private theorem drop_poly :
    ComputableInPolyTime (fun p : Clause Nat × Lit => drop p.1 p.2) (encPair R L) R := by
  let fresh := snd (encPair R L) L
  let banned := (fst (encPair R L) L).snd'
  have ok : ComputableInPolyTime (fun p : (Clause Nat × Lit) × Lit => p.2 != p.1.2)
      (encPair (encPair R L) L) encBool := bool_not.comp (beq fresh banned)
  exact filterWithInput (test := fun (p : Clause Nat × Lit) l => l != p.2) (fst R L) ok

private theorem tryDrop_poly :
    ComputableInPolyTime (fun p : Table × (Clause Nat × Lit) => tryDrop p.1 p.2.1 p.2.2)
      (encPair T (encPair R L)) R := by
  let curr := snd T (encPair R L)
  let shorter := drop_poly.comp curr
  let checked := consequence_poly.comp ((fst T (encPair R L)).prod shorter)
  exact checked.ite shorter curr.fst'

theorem sweep_poly (k : Nat) :
    ComputableInPolyTime (fun p : Table × (Clause Nat × Clause Nat) => sweep p.1 k p.2.1 p.2.2)
      P R := by
  let t := fst T (encPair R R)
  let state := snd T (encPair R R)
  let todo := state.fst'
  let curr := state.snd'
  induction k with
  | zero => exact curr
  | succ k ih =>
    let empty := (listIsEmpty' L).comp todo
    let first := listHeadDWithInput todo (const ((0,false) : Lit))
    let next := tryDrop_poly.comp (t.prod (curr.prod first))
    let rest := (listTail L).comp todo
    exact (empty.ite curr (ih.comp (t.prod (rest.prod next)))).of_enc_eq
      (fun ⟨_,⟨ls,_⟩⟩ => by cases ls <;> rfl)

private theorem headOfScope_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => headOfScope p.1 p.2) (encPair C R) R := by
  let input := encPair C R
  let same := equalScope_poly.comp ((fst input R).snd'.prod (snd input R))
  let first := findWithInput (test := fun (p : CNF Nat × Clause Nat) s => equalScope p.2 s)
    (fst C R) same
  exact optionGetDWithInput first (snd C R)

theorem cache_poly : ComputableInPolyTime cache C EC := by
  let chosen := mapWithInput (f := headOfScope) (id' (encIn := C)) headOfScope_poly
  let unique := (AutarkyProfile.dedup_poly R).comp chosen
  let packet := (snd C R).prod table_poly
  exact mapWithInput (f := fun f r => (r,table f r)) unique packet

private theorem fetch_poly :
    ComputableInPolyTime (fun p : Cache × Clause Nat => fetch p.1 p.2) (encPair EC R) T := by
  let input := encPair EC R
  let entry := snd input E
  let ready := equalScope_poly.comp ((fst input E).snd'.prod entry.fst')
  have same : ComputableInPolyTime (fun p : (Cache × Clause Nat) × Entry => equalScope p.1.2 p.2.1)
      (encPair input E) encBool := ready.of_enc_eq (fun _ => rfl)
  let first := findWithInput (test := fun (p : Cache × Clause Nat) (e : Entry) => equalScope p.2 e.1)
    (fst EC R) same
  exact (optionElimWithInput (body := fun _ v => v.2) first (const ([],[]))
    (snd input E).snd').of_enc_eq (fun p => by
      cases h : p.1.find? (fun item => equalScope p.2 item.1) <;> simp [fetch,h])

private theorem fromTable_poly :
    ComputableInPolyTime (fun p : Cache × Clause Nat => fromTable (fetch p.1 p.2) p.2)
      (encPair EC R) R := by
  let seed := (AutarkyProfile.dedup_poly L).comp (snd EC R)
  exact (sweep_poly 3).comp (fetch_poly.prod (seed.prod seed))

theorem cachedLowered_poly : ComputableInPolyTime cachedLowered C C := by
  let env := encPair C EC
  let per := fromTable_poly.comp ((fst env R).snd'.prod (snd env R))
  have lowered := mapWithInput (f := fun (p : CNF Nat × Cache) r => fromTable (fetch p.2 r) r)
    (fst C EC) per
  exact lowered.comp (id'.prod cache_poly)

theorem endStage_poly : ComputableInPolyTime endStage C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) PairReadback.terminal_poly
    Orientation.decideHorn_poly ((optionSome encBool).comp (snd C encBool))).of_enc_eq (fun f => by
      cases h : PairReadback.terminal f <;> simp [endStage,h])

theorem run_poly : ComputableInPolyTime run C (encOption encBool) := by
  have width : ComputableInPolyTime NAE.SharedSelectors.widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact width.ite (endStage_poly.comp cachedLowered_poly) (const none)

theorem compare_scopes_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => equalScope p.1 p.2) (encPair R R) encBool :=
  equalScope_poly

theorem fetch_cached_poly :
    ComputableInPolyTime (fun p : Cache × Clause Nat => fetch p.1 p.2) (encPair EC R) T :=
  fetch_poly

theorem table_consequence_poly :
    ComputableInPolyTime (fun p : Table × Clause Nat => consequence p.1 p.2) (encPair T R) encBool :=
  consequence_poly

theorem afterRecover_poly : ComputableInPolyTime afterRecover C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => run g) PairReadback.recover_poly
    (const none) (run_poly.comp (snd C C))).of_enc_eq (fun f => by
      cases h : PairReadback.recover f <;> simp [afterRecover,h])

end CanonicalResidual.SameScopeTrim

#print axioms CanonicalResidual.SameScopeTrim.sweep_poly
