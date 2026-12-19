import ResidualScopeInterfaceMerge
import ResidualSameScopeNative

namespace CanonicalResidual.ScopeInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encList encNat
private abbrev W := encList encBool
private abbrev T := encPair N (encList W)
private abbrev B := encPair encBool encBool
private abbrev M := encList B
private abbrev K := encPair encNat encNat
private abbrev I := encPair K encNat
private abbrev P := encPair I (encPair M M)
private abbrev PS := encList P
private abbrev E := ParityReach.encEdge
private abbrev ES := ParityReach.encEdges
private abbrev S := encPair (encPair T I) encBool
private abbrev Z := encPair S B

private theorem inputPair_poly :
    ComputableInPolyTime (fun p : Key => inputPair p.1 p.2) K K := by
  let a := fst encNat encNat
  let b := snd encNat encNat
  exact ((binary_lt' b a).ite (b.prod a) id').of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2 <;> simp [inputPair,h,Nat.lt_of_not_ge,Nat.not_lt.mpr])

private theorem tests_poly :
    ComputableInPolyTime (fun p : (((Table × Index) × Bool) × Phase) × List Bool =>
      tests p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair Z W) encBool := by
  let given := fst Z W
  let w := snd Z W
  let i := given.fst'.fst'.snd'
  let ns := given.fst'.fst'.fst'.fst'
  let expected := given.snd'
  let out := given.fst'.snd'
  let assign := ns.prod w
  let x := SameScopeTrim.value_poly.comp (assign.prod i.fst'.fst')
  let y := SameScopeTrim.value_poly.comp (assign.prod i.fst'.snd')
  let z := SameScopeTrim.value_poly.comp (assign.prod i.snd')
  exact bool_and' (bool_and' (beq x expected.fst') (beq y expected.snd')) (beq z out)

private theorem supports_poly :
    ComputableInPolyTime (fun p : (Table × Index) × Bool => supports p.1.1 p.1.2 p.2)
      S M := by
  have per : ComputableInPolyTime (fun p : ((Table × Index) × Bool) × Phase =>
      p.1.1.1.2.any (tests p.1.1.1 p.1.1.2 p.1.2 p.2)) Z encBool :=
    anyWithInput (fst S B).fst'.fst'.snd' tests_poly
  exact filterWithInput (test := fun (p : (Table × Index) × Bool) h =>
    p.1.1.2.any (tests p.1.1 p.1.2 p.2 h)) (const phases) per

private abbrev Triple := encPair encNat (encPair encNat encNat)

private theorem portAt_poly :
    ComputableInPolyTime (fun p : Table × (Nat × Nat × Nat) => portAt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair T Triple) P := by
  let xyz := snd T Triple
  let key := inputPair_poly.comp (xyz.fst'.prod xyz.snd'.fst')
  let i := key.prod xyz.snd'.snd'
  let state := (fst T Triple).prod i
  let left := supports_poly.comp (state.prod (const (encOut := encBool) false))
  let right := supports_poly.comp (state.prod (const (encOut := encBool) true))
  exact i.prod (left.prod right)

private theorem ports_poly : ComputableInPolyTime ports T PS := by
  let ns := fst N (encList W)
  let get := fun j : Nat => listGetDWithInput ns (const j) 0
  let x := get 0
  let y := get 1
  let z := get 2
  let width := decide_eq' ((length_list encNat).comp ns) (const 3)
  let different := fun {f g : Table → Nat} (a : ComputableInPolyTime f T encNat)
      (b : ComputableInPolyTime g T encNat) => bool_not.comp (beq a b)
  let ok := bool_and' (bool_and' (different x y) (different x z)) (different y z)
  let first := portAt_poly.comp (id'.prod (x.prod (y.prod z)))
  let second := portAt_poly.comp (id'.prod (x.prod (z.prod y)))
  let third := portAt_poly.comp (id'.prod (y.prod (z.prod x)))
  let valid := ok.ite (cons' first (cons' second (cons' third (const [])))) (const [])
  exact (width.ite valid (const [])).of_enc_eq (fun ⟨ns,ws⟩ => by
    rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨v,vs⟩⟩⟩⟩ <;> rfl)

theorem reports_poly : ComputableInPolyTime reports C PS :=
  flatMapWithInput (f := fun (_ : CNF Nat) (e : SameScopeTrim.Entry) => ports e.2)
    SameScopeTrim.cache_poly (ports_poly.comp (snd C (encPair R T)).snd')

private theorem mask_poly :
    ComputableInPolyTime (fun p : Port × Bool => mask p.1 p.2) (encPair P encBool) M := by
  let bits := (fst P encBool).snd'
  exact (snd P encBool).ite bits.snd' bits.fst'

private theorem overlap_poly :
    ComputableInPolyTime (fun p : Mask × Mask => overlap p.1 p.2) (encPair M M) encBool := by
  let input := encPair M M
  have found : ComputableInPolyTime (fun p : (Mask × Mask) × Phase => p.1.2.contains p.2)
      (encPair input B) encBool := contains (fst input B).snd' (snd input B)
  exact anyWithInput (test := fun (p : Mask × Mask) s => p.2.contains s) (fst M M) found

private theorem possible_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Port × Port => possible p.1 p.2 a b) (encPair P P) encBool := by
  let left := mask_poly.comp ((fst P P).prod (const (encOut := encBool) a))
  let right := mask_poly.comp ((snd P P).prod (const (encOut := encBool) b))
  exact overlap_poly.comp (left.prod right)

private theorem certified_poly (b : Bool) :
    ComputableInPolyTime (fun p : Port × Port => certified p.1 p.2 b) (encPair P P) encBool := by
  cases b
  · exact bool_and' (bool_not.comp (possible_poly false true)) (bool_not.comp (possible_poly true false))
  · exact bool_and' (bool_not.comp (possible_poly false false)) (bool_not.comp (possible_poly true true))

set_option maxHeartbeats 700000 in
private theorem identify_poly :
    ComputableInPolyTime (fun p : Port × Port => identify p.1 p.2) (encPair P P) (encOption E) := by
  let p := (fst P P).fst'
  let q := (snd P P).fst'
  let gate := bool_and' (decide_eq' p.fst' q.fst') (binary_lt' p.snd' q.snd')
  have result (b : Bool) : ComputableInPolyTime (fun v : Port × Port => some (v.1.1.2,v.2.1.2,b))
      (encPair P P) (encOption E) :=
    (optionSome E).comp (p.snd'.prod (q.snd'.prod (const (encOut := encBool) b)))
  let tested := (certified_poly false).ite (result false) ((certified_poly true).ite (result true) (const none))
  exact (gate.ite tested (const none)).of_enc_eq (fun p => by
    by_cases same : p.1.1.1 = p.2.1.1 <;> by_cases ord : p.1.1.2 < p.2.1.2 <;>
      simp [identify,same,ord])

private theorem optionList_poly :
    ComputableInPolyTime (Option.toList : Option ParityReach.Edge → List ParityReach.Edge)
      (encOption E) ES :=
  (optionElimWithInput (body := fun _ e => [e]) id' (const [])
    (cons' (snd (encOption E) E) (const []))).of_enc_eq (fun o => by cases o <;> rfl)

private theorem collect_poly : ComputableInPolyTime collect PS ES := by
  let input := encPair PS P
  let left := (fst input P).snd'
  let right := snd input P
  let pairs := optionList_poly.comp (identify_poly.comp (left.prod right))
  have scan := flatMapWithInput (f := fun (p : List Port × Port) q => (identify p.2 q).toList)
    (fst PS P) pairs
  have row : ComputableInPolyTime (fun p : List Port × Port => p.1.filterMap (identify p.2)) input ES :=
    scan.of_enc_eq (fun p => by rw [List.filterMap_eq_flatMap_toList])
  exact (AutarkyProfile.dedup_poly E).comp (flatMapWithInput
    (f := fun (ps : List Port) p => ps.filterMap (identify p)) id' row)

theorem edges_poly : ComputableInPolyTime edges C ES := collect_poly.comp reports_poly

theorem merged_poly : ComputableInPolyTime merged C C := by
  let ready := id'.prod edges_poly
  let skip := (listIsEmpty' E).comp (snd C ES)
  let rewrite := HornPair.clean_poly.comp HornPair.quotientWith_poly
  exact (skip.ite (fst C ES) rewrite).comp ready

theorem run_poly : ComputableInPolyTime run C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) SameScopeTrim.run_poly
    (SameScopeTrim.run_poly.comp merged_poly) ((optionSome encBool).comp (snd C encBool))).of_enc_eq
      (fun f => by cases h : SameScopeTrim.run f <;> simp [run,h])

end CanonicalResidual.ScopeInterface
