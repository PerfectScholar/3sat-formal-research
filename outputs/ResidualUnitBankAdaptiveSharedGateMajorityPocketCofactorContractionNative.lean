import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorContraction

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit)

set_option maxHeartbeats 850000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair L (encPair L (encPair L L))
private abbrev Qs := encList Q
private abbrev K := encList N
private abbrev Z := encOption Q
private abbrev A := encPair N (encPair R R)

private theorem read_poly (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))

theorem parse_poly : ComputableInPolyTime (fun p : Nat × Clause Nat × Clause Nat => parse p.1 p.2.1 p.2.2) A Z := by
  let field := snd N (encPair R R)
  let v := fst N (encPair R R)
  let binary := field.fst'
  let ternary := field.snd'
  let a := (read_poly 0).comp binary
  let w := (read_poly 1).comp binary
  let z := (read_poly 0).comp ternary
  let b := (read_poly 1).comp ternary
  let c := (read_poly 2).comp ternary
  have opposite : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  have avoid {g : Nat × Clause Nat × Clause Nat → Lit} (code : ComputableInPolyTime g A L) :=
    bool_not.comp (beq code.fst' v)
  have fits := bool_and' (beq ((length_list L).comp binary) (const (encOut := encUnary) 2))
    (beq ((length_list L).comp ternary) (const (encOut := encUnary) 3))
  have roles := bool_and' (bool_and' (bool_and' (bool_and' (beq w.fst' v) (beq z (opposite.comp w))) (avoid a))
    (avoid b)) (avoid c)
  have toLink := w.prod (a.prod (b.prod c))
  apply ((bool_and' fits roles).ite ((optionSome Q).comp toLink) (const none)).of_enc_eq
  rintro ⟨v,_ | ⟨a,_ | ⟨w,_ | ⟨x,xs⟩⟩⟩, _ | ⟨z,_ | ⟨b,_ | ⟨c,_ | ⟨y,ys⟩⟩⟩⟩⟩ <;> rfl

private theorem local_identify_poly : ComputableInPolyTime (fun p : Nat × CNF Nat =>
    match p.2 with
    | [a,b] => (parse p.1 a b).orElse (fun _ => parse p.1 b a)
    | _ => none) (encPair N C) Z := by
  let rows := snd N C
  have read (i : Nat) : ComputableInPolyTime (fun f : CNF Nat => f.getD i []) C R := by
    simpa only [List.getD_eq_getElem?_getD] using
      (listGetDWithInput (id' (encIn := C)) (const i) ([] : Clause Nat))
  let left := (read 0).comp rows
  let right := (read 1).comp rows
  let v := fst N C
  have first := parse_poly.comp (v.prod (left.prod right))
  have second := parse_poly.comp (v.prod (right.prod left))
  have picked := optionElimWithInput (body := fun (_ : Nat × CNF Nat) e => some e) first second
    ((optionSome Q).comp (snd (encPair N C) Q))
  have two := beq ((length_list R).comp rows) (const (encOut := encUnary) 2)
  apply (two.ite picked (const none)).of_enc_eq
  rintro ⟨v,_ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩⟩ <;> try rfl
  change Z ((parse v a b).orElse (fun _ => parse v b a)) = Z ((parse v a b).elim (parse v b a) some)
  cases parse v a b <;> rfl

theorem identify_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => identify p.1 p.2) (encPair C N) Z :=
  local_identify_poly.comp ((snd C N).prod BoundedPivot.localRows_poly)

theorem catalog_poly : ComputableInPolyTime catalog C Qs := by
  have unwrap : ComputableInPolyTime (fun q : Option Link => q.toList) Z Qs :=
    (optionElimWithInput (body := fun (_ : Option Link) e => [e]) id' (const [])
      (cons' (snd Z Q) (const []))).of_enc_eq (by rintro (_ | _) <;> rfl)
  exact (flatMapWithInput (f := fun f v => (identify f v).toList)
    (CNF.computableInPolyTime_distinctVars N) (unwrap.comp identify_poly)).of_enc_eq
      (fun _ => by rw [catalog,List.filterMap_eq_flatMap_toList])

private theorem name_poly : ComputableInPolyTime name Q N :=
  (fst L (encPair L (encPair L L))).fst'

private theorem merged_poly : ComputableInPolyTime merged Q R := by
  let rest := snd L (encPair L (encPair L L))
  exact cons' rest.fst' (cons' rest.snd'.fst' (cons' rest.snd'.snd' (const [])))

private theorem mentions_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => mentions p.1 p.2)
    (encPair K R) B :=
  anyWithInput (snd K R) (contains (fst (encPair K R) L).fst' (snd (encPair K R) L).fst')

theorem project_poly : ComputableInPolyTime project C C := by
  let context := encPair C (encPair K Qs)
  have pack := (fst C Qs).prod (((map name_poly).comp (snd C Qs)).prod (snd C Qs))
  have kept := filterWithInput (test := fun (p : CNF Nat × List Nat × List Link) r => !mentions p.2.1 r)
    (fst C (encPair K Qs))
    (bool_not.comp (mentions_poly.comp ((fst context R).snd'.fst'.prod (snd context R))))
  have added := (map merged_poly).comp (snd C (encPair K Qs)).snd'
  exact (listAppend' kept added).comp (pack.comp (id'.prod catalog_poly))

theorem answer_poly : ComputableInPolyTime answer (encPair C (encPair L L)) (encOption B) :=
  PairCofactor.run_poly.comp (project_poly.comp PairCofactor.cofactor_poly)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction
