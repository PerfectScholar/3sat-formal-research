import ResidualScopeGuardPrivate

/-! Native cost includes every interface test and the follow-up guard solver. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)

private abbrev B := encBool
private abbrev N := encNat
private abbrev NS := encList N
private abbrev L := BatchBinary.encLit
private abbrev LS := encList L
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev W := encPair R R
private abbrev T := encList W
private abbrev Q := encPair C NS
private abbrev O := encOption B

private theorem singleton_poly : ComputableInPolyTime (fun l : Literal Nat => [l]) L R :=
  cons' id' (const [])

private theorem literals_poly : ComputableInPolyTime (BinaryCoreSummary.literals (V := Nat)) NS LS := by
  let name := snd NS N
  let left := name.prod (const (encOut := B) false)
  let right := name.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' left (cons' right (const (encOut := LS) [])))

theorem catalog_poly : ComputableInPolyTime (BinaryCoreSummary.catalog (V := Nat)) NS C := by
  let context := encPair LS L
  let item := snd context L
  let left := (fst context L).snd'
  let pair := cons' left (cons' item (const (encOut := R) []))
  have oneSide := mapWithInput (f := fun (p : Clause Nat × Literal Nat) r => [p.2,r]) (fst LS L) pair
  have grid := flatMapWithInput (f := fun (xs : Clause Nat) l => xs.map fun r => [l,r])
    (id' (encIn := LS)) oneSide
  exact (cons' (const (encOut := R) []) (listAppend' (map singleton_poly) grid)).comp literals_poly

private theorem denies_poly : ComputableInPolyTime SemanticMinorityGuards.deny (encPair C R) C := by
  have flip : ComputableInPolyTime SemanticMinorityGuards.flip L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact listAppend' ((map (singleton_poly.comp flip)).comp (snd C R)) (fst C R)

set_option maxHeartbeats 800000 in
theorem summary_poly : ComputableInPolyTime (fun q : CNF Nat × List Nat => summary q.1 q.2)
    (encPair C NS) C := by
  let ctx := fst (encPair C NS) R
  let lit := snd (encPair C NS) R
  have denied := denies_poly.comp (ctx.fst'.prod lit)
  have noModel := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp denied)
  have scan := filterWithInput (test := fun (q : CNF Nat × List Nat) c =>
    !(TwoSAT.solve (SemanticMinorityGuards.deny (q.1,c)))) (catalog_poly.comp (snd C NS)) noModel
  exact scan.of_enc_eq (fun _ => rfl)

private theorem grouped_poly (keep : Bool) : ComputableInPolyTime
    (fun q : Block × Clause Nat => (q.1.filter fun r => ((r.1 == q.2) == keep)).map Prod.snd)
    (encPair T R) C := by
  let ctx := fst (encPair T R) W
  let r := snd (encPair T R) W
  let test := beq (beq r.fst' ctx.snd') (const (encOut := B) keep)
  have selected := filterWithInput (test := fun (p : Block × Clause Nat) (r : GuardComponents.Row) =>
    (r.1 == p.2) == keep) (fst T R) test
  exact (map (snd R R)).comp selected

private theorem group_poly : ComputableInPolyTime (fun p : Block × Clause Nat => GuardUnits.group p.1 p.2)
    (encPair T R) C :=
  (grouped_poly true).of_enc_eq (fun p => by simp [GuardUnits.group])

private theorem others_poly : ComputableInPolyTime (fun p : Block × Clause Nat => others p.1 p.2)
    (encPair T R) C := by
  apply (grouped_poly false).of_enc_eq
  intro p
  apply congrArg (fun g : CNF Nat => C g)
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro r _
  change (!(r.1 == p.2)) = ((r.1 == p.2) == false)
  cases (r.1 == p.2) <;> rfl

private theorem shared_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => shared p.1 p.2)
    (encPair C C) NS := by
  have names := CNF.computableInPolyTime_distinctVars N
  let both := (names.comp (fst C C)).prod (names.comp (snd C C))
  let ctx := fst (encPair NS NS) N
  let v := snd (encPair NS NS) N
  have keep := filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v)
    (fst NS NS) (contains ctx.snd' v)
  exact keep.comp both

theorem pack_poly : ComputableInPolyTime pack T T := by
  let all := cons' (const (encOut := R) []) GuardComponents.keys_poly
  let boundary := shared_poly.comp (group_poly.prod others_poly)
  let summary := summary_poly.comp (group_poly.prod boundary)
  let ctx := fst (encPair T R) R
  let r := snd (encPair T R) R
  let tag := mapWithInput (f := fun (p : Block × Clause Nat) c => (p.2,c))
    summary (ctx.snd'.prod r)
  exact flatMapWithInput (f := fun (b : Block) k =>
    (GuardPrivate.summary (GuardUnits.group b k) (GuardPrivate.boundary b k)).map fun c => (k,c)) all tag

theorem compress_poly : ComputableInPolyTime compress Q C := by
  let stitch := map (listAppend' (fst R R) (snd R R))
  exact stitch.comp (pack_poly.comp GuardComponents.splitRows_poly)

private theorem narrow_poly : ComputableInPolyTime narrow Q B :=
  GuardGroups.guardNarrow_poly.comp ((map (snd R R)).comp GuardComponents.splitRows_poly)

theorem after_poly : ComputableInPolyTime after Q O :=
  narrow_poly.ite (GuardUnits.run_poly.comp (compress_poly.prod (snd C NS))) (const none)

theorem run_poly : ComputableInPolyTime run Q O := by
  have first := optionElimWithInput (body := fun (_ : Query) b => some b) GuardUnits.run_poly after_poly
    ((optionSome B).comp (snd Q B))
  exact first.of_enc_eq (fun q => by cases a : GuardUnits.run q <;> simp [run,a])

end CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate
