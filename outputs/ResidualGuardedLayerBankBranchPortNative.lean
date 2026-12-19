import ResidualGuardedLayerBankBranchPortSolve
import ResidualGuardedLayerBankBranchSeparatorNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (value value_poly)

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Q := encodeQuery
private abbrev G := encList C
private abbrev V := encList N
private abbrev P := encPair Q V
private abbrev A := encList Q
private abbrev X := encList P
private abbrev W := encList B
private abbrev J := encPair R O
private abbrev T := encList J
private abbrev U := encPair C C

private theorem strip_poly : ComputableInPolyTime (fun p : Names × Clause Nat => eraseRow p.1 p.2)
    (encPair V R) R := by
  let arg := encPair V R
  exact filterWithInput (test := fun (p : Names × Clause Nat) l => !p.1.contains l.1) (snd V R)
    (bool_not.comp (contains (fst arg L).fst' (snd arg L).fst'))

theorem layout_poly : ComputableInPolyTime layout P C := by
  let row := strip_poly.comp ((fst P R).snd'.prod (snd P R))
  exact mapWithInput (f := fun (p : Request) r => eraseRow p.2 r) (scopes_poly.comp (fst Q V)) row

theorem blocks_poly : ComputableInPolyTime blocks P (encList V) :=
  ClosedComponentSqueeze.components_poly.comp layout_poly

private theorem pureExt_poly : ComputableInPolyTime pureExt P C := by
  let test := (listIsEmpty' L).comp (strip_poly.comp ((fst P R).snd'.prod (snd P R)))
  exact filterWithInput (test := fun (p : Request) r => (eraseRow p.2 r).isEmpty) (fst Q V).fst' test

private theorem purePlans_poly : ComputableInPolyTime purePlans P G := by
  let test := (listIsEmpty' L).comp (strip_poly.comp ((fst P C).snd'.prod ((flatten L).comp (snd P C))))
  exact filterWithInput (test := fun (p : Request) (q : Plan) => (eraseRow p.2 q.flatten).isEmpty)
    (fst Q V).snd' test

theorem pieces_poly : ComputableInPolyTime pieces P A := by
  let arms := mapWithInput (f := fun (p : Request) b => part p.1 b) blocks_poly
    (part_poly.comp ((fst P V).fst'.prod (snd P V)))
  have atomExt : ComputableInPolyTime extAtom R Q :=
    (cons' id' (const [] (encOut := C))).prod (const [] (encOut := G))
  have atomPlan : ComputableInPolyTime planAtom C Q :=
    (const [] (encOut := C)).prod (cons' id' (const [] (encOut := G)))
  exact listAppend' (listAppend' arms ((map atomExt).comp pureExt_poly)) ((map atomPlan).comp purePlans_poly)

theorem ports_poly : ComputableInPolyTime ports P V := by
  let vars := (CNF.computableInPolyTime_distinctVars N).comp (scopes_poly.comp (fst Q V))
  exact filterWithInput (test := fun (p : Request) v => p.2.contains v) vars
    (contains (fst P N).snd' (snd P N))

theorem interfaces_poly : ComputableInPolyTime interfaces P X := by
  let q := snd P Q
  let domain := (fst P Q).snd'
  exact mapWithInput (f := fun (p : Request) q => (q,ports (q,p.2))) pieces_poly
    (q.prod (ports_poly.comp (q.prod domain)))

private theorem pins_poly : ComputableInPolyTime (fun p : Names × Word => pins p.1 p.2)
    (encPair V W) R := by
  let arg := encPair V W
  let test := (snd arg N).prod value_poly
  exact mapWithInput (f := fun (p : Names × Word) v => (v,value p.1 p.2 v)) (fst V W) test

private theorem negate_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem forbid_poly : ComputableInPolyTime (fun p : Names × Word => forbid p.1 p.2)
    (encPair V W) R := (map negate_poly).comp pins_poly

theorem condition_poly : ComputableInPolyTime (fun p : Query × Clause Nat => condition p.1 p.2) (encPair Q R) Q :=
  foldl_of_bounded_growth (snd Q R) (fst Q R) cut_poly (growth := 0) fun q l => by
    simpa only [Nat.add_zero,footprint] using cut_bits q l

theorem probe_poly (k : Nat) : ComputableInPolyTime (fun p : Request × Word => probe k p.1 p.2) (encPair P W) O := by
  let input := fst P W
  let word := snd P W
  let ready := condition_poly.comp (input.fst'.prod (pins_poly.comp (input.snd'.prod word)))
  exact (Board.solve_poly k).comp ready

theorem table_poly (k : Nat) : ComputableInPolyTime (table k) P T := by
  let ns := (fst P W).snd'
  let deny := forbid_poly.comp (ns.prod (snd P W))
  let verdict := deny.prod (probe_poly k)
  exact mapWithInput (f := fun (p : Request) w => (forbid p.2 w,probe k p w))
    ((ClosedComponentSqueeze.assignments_poly 2).comp (snd Q V)) verdict

private theorem lower_poly : ComputableInPolyTime lower T C :=
  (map (fst R O)).comp (filter (bool_not.comp (beq (snd R O) (const (some true)))))

private theorem upper_poly : ComputableInPolyTime upper T C :=
  (map (fst R O)).comp (filter (beq (snd R O) (const (some false))))

theorem bounds_poly (k : Nat) : ComputableInPolyTime (bounds k) X U := by
  let tables := encList T
  let lowerRows := flatMapWithInput (f := fun (_ : List Table) t => lower t)
    (id' (encIn := tables)) (lower_poly.comp (snd tables T))
  let upperRows := flatMapWithInput (f := fun (_ : List Table) t => upper t)
    (id' (encIn := tables)) (upper_poly.comp (snd tables T))
  exact (lowerRows.prod upperRows).comp (map (table_poly k))

theorem eligible_poly : ComputableInPolyTime eligible X B := by
  let size := (length_list N).comp (snd Q V)
  let cap := unary_le' size (const 2)
  exact allWithInput (test := fun (_ : List Request) p => decide (p.2.length ≤ 2)) id'
    (cap.comp (snd X P))

theorem decideBounds_poly : ComputableInPolyTime decideBounds U O := by
  let lhs := TwoSAT.computableInPolyTime_solve.comp (fst C C)
  let rhs := TwoSAT.computableInPolyTime_solve.comp (snd C C)
  exact lhs.ite (const (some true)) (rhs.ite (const none) (const (some false)))

attribute [local irreducible] interfaces eligible bounds decideBounds in
theorem run_poly (k : Nat) : ComputableInPolyTime (run k) P O := by
  let program := (eligible_poly.ite (decideBounds_poly.comp (bounds_poly k)) (const none)).comp interfaces_poly
  exact program.of_enc_eq (fun p => by
    apply congrArg O
    change run k p = (if eligible (interfaces p) then decideBounds (bounds k (interfaces p)) else none)
    rfl)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) P O := by
  have prior := (Separator.run_poly k).comp (fst Q V)
  have both := optionElimWithInput (body := fun (_ : Request) b => some b) prior (run_poly k)
    ((optionSome B).comp (snd P B))
  have start := (normalize_poly.comp (fst Q V)).prod (snd Q V)
  exact (both.comp start).of_enc_eq (fun p => by
    apply congrArg O
    change (Separator.run k (normalize p.1)).orElse (fun _ => run k (normalize p.1,p.2)) =
      (Separator.run k (normalize p.1)).elim (run k (normalize p.1,p.2)) (fun b => some b)
    cases Separator.run k (normalize p.1) <;> rfl)

theorem checked_poly (k : Nat) : ComputableInPolyTime (checked k) (encPair C P) O :=
  (beq (fst C P) (source_poly.comp (snd C P).fst')).ite ((solve_poly k).comp (snd C P)) (const none)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor
