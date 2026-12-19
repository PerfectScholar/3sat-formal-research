import ResidualPrivateLinkProjection
import ResidualOrientedLinkMatchingNative

namespace CanonicalResidual.PrivateLinkComponents.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000
set_option maxRecDepth 22500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev J := encPair N (encPair N N)
private abbrev Js := encList J
private abbrev Q := encPair C N
private abbrev G := encPair U (encList Ns)
private abbrev Part := encPair C Ns
private abbrev Borders := encPair C (encPair Ns Ns)
private abbrev Summary := encPair C (encPair Ns Js)

private theorem indices_poly : ComputableInPolyTime (fun f : CNF Nat => List.range f.length) C Ns :=
  ((map unary_to_binary).comp (unary_range' (length_list R))).of_enc_eq (fun _ => by simp)

private theorem lookup_poly {A : Type} {enc : A ↪ List Bool} {formula : A → CNF Nat} {address : A → Nat}
    (rows : ComputableInPolyTime formula enc C) (index : ComputableInPolyTime address enc N) :
    ComputableInPolyTime (fun p => (formula p).getD (address p) []) enc R := by
  let bounded := binary_min_unary' ((length_list R).comp rows) index
  refine (listGetDWithInput rows bounded ([] : Clause Nat)).of_enc_eq ?_
  intro p
  change R ((formula p).getD (address p) []) =
    R ((formula p).getD (min (formula p).length (address p)) [])
  by_cases valid : address p < (formula p).length
  · rw [Nat.min_eq_right valid.le]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt valid),List.getD_eq_default _ _ (Nat.le_refl _),
      List.getD_eq_default _ _ (Nat.le_of_not_lt valid)]

theorem occurrences_poly (b : Bool) : ComputableInPolyTime (fun p : Input => occurrences p.1 p.2 b) Q Ns := by
  let args := fst Q N
  let lit := args.snd'.prod (const (encOut := B) b)
  let row := lookup_poly args.fst' (snd Q N)
  exact filterWithInput (indices_poly.comp (fst C N)) (contains row lit)

theorem linkAt_poly : ComputableInPolyTime (fun p : Input => linkAt p.1 p.2) Q (encOption J) := by
  let negative := occurrences_poly false
  let positive := occurrences_poly true
  let one := beq ((length_list N).comp negative) (const (encOut := U) 1)
  let two := beq ((length_list N).comp positive) (const (encOut := U) 1)
  let i := (headD (encA := N) (encL := Ns) 0).comp negative
  let j := (headD (encA := N) (encL := Ns) 0).comp positive
  let distinct := bool_not.comp (beq i j)
  let found := (optionSome J).comp ((snd C N).prod (i.prod j))
  refine ((bool_and' (bool_and' one two) distinct).ite found (const none)).of_enc_eq ?_
  rintro ⟨f,v⟩
  apply congrArg (encOption J)
  symm
  change ((if ((occurrences f v false).length == 1 && (occurrences f v true).length == 1) &&
    !((occurrences f v false).headD 0 == (occurrences f v true).headD 0) then
      some (v,(occurrences f v false).headD 0,(occurrences f v true).headD 0) else none)) = linkAt f v
  unfold linkAt
  generalize occurrences f v false = ns
  generalize occurrences f v true = ps
  rcases ns with _ | ⟨i,_ | ⟨i',is⟩⟩ <;> rcases ps with _ | ⟨j,_ | ⟨j',js⟩⟩ <;> simp

theorem links_poly : ComputableInPolyTime links C Js := by
  let single : ComputableInPolyTime (fun p : Input × Link => [p.2]) (encPair Q J) Js :=
    cons' (snd Q J) (const (encOut := Js) [])
  let rows := optionElimWithInput (body := fun (_ : Input) e => [e]) linkAt_poly (const []) single
  have decoded : ComputableInPolyTime (fun p : Input => (linkAt p.1 p.2).toList) Q Js :=
    rows.of_enc_eq (fun p => by apply congrArg Js; cases linkAt p.1 p.2 <;> rfl)
  let scan := flatMapWithInput (f := fun f v => (linkAt f v).toList)
    (CNF.computableInPolyTime_distinctVars N) decoded
  exact scan.of_enc_eq (fun f => by rw [links,List.filterMap_eq_flatMap_toList])

private theorem ends_poly : ComputableInPolyTime ends J Ns := by
  let e := snd N (encPair N N)
  exact cons' e.fst' (cons' e.snd' (const []))

theorem graph_poly : ComputableInPolyTime graph C G :=
  (length_list R).prod ((map ends_poly).comp links_poly)

attribute [local irreducible] graph in
theorem region_poly : ComputableInPolyTime region Q Ns := by
  let g := graph_poly.comp (fst C N)
  let paths := SignedChoice.CyclicSupport.reachRows_poly.comp
    (SignedChoice.HallCuts.RowComponents.graph_poly.comp g)
  exact SignedChoice.HallCuts.RowComponents.nodes_poly.comp ((g.prod paths).prod (snd C N))

theorem localLinks_poly : ComputableInPolyTime (fun p : List Link × List Nat => localLinks p.1 p.2)
    (encPair Js Ns) Js := by
  let P := encPair Js Ns
  let ready := SignedChoice.HallCuts.RowComponents.contained_poly
  exact filterWithInput (fst Js Ns) (ready.comp ((fst P J).snd'.prod (ends_poly.comp (snd P J))))

theorem inRegion_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => inRegion p.1 p.2) Part C :=
  mapWithInput (snd C Ns) (lookup_poly (fst Part N).fst' (snd Part N))

theorem outside_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => outside p.1 p.2) Part C := by
  let keeps := bool_not.comp (contains (fst Part N).snd' (snd Part N))
  let ns := filterWithInput (test := fun (p : CNF Nat × List Nat) i => !p.2.contains i)
    (indices_poly.comp (fst C Ns)) keeps
  exact inRegion_poly.comp ((fst C Ns).prod ns)

attribute [local irreducible] inRegion in
theorem border_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat × List Nat => border p.1 p.2.1 p.2.2) Borders R := by
  let outer := fst C (encPair Ns Ns)
  let inner := snd C (encPair Ns Ns)
  let lits := (flatten L).comp (inRegion_poly.comp (outer.prod inner.fst'))
  let keeps := bool_not.comp (contains (fst Borders L).snd'.snd' (snd Borders L).fst')
  exact (AutarkyProfile.dedup_poly L).comp (filterWithInput lits keeps)

attribute [local irreducible] border in
theorem summary_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat × List Link => summary p.1 p.2.1 p.2.2)
    Summary C := by
  let outer := fst C (encPair Ns Js)
  let inner := snd C (encPair Ns Js)
  let erasedNames := (map (fst N (encPair N N))).comp inner.snd'
  let boundary := border_poly.comp (outer.prod (inner.fst'.prod erasedNames))
  let enough := unary_le' ((length_list N).comp inner.fst') ((length_list J).comp inner.snd')
  refine (enough.ite (const ([] : CNF Nat)) (cons' boundary (const []))).of_enc_eq ?_
  intro p
  apply congrArg C
  simp [summary]

attribute [local irreducible] region links localLinks summary outside in
theorem reduceAt_poly : ComputableInPolyTime reduceAt Q C := by
  let raw := fst C N
  let ns := region_poly
  let es := localLinks_poly.comp ((links_poly.comp raw).prod ns)
  let result := listAppend' (outside_poly.comp (raw.prod ns)) (summary_poly.comp (raw.prod (ns.prod es)))
  let inside := binary_lt' (snd C N) (unary_to_binary.comp ((length_list R).comp raw))
  refine (inside.ite result raw).of_enc_eq ?_
  intro p
  apply congrArg C
  simp [reduceAt]

attribute [local irreducible] links reduceAt in
theorem reduce_poly : ComputableInPolyTime reduce C C := by
  let first := findWithInput (test := fun (_ : CNF Nat) (_ : Link) => true) links_poly (const true)
  have head : ComputableInPolyTime (fun f : CNF Nat => (links f).head?) C (encOption J) :=
    first.of_enc_eq (fun f => by cases links f <;> rfl)
  exact optionElimWithInput (body := fun f e => reduceAt (f,e.2.1)) head id'
    (reduceAt_poly.comp ((fst C J).prod (snd C J).snd'.fst'))

theorem prepare_poly : ComputableInPolyTime prepare C C := reduce_poly.comp CompanionCollapse.collapse_poly

attribute [local irreducible] prepare OrientedLinkBatch.Matching.run in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let check : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => decide (p.2.length ≤ 2))
      (encPair C R) B :=
    (unary_le' (length_list L) (const 2)).comp (snd C R)
  have narrow : ComputableInPolyTime OrientedLinkBatch.Reduction.binary C B := by
    unfold OrientedLinkBatch.Reduction.binary
    exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 2)) (id' (encIn := C)) check
  exact (narrow.comp prepare_poly).ite
    ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp prepare_poly)) OrientedLinkBatch.Matching.run_poly

end CanonicalResidual.PrivateLinkComponents.Projection
