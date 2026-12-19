import ResidualColourNeighbourhoodBoundaryNAEEdgeDecode
import ResidualColourNeighbourhoodBoundaryNAERetainedNative

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev T := encPair E (encPair B L)
private abbrev Ts := encList T
private abbrev Es := encList E
private abbrev Bs := encPair R R
private abbrev LR := encPair L L
private abbrev In := encPair C V
private abbrev RR := encPair V R
private abbrev Piece := encPair E Bs
private abbrev O := encOption C

private theorem tag_poly : ComputableInPolyTime (fun p : Lit × (Lit × Lit) => tag p.1 p.2.1 p.2.2)
    (encPair L LR) T := by
  let l := fst L LR
  let u := (snd L LR).fst'
  let v := (snd L LR).snd'
  exact (u.fst'.prod v.fst').prod
    ((bool_xor.comp (u.snd'.prod v.snd')).prod
      (l.fst'.prod (bool_xor.comp (l.snd'.prod u.snd'))))

private theorem lit_at_poly (i : Nat) :
    ComputableInPolyTime (fun r : Row => r.getD i (0,false)) R L :=
  listGetDWithInput (id' (encIn := R)) (const (encOut := U) i) (0,false)

theorem read_row_poly :
    ComputableInPolyTime (fun p : List Nat × Row => readRow p.1 p.2) RR (encOption T) := by
  let inside := interior_poly
  let outside := exterior_poly
  let n := (length_list_binary L).comp inside
  let m := (length_list_binary L).comp outside
  let l := (lit_at_poly 0).comp outside
  let p := (lit_at_poly 0).comp inside
  let q := (lit_at_poly 1).comp inside
  let take := (optionSome T).comp (tag_poly.comp (l.prod (p.prod q)))
  let swap := (optionSome T).comp (tag_poly.comp (l.prod (q.prod p)))
  let branches := (binary_lt' p.fst' q.fst').ite take ((binary_lt' q.fst' p.fst').ite swap (const none))
  refine ((bool_and' (beq n (const 2)) (beq m (const 1))).ite branches (const none)).of_enc_eq ?_
  rintro ⟨h,r⟩
  rcases insideEq : interior h r with _ | ⟨u,_ | ⟨v,_ | ⟨w,ws⟩⟩⟩ <;>
    rcases outsideEq : exterior h r with _ | ⟨l,_ | ⟨k,ks⟩⟩ <;>
    simp [readRow,insideEq,outsideEq,List.getD]

private theorem collect_poly : ComputableInPolyTime (fun p : Formula × List Nat => p.1.filterMap (readRow p.2)) In Ts := by
  let arg := fst In R
  let row := snd In R
  let t := snd (encOption T) T
  have list : ComputableInPolyTime (Option.toList : Option Tag → List Tag) (encOption T) Ts :=
    (optionElimWithInput (body := fun (_ : Option Tag) t => [t])
      id' (const []) (cons' t (const []))).of_enc_eq (fun o => by cases o <;> rfl)
  let offers := list.comp (read_row_poly.comp (arg.snd'.prod row))
  refine (flatMapWithInput (f := fun (p : Formula × List Nat) r => (readRow p.2 r).toList)
    (fst C V) offers).of_enc_eq ?_
  rintro ⟨f,h⟩
  rw [List.filterMap_eq_flatMap_toList]

private theorem isolated_poly : ComputableInPolyTime isolated Es B := by
  let group := fst Es E
  let p := (fst (encPair Es E) E).snd'
  let q := snd (encPair Es E) E
  let diff₀ := bool_not.comp (beq p.fst' q.fst')
  let diff₁ := bool_not.comp (beq p.fst' q.snd')
  let diff₂ := bool_not.comp (beq p.snd' q.fst')
  let diff₃ := bool_not.comp (beq p.snd' q.snd')
  let accepted := bool_or' (beq p q) (bool_and' (bool_and' (bool_and' diff₀ diff₁) diff₂) diff₃)
  let inner := allWithInput (test := fun (p : List Edge × Edge) q => p.2 == q || disjoint p.2 q) group accepted
  exact allWithInput (test := fun (es : List Edge) p => es.all (fun q => p == q || disjoint p q))
    (id' (encIn := Es)) inner

private theorem edges_poly : ComputableInPolyTime edges Ts Es :=
  (AutarkyProfile.dedup_poly E).comp (map (fst E (encPair B L)))

theorem read_tags_poly : ComputableInPolyTime (fun p : Formula × List Nat => readTags p.1 p.2)
    In (encOption Ts) := by
  let tags := collect_poly
  let n := (length_list_binary T).comp tags
  let m := (length_list_binary R).comp (fst C V)
  let good := isolated_poly.comp (edges_poly.comp tags)
  exact (bool_and' (beq n m) good).ite ((optionSome Ts).comp tags) (const none)

private theorem bank_poly (c : Bool) :
    ComputableInPolyTime (fun p : List Tag × Edge => bank p.1 p.2 c) (encPair Ts E) R := by
  let arg := fst (encPair Ts E) T
  let t := snd (encPair Ts E) T
  let matchEdge := beq t.fst' arg.snd'
  let matchCode := beq t.snd'.fst' (const c)
  let kept := filterWithInput (test := fun (p : List Tag × Edge) t => t.1 == p.2 && t.2.1 == c)
    (fst Ts E) (bool_and' matchEdge matchCode)
  exact (AutarkyProfile.dedup_poly L).comp ((map (snd E (encPair B L)).snd').comp kept)

private theorem find_mate_poly :
    ComputableInPolyTime (fun p : Banks × Lit => (p.1.2.find? (fun m => m.1 == p.2.1)).map (p.2,·))
      (encPair Bs L) (encOption LR) := by
  let arg := fst (encPair Bs L) L
  let m := snd (encPair Bs L) L
  let found := findWithInput (test := fun (p : Banks × Lit) (m : Lit) => m.1 == p.2.1)
    (fst Bs L).snd' (beq m.fst' arg.snd'.fst')
  let frame := fst (encPair Bs L) L
  let answer := (optionSome LR).comp (frame.snd'.prod (snd (encPair Bs L) L))
  exact (optionElimWithInput (body := fun (p : Banks × Lit) m => some (p.2,m))
    found (const none) answer).of_enc_eq
    (fun p => by cases p.1.2.find? (fun m => m.1 == p.2.1) <;> rfl)

private theorem shared_anchor_poly : ComputableInPolyTime sharedAnchor Bs (encOption LR) := by
  unfold sharedAnchor
  exact findSome_poly (offer := fun (b : Banks) (l : Lit) =>
    (b.2.find? (fun (m : Lit) => m.1 == l.1)).map (fun m => (l,m)))
    (fst R R) find_mate_poly

private theorem relative_poly : ComputableInPolyTime (fun p : Lit × Lit => relative p.1 p.2) LR L := by
  let r := fst L L
  let l := snd L L
  exact l.fst'.prod (bool_xor.comp (l.snd'.prod r.snd'))

private theorem requirements_poly :
    ComputableInPolyTime (fun p : Row × Lit => requirements p.1 p.2) (encPair R L) R :=
  filterWithInput (test := fun (p : Row × Lit) l => l != p.2) (fst R L)
    (bool_not.comp (beq (snd (encPair R L) L) (fst (encPair R L) L).snd'))

private abbrev Frame := encPair LR Bs

private theorem cross_poly :
    ComputableInPolyTime (fun p : (Lit × Lit) × Banks => cross p.1.1 p.1.2 p.2.1 p.2.2) Frame C := by
  let ctx := fst (encPair Frame L) L
  let m := snd (encPair Frame L) L
  let r := ctx.fst'.fst'.fst'
  let s := ctx.fst'.fst'.snd'
  let l := ctx.snd'
  let first := r.fst'.prod (const (encOut := B) true)
  let next := relative_poly.comp (r.prod l)
  let last := relative_poly.comp (s.prod m)
  let line := cons' first (cons' next (cons' last (const [])))
  let group := mapWithInput
    (f := fun (p : ((Lit × Lit) × Banks) × Lit) m =>
      [(p.1.1.1.1,true),relative p.1.1.1 p.2,relative p.1.1.2 m])
    (fst Frame L).snd'.snd' line
  exact flatMapWithInput
    (f := fun (p : (Lit × Lit) × Banks) l =>
      p.2.2.map (fun m => [(p.1.1.1,true),relative p.1.1 l,relative p.1.2 m]))
    (snd LR Bs).fst' group

private abbrev RefAndReq := encPair L R

private theorem selected_poly (side : Bool) :
    ComputableInPolyTime (fun p : Edge × (Lit × Row) => selected p.1 p.2.1 side p.2.2)
      (encPair E RefAndReq) C := by
  let ctx := fst (encPair E RefAndReq) L
  let l := snd (encPair E RefAndReq) L
  let ref := ctx.snd'.fst'
  let pivot := ctx.fst'.fst'
  let row := cons' (ref.fst'.prod (const true))
    (cons' (pivot.prod (const side)) (cons' (relative_poly.comp (ref.prod l)) (const [])))
  exact mapWithInput (f := fun (p : Edge × (Lit × Row)) l =>
    [(p.2.1.1,true),(p.1.1,side),relative p.2.1 l]) (snd E RefAndReq).snd' row

private theorem short_poly : ComputableInPolyTime smallBank R B :=
  binary_le' (length_list_binary L) (const 1)

private abbrev Ready := encPair E Frame

theorem emit_poly :
    ComputableInPolyTime (fun p : (Edge × Banks) × (Lit × Lit) => emit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair Piece LR) C := by
  let piece := fst Piece LR
  let refs := snd Piece LR
  let l := requirements_poly.comp (piece.snd'.fst'.prod refs.fst')
  let r := requirements_poly.comp (piece.snd'.snd'.prod refs.snd')
  let ready := piece.fst'.prod (refs.prod (l.prod r))
  let frame := snd E Frame
  let banks := frame.snd'
  let kept := bool_or' (short_poly.comp banks.fst') (short_poly.comp banks.snd')
  let e := fst E Frame
  let left := (selected_poly true).comp (e.prod (frame.fst'.fst'.prod banks.fst'))
  let right := (selected_poly false).comp (e.prod (frame.fst'.snd'.prod banks.snd'))
  exact (kept.ite (cross_poly.comp frame) (listAppend' left right)).comp ready

theorem recipe_poly : ComputableInPolyTime (fun p : Edge × Banks => recipe p.1 p.2) Piece O := by
  let b := snd E Bs
  let easy := bool_or' (short_poly.comp b.fst') (short_poly.comp b.snd')
  let anchor := shared_anchor_poly.comp b
  let build := optionElimWithInput
    (body := fun (p : Edge × Banks) ab => some (emit p.1 p.2 ab.1 ab.2))
    anchor (const (encOut := O) none) ((optionSome C).comp emit_poly)
  refine (easy.ite (const (some [])) build).of_enc_eq ?_
  intro p
  by_cases small : (smallBank p.2.1 || smallBank p.2.2) = true
  · simp [recipe,small]
  · cases found : sharedAnchor p.2 <;> simp [recipe,small,found]

theorem assemble_poly : ComputableInPolyTime assemble Ts O := by
  let left := (bank_poly false)
  let right := (bank_poly true)
  let piece := (snd Ts E).prod (left.prod right)
  let blocks := mapWithInput (f := fun ts e => recipe e (banks ts e)) edges_poly (recipe_poly.comp piece)
  let present : ComputableInPolyTime (Option.isSome : Option Formula → Bool) O B :=
    (bool_not.comp (beq (id' (encIn := O)) (const none))).of_enc_eq (fun p => by cases p <;> rfl)
  let all := allWithInput (test := fun (_ : List (Option Formula)) p => p.isSome)
    (id' (encIn := encList O)) (present.comp (snd (encList O) O))
  let get := optionElimWithInput (body := fun (_ : Option Formula) f => f) (id' (encIn := O))
    (const (encOut := C) []) (snd O C)
  have flattenBlocks : ComputableInPolyTime (fun ts : List (Option Formula) => ts.flatMap (·.getD []))
      (encList O) C := by
    apply ((flatten R).comp (map get)).of_enc_eq
    intro ts
    apply congrArg C
    change ts.flatMap (·.getD []) = (ts.map (fun p => p.elim [] id)).flatten
    induction ts with
    | nil => rfl
    | cons p tail ih =>
      cases p <;> simp [List.flatMap_cons,ih]
  exact (all.ite ((optionSome C).comp flattenBlocks) (const none)).comp blocks

theorem decode_poly : ComputableInPolyTime (fun p : Formula × List Nat => decode p.1 p.2) In O := by
  refine (optionElimWithInput (body := fun (_ : Formula × List Nat) ts => assemble ts)
    read_tags_poly (const (encOut := O) none) (assemble_poly.comp (snd In Ts))).of_enc_eq ?_
  intro p
  unfold decode
  cases readTags p.1 p.2 <;> rfl

#print axioms read_tags_poly
#print axioms emit_poly
#print axioms decode_poly

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

