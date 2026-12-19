import ResidualPhaseSharedRelay
import ResidualPhaseChoiceRepairSynthesisNative
import ResidualUniqueAutarky
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.ProjectionWidth.SharedRelay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev B := encPair L L
private abbrev Bs := encList B
private abbrev Q := encPair Bs R
private abbrev Ns := encList encNat

set_option maxHeartbeats 1500000

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem edge_poly : ComputableInPolyTime edge B R :=
  cons' (flip_poly.comp (fst L L)) (cons' (snd L L) (const []))

theorem relay_poly :
    ComputableInPolyTime (fun p : Clause Nat × Branch => relay p.1 p.2) (encPair R B) R :=
  cons' (flip_poly.comp (snd R B).snd') (fst R B)

private theorem block_poly : ComputableInPolyTime block Q C := by
  let branches := fst Bs R
  have root := (map (fst L L)).comp branches
  have edges := (map edge_poly).comp branches
  let pair := encPair Q B
  have links := mapWithInput (f := fun (p : Plan) b => relay p.2 b) branches
    (relay_poly.comp ((fst Q B).snd'.prod (snd Q B)))
  exact cons' root (listAppend' edges links)

private theorem names_poly : ComputableInPolyTime names Q Ns := by
  let branches := fst Bs R
  have internal_poly : ComputableInPolyTime internal Q R :=
    listAppend' ((map (fst L L)).comp branches) ((map (snd L L)).comp branches)
  exact (map (fst encNat encBool)).comp internal_poly

theorem touches_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => touches p.1 p.2) (encPair Ns R) encBool := by
  let args := encPair Ns R
  exact anyWithInput (snd Ns R) (contains (fst args L).fst' (snd args L).fst')

private abbrev Query := CNF Nat × Plan
private abbrev encQuery := encPair C Q

private theorem queryTouches_poly :
    ComputableInPolyTime (fun p : Query × Clause Nat => touches (names p.1.2) p.2)
      (encPair encQuery R) encBool :=
  touches_poly.comp ((names_poly.comp (fst encQuery R).snd').prod (snd encQuery R))

private theorem frame_poly :
    ComputableInPolyTime (fun p : Query => frame p.1 p.2) encQuery C :=
  filterWithInput (fst C Q) (bool_not.comp queryTouches_poly)

theorem output_poly :
    ComputableInPolyTime (fun p : Query => output p.1 p.2) encQuery C :=
  cons' (snd C Q).snd' frame_poly

theorem admissible_poly :
    ComputableInPolyTime (fun p : Query => admissible p.1 p.2) encQuery encBool := by
  let plan := snd C Q
  let original := fst C Q
  let ns := names_poly.comp plan
  have nonempty := bool_not.comp ((listIsEmpty' B).comp plan.fst')
  let nameCount := length_list encNat
  have distinct := beq (nameCount.comp ((AutarkyProfile.dedup_poly encNat).comp ns)) (nameCount.comp ns)
  have separated := bool_not.comp (touches_poly.comp (ns.prod plan.snd'))
  have width := unary_le' ((length_list L).comp plan.snd') (const 3)
  let here := fst encQuery R
  let row := snd encQuery R
  have listed := allWithInput (test := fun (p : Query) r => p.1.contains r)
    (block_poly.comp plan) (contains here.fst' row)
  have covered := allWithInput (test := fun (p : Query) r => !touches (names p.2) r || (block p.2).contains r)
    original (bool_or' (bool_not.comp queryTouches_poly) (contains (block_poly.comp here.snd') row))
  let size := length_list R
  have smaller := unary_lt' (size.comp output_poly) (size.comp original)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' nonempty distinct) separated) width)
    listed) covered) smaller

private abbrev Search := CNF Nat × Lit
private abbrev encSearch := encPair C L

private theorem matchHead_poly :
    ComputableInPolyTime (fun p : Lit × Clause Nat => p.2.head? == some (Unate.flip p.1))
      (encPair L R) encBool :=
  beq ((ComputableInPolyTime.head? L).comp (snd L R))
    ((optionSome L).comp (flip_poly.comp (fst L R)))

private theorem firstEdge_poly :
    ComputableInPolyTime (fun p : Search => firstEdge p.1 p.2) encSearch R := by
  let p := fst encSearch R
  let r := snd encSearch R
  have matchHead := matchHead_poly.comp (p.snd'.prod r)
  have lengthTwo := beq ((length_list L).comp r) (const 2)
  have test := bool_and' lengthTwo matchHead
  have pick := findWithInput (test := fun (p : Search) r =>
    r.length == 2 && r.head? == some (Unate.flip p.2)) (fst C L) test
  exact optionGetDWithInput pick (const [])

theorem firstRelay_poly :
    ComputableInPolyTime (fun p : Search => firstRelay p.1 p.2) encSearch R := by
  let p := fst encSearch R
  let r := snd encSearch R
  have found := findWithInput (test := fun (p : Search) r => r.head? == some (Unate.flip p.2))
    (fst C L) (matchHead_poly.comp (p.snd'.prod r))
  exact optionGetDWithInput found (const [])

theorem mate_poly : ComputableInPolyTime (fun p : Search => mate p.1 p.2) encSearch L :=
  (headD (encL := R) (0,false)).comp ((listTail L).comp firstEdge_poly)

theorem candidate_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => candidate p.1 p.2) (encPair C R) Q := by
  let arg := encPair C R
  let formula := fst C R
  let pivot := snd C R
  let lit := snd arg L
  have branch := lit.prod (mate_poly.comp ((fst arg L).fst'.prod lit))
  have branches := mapWithInput (f := fun (p : CNF Nat × Clause Nat) x => (x,mate p.1 x)) pivot branch
  have head := (headD (encA := L) (encL := R) (0,false)).comp pivot
  have start := mate_poly.comp (formula.prod head)
  have endRow := (listTail L).comp (firstRelay_poly.comp (formula.prod start))
  exact branches.prod endRow

theorem pick_poly : ComputableInPolyTime pick C (encOption R) :=
  findWithInput id' (admissible_poly.comp ((fst C R).prod candidate_poly))

theorem advance_poly : ComputableInPolyTime advance C C :=
  (optionElimWithInput (body := fun f r => output f (candidate f r)) pick_poly id'
    (output_poly.comp ((fst C R).prod candidate_poly))).of_enc_eq (fun f => by
      cases h : pick f <;> simp [advance,h])

private theorem formula_append_bits (f g : CNF Nat) : (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList R (f ++ g)).length = _
  rw [encList_append,List.length_append]

private theorem formula_cons_bits (r : Clause Nat) (f : CNF Nat) :
    (C (r :: f)).length = (2*(R r).length+1) + (C f).length := by
  change (encList R (r :: f)).length = _
  simp only [length_encList,List.map_cons,List.sum_cons]

theorem output_bits {f : CNF Nat} {p : Plan} (ok : admissible f p = true) :
    (C (output f p)).length ≤ (C f).length := by
  obtain ⟨live,_,_,_,present,_,_⟩ := admissible_spec ok
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil p.1 live
  have covered : relay p.2 b ∈ f :=
    present (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hb)))
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp covered
  have bound : (R p.2).length ≤ (R (relay p.2 b)).length :=
    length_encList_sublist L (List.sublist_cons_self _ _)
  have targetName : b.2.1 ∈ names p := List.mem_map_of_mem (f := Prod.fst)
    (List.mem_append_right _ (List.mem_map_of_mem hb))
  have internalRow : touches (names p) (relay p.2 b) = true :=
    touches_iff.mpr ⟨Unate.flip b.2,List.mem_cons_self,targetName⟩
  have separated : frame (before ++ relay p.2 b :: after) p = frame before p ++ frame after p := by
    simp [frame,List.filter_append,internalRow]
  have headBound : (C (frame before p)).length ≤ (C before).length :=
    length_encList_sublist R List.filter_sublist
  have tailBound : (C (frame after p)).length ≤ (C after).length :=
    length_encList_sublist R List.filter_sublist
  rw [output,separated,formula_cons_bits,formula_append_bits,formula_append_bits,formula_cons_bits]
  omega

theorem advance_bits (f : CNF Nat) : (C (advance f)).length ≤ (C f).length := by
  cases hit : pick f with
  | none => simp [advance,hit]
  | some r => exact (by simpa only [advance,hit,Option.elim_some] using output_bits (picked_admissible hit))

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  (iterate_spec (length_list R) id' advance_poly (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (advance_bits g).trans bound)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  ChoiceRepair.Synthesis.refute_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.SharedRelay

#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.candidate_poly
#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.output_bits
#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.refute_poly
