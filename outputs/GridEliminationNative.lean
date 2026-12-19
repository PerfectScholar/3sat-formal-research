import GridEliminationObstruction
import SupportBlindNative

/-! The obstruction survives a native polynomial reduction from 3-SAT. -/
namespace CanonicalResidual.GridBarrier

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM
open ComputableInPolyTime DistinctSupports

private def nativeTriple (i j k : Nat) (s : Bool) (x : Nat) : Clause Nat :=
  [(9*x+i,s), (9*x+j,s), (9*x+k,s)]

def orientedGrid (positive : Bool) (x : Nat) : CNF Nat :=
  [nativeTriple 0 1 2 positive x, nativeTriple 3 4 5 positive x, nativeTriple 6 7 8 positive x,
   nativeTriple 0 3 6 (!positive) x, nativeTriple 1 4 7 (!positive) x, nativeTriple 2 5 8 (!positive) x]

abbrev nativeGrid := orientedGrid true

def nativePadWith (gadget : Nat → CNF Nat) (f : CNF Nat) : CNF Nat :=
  f.relabel scale ++ f.distinctVars.flatMap gadget

abbrev nativePad := nativePadWith nativeGrid

theorem orientedGrid_relabel (positive : Bool) (x : Nat) :
    orientedGrid positive x = (orientedGrid positive 0).relabel (shift x) := rfl

private theorem encode_grid_zero : encode (nativeGrid 0) = localGrid := by decide

theorem mem_encode {f : CNF Nat} {r : Row} :
    r ∈ encode f ↔ (∃ c ∈ f, c.toFinset = r) ∧ ¬ Tautological r := by
  simp [encode]

theorem encode_append (f g : CNF Nat) : encode (f ++ g) = encode f ∪ encode g := by
  ext r
  simp only [mem_encode, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨⟨c, h | h, eq⟩, no⟩
    · exact Or.inl ⟨⟨c,h,eq⟩,no⟩
    · exact Or.inr ⟨⟨c,h,eq⟩,no⟩
  · rintro (⟨⟨c,h,eq⟩,no⟩ | ⟨⟨c,h,eq⟩,no⟩)
    · exact ⟨⟨c,Or.inl h,eq⟩,no⟩
    · exact ⟨⟨c,Or.inr h,eq⟩,no⟩

theorem row_map (e : Nat ↪ Nat) (q : Clause Nat) :
    q.toFinset.map (litMap e) = (q.relabel e).toFinset := by
  ext l
  simp only [Finset.mem_map, List.mem_toFinset, Clause.relabel, List.mem_map]
  rfl

theorem encode_rename (e : Nat ↪ Nat) (f : CNF Nat) :
    encode (f.relabel e) = rename e (encode f) := by
  ext r
  rw [mem_encode, mem_rename]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, no⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have allowed : ¬ Tautological p.toFinset :=
      fun yes => no (row_map e p ▸ ((tautological_map e p.toFinset).mpr yes))
    exact ⟨p.toFinset, mem_encode.mpr ⟨⟨p,hp,rfl⟩,allowed⟩, row_map e p⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨⟨p, hp, rfl⟩, no⟩ := mem_encode.mp hd
    exact ⟨⟨p.relabel e, List.mem_map.mpr ⟨p,hp,rfl⟩, (row_map e p).symm⟩,
      fun yes => no ((tautological_map e p.toFinset).mp yes)⟩

private theorem encode_grid (x : Nat) : encode (nativeGrid x) = grid x := by
  change encode (orientedGrid true x) = grid x
  rw [orientedGrid_relabel, encode_rename, encode_grid_zero]
  rfl

private theorem encode_flat (gadget : Nat → CNF Nat) (shape : GridShape)
    (encodes : ∀ x, encode (gadget x) = gridOf shape x) (xs : List Nat) :
    encode (xs.flatMap gadget) = xs.toFinset.biUnion (gridOf shape) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [List.flatMap_cons, encode_append, encodes, ih, List.toFinset_cons, Finset.biUnion_insert]

theorem source_row {r : Clause Nat} (width : r.length = 3) (span : (support r).card = 3) :
    r.toFinset.card = 3 ∧ ¬ Tautological r.toFinset := by
  have eqSupport : r.toFinset.image Prod.fst = support r := by
    ext v
    simp [DistinctSupports.support, Finset.mem_image]
  have imageCount : (r.toFinset.image Prod.fst).card = 3 := eqSupport.symm ▸ span
  have sub := Finset.card_image_le (s := r.toFinset) (f := Prod.fst)
  have listBound := r.toFinset_card_le
  have card : r.toFinset.card = 3 := by omega
  refine ⟨card, ?_⟩
  have inj : Set.InjOn Prod.fst (r.toFinset : Set (Literal Nat)) :=
    Finset.card_image_iff.mp (imageCount.trans card.symm)
  rintro ⟨⟨v,s⟩, first, second⟩
  have eq : (v,s) = (v,!s) := inj first second rfl
  cases s <;> simp at eq

theorem encoded_source_width (f : CNF Nat) (shape : DistinctThree f) :
    ∀ r ∈ encode f, r.card = 3 := by
  intro r hr
  obtain ⟨⟨c,hc,rfl⟩, _⟩ := mem_encode.mp hr
  exact (source_row (shape.1 c hc).1 (shape.1 c hc).2).1

theorem vars_encode_no_taut (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    vars (encode f) = f.vars.toFinset := by
  ext v
  rw [mem_vars, List.mem_toFinset, CNF.mem_vars]
  constructor
  · rintro ⟨r, hr, s, hl⟩
    obtain ⟨⟨c,hc,rfl⟩, _⟩ := mem_encode.mp hr
    exact ⟨c,hc,s,List.mem_toFinset.mp hl⟩
  · rintro ⟨c,hc,s,hl⟩
    exact ⟨c.toFinset, mem_encode.mpr ⟨⟨c,hc,rfl⟩, clean c hc⟩,
      s, List.mem_toFinset.mpr hl⟩

theorem nativePadWith_encode_no_taut (gadget : Nat → CNF Nat) (shape : GridShape)
    (encodes : ∀ x, encode (gadget x) = gridOf shape x) (f : CNF Nat)
    (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode (nativePadWith gadget f) = paddedOf shape (encode f) := by
  rw [nativePadWith, encode_append, encode_rename, encode_flat gadget shape encodes,
    CNF.distinctVars_toFinset, ← vars_encode_no_taut f clean]
  rfl

theorem nativePadWith_encode (gadget : Nat → CNF Nat) (shape : GridShape)
    (encodes : ∀ x, encode (gadget x) = gridOf shape x) (f : CNF Nat) (source : DistinctThree f) :
    encode (nativePadWith gadget f) = paddedOf shape (encode f) :=
  nativePadWith_encode_no_taut gadget shape encodes f
    (fun c hc => (source_row (source.1 c hc).1 (source.1 c hc).2).2)

theorem nativePad_encode (f : CNF Nat) (shape : DistinctThree f) :
    encode (nativePad f) = padded (encode f) :=
  nativePadWith_encode nativeGrid basicShape encode_grid f shape

theorem orientedGrid_width (positive : Bool) (x : Nat) :
    ∀ c ∈ orientedGrid positive x, c.length = 3 := by
  intro c hc
  simp only [orientedGrid, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nativePadWith_width (gadget : Nat → CNF Nat) (gadgetWidth : ∀ v c, c ∈ gadget v → c.length = 3)
    (f : CNF Nat) (shape : DistinctThree f) : ∀ c ∈ nativePadWith gadget f, c.length = 3 := by
  intro c hc
  rcases List.mem_append.mp hc with old | new
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
    simpa only [Clause.length_relabel] using (shape.1 r hr).1
  · obtain ⟨x, _, row⟩ := List.mem_flatMap.mp new
    exact gadgetWidth x c row

theorem nativePad_correct (f : CNF Nat) (shape : DistinctThree f) :
    (nativePad f).Satisfiable ↔ f.Satisfiable := by
  rw [← sat_encode, nativePad_encode f shape, padded_sat, sat_encode]

theorem nativePad_blocked (f : CNF Nat) (shape : DistinctThree f) :
    pickEliminate (encode (nativePad f)) = none := by
  rw [nativePad_encode f shape]
  exact padded_pick_none _ (fun r hr => (encoded_source_width f shape r hr).ge)

private abbrev encCl := encList (encPair encNat encBool)

theorem consMap {A B : Type} {input : A ↪ List Bool} {entry : B ↪ List Bool}
    {head : A → B} {tail : A → List B}
    (first : ComputableInPolyTime head input entry)
    (rest : ComputableInPolyTime tail input (encList entry)) :
    ComputableInPolyTime (fun x => head x :: tail x) input (encList entry) :=
  (ComputableInPolyTime.cons entry).comp (first.prod rest)

private theorem scale_poly : ComputableInPolyTime (fun x : Nat => 9*x) encNat encNat := by
  have input : ComputableInPolyTime (fun x : Nat => x) encNat encNat := id'
  exact binary_mul.comp ((const (9 : Nat)).prod input)

private theorem nativeTriple_poly (i j k : Nat) (s : Bool) :
    ComputableInPolyTime (nativeTriple i j k s) encNat encCl := by
  have literal (offset : Nat) :
      ComputableInPolyTime (fun x : Nat => (9*x+offset, s)) encNat (encPair encNat encBool) :=
    (binary_add' scale_poly (const offset)).prod (const s)
  exact consMap (literal i) (consMap (literal j) (consMap (literal k) (const ([] : Clause Nat))))

theorem orientedGrid_poly (positive : Bool) : ComputableInPolyTime (orientedGrid positive) encNat encCNF := by
  exact consMap (nativeTriple_poly 0 1 2 positive)
    (consMap (nativeTriple_poly 3 4 5 positive)
    (consMap (nativeTriple_poly 6 7 8 positive)
    (consMap (nativeTriple_poly 0 3 6 (!positive))
    (consMap (nativeTriple_poly 1 4 7 (!positive))
    (consMap (nativeTriple_poly 2 5 8 (!positive)) (const ([] : CNF Nat)))))))

theorem nativePadWith_poly {gadget : Nat → CNF Nat}
    (gadgetPoly : ComputableInPolyTime gadget encNat encCNF) :
    ComputableInPolyTime (nativePadWith gadget) encCNF encCNF := by
  have old := CNF.computableInPolyTime_relabel scale_poly
  have grids : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.flatMap gadget) encCNF encCNF := by
    have names : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars) encCNF (encList encNat) :=
      CNF.computableInPolyTime_distinctVars encNat
    have more := (flatten encCl).comp ((ComputableInPolyTime.map gadgetPoly).comp names)
    change ComputableInPolyTime _ encCNF (encList encCl)
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using more
  exact listAppend' old grids

theorem nativePad_poly : ComputableInPolyTime nativePad encCNF encCNF :=
  nativePadWith_poly (orientedGrid_poly true)

def FixedGridSAT : Set (CNF Nat) :=
  {f | (∀ c ∈ f, c.length ≤ 3) ∧ pickEliminate (encode f) = none ∧ f.Satisfiable}

theorem fixedGridSAT_reduction : PolyTimeReducible encCNF encCNF ThreeSAT FixedGridSAT := by
  refine ⟨fun f => nativePad (SupportBlindReduction.reduceThreeSAT f),
    nativePad_poly.comp SupportBlindReduction.reduceThreeSAT_poly, ?_⟩
  intro f
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  change f ∈ ThreeSAT ↔ nativePad g ∈ FixedGridSAT
  rw [SupportBlindReduction.reduceThreeSAT_correct]
  change (DistinctThree g ∧ g.Satisfiable) ↔
    ((∀ c ∈ nativePad g, c.length ≤ 3) ∧ pickEliminate (encode (nativePad g)) = none ∧ (nativePad g).Satisfiable)
  exact ⟨fun ⟨_, yes⟩ => ⟨fun c hc => (nativePadWith_width nativeGrid (orientedGrid_width true) g shape c hc).le,
    nativePad_blocked g shape, (nativePad_correct g shape).mpr yes⟩,
    fun ⟨_, _, yes⟩ => ⟨shape, (nativePad_correct g shape).mp yes⟩⟩

theorem fixedGridSAT_npHard : NPHard encCNF FixedGridSAT :=
  ThreeSAT_npHard.trans fixedGridSAT_reduction

end CanonicalResidual.GridBarrier

#print axioms CanonicalResidual.GridBarrier.nativePad_blocked
#print axioms CanonicalResidual.GridBarrier.nativePad_poly
#print axioms CanonicalResidual.GridBarrier.fixedGridSAT_npHard
