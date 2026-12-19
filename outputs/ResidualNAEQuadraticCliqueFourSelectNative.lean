import ResidualNAEQuadraticCliqueFourSelectMass
import ResidualNAEQuadraticCliqueFourRewriteNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5500000
attribute [local irreducible] ComputableInPolyTime

abbrev encKey := encPair encIntBin encNat
private abbrev Ks := encList encKey

variable {α : Type} {A : α ↪ List Bool} {value : α → Key}

private abbrev As (A : α ↪ List Bool) := encList A
private abbrev Cell (A : α ↪ List Bool) := encPair encKey (As A)
private abbrev Cells (A : α ↪ List Bool) := encList (Cell A)

private theorem lookup_poly : ComputableInPolyTime (fun q : Table α × Key => lookup q.1 q.2)
    (encPair (Cells A) encKey) (encOption (As A)) := by
  let E := Cell A
  let Q := encPair (Cells A) encKey
  let ctx := fst Q E
  let cur := snd Q E
  exact findSome_poly (offer := fun (q : Table α × Key) entry =>
    if entry.1 == q.2 then some entry.2 else none) (fst (Cells A) encKey)
    ((beq cur.fst' ctx.snd').ite ((optionSome (As A)).comp cur.snd') (const none))

attribute [local irreducible] lookup in
private theorem offer_poly (valueTime : ComputableInPolyTime value A encKey) :
    ComputableInPolyTime (fun q : (Table α × α) × Key => offer value q.1.1 q.1.2 q.2)
      (encPair (encPair (Cells A) A) encKey) (encOption (As A)) := by
  let Q := encPair (Cells A) A
  let E := encPair Q encKey
  let a := (fst Q encKey).snd'
  let ts := (fst Q encKey).fst'
  let k := snd Q encKey
  let charge := valueTime.comp a
  let skip := lookup_poly.comp (ts.prod k)
  let before := (intBin_sub' k.fst' charge.fst').prod (binary_sub' k.snd' charge.snd')
  let seek := lookup_poly.comp (ts.prod before)
  let take := optionMapWithInput (f := fun q w => q.1.2::w) seek
    (cons' (a.comp (fst E (As A))) (snd E (As A)))
  let allowed := (binary_le' charge.snd' k.snd').ite_decide take (const none)
  have choose := optionElimWithInput (body := fun (_ : (Table α × α) × Key) w => some w)
    skip allowed ((optionSome (As A)).comp (snd E (As A)))
  exact choose.of_enc_eq (fun q => by
    simp only [offer,Function.comp_apply]
    cases lookup q.1.1 q.2 <;> rfl)

private theorem step_eq_flatMap (value : α → Key) (box : List Key) (ts : Table α) (x : α) :
    step value box ts x = box.flatMap fun k => (offer value ts x k).elim [] (fun ws => [(k,ws)]) := by
  induction box with
  | nil => rfl
  | cons k box ih =>
    simp only [step,List.filterMap_cons,List.flatMap_cons] at ih ⊢
    cases offer value ts x k <;> simp [ih]

attribute [local irreducible] offer in
private theorem step_poly (valueTime : ComputableInPolyTime value A encKey) :
    ComputableInPolyTime (fun q : (List Key × Table α) × α => step value q.1.1 q.1.2 q.2)
      (encPair (encPair Ks (Cells A)) A) (Cells A) := by
  let Q := encPair (encPair Ks (Cells A)) A
  let ctx := fst Q encKey
  let k := snd Q encKey
  let ask := (offer_poly valueTime).comp ((ctx.fst'.snd'.prod ctx.snd').prod k)
  let result := optionElimWithInput (body := fun (q : ((List Key × Table α) × α) × Key) ws => [(q.2,ws)])
    ask (const []) (cons' (((snd Q encKey).comp (fst (encPair Q encKey) (As A))).prod
      (snd (encPair Q encKey) (As A))) (const []))
  have run := flatMapWithInput (f := fun (q : (List Key × Table α) × α) k =>
    (offer value q.1.2 q.2 k).elim [] (fun ws => [(k,ws)]))
    (fst (encPair Ks (Cells A)) A).fst' result
  exact run.of_enc_eq (fun q => by rw [step_eq_flatMap])

theorem table_poly (valueTime : ComputableInPolyTime value A encKey) :
    ComputableInPolyTime (fun q : List Key × List α => table value q.1 q.2)
      (encPair Ks (As A)) (Cells A) := by
  let T := Cells A
  let init : Table α := [((0,0),[])]
  let inp := fst Ks (As A)
  let items := snd Ks (As A)
  let inv (q : List Key × List α) (seen : List α) (ts : Table α) :=
    ts = init ∨ (ts.length ≤ q.1.length ∧ ∀ row ∈ ts, row.1 ∈ q.1 ∧ row.2.Sublist seen.reverse)
  let size (q : List Key × List α) :=
    (T init).length + (Ks q.1).length * (2*(2*(Ks q.1).length+1+(As A q.2).length)+1)
  exact (foldlWith_spec (step := step value) inp ((listReverse A).comp items)
    (const (encOut := T) init) (step_poly valueTime) inv (fun _ => Or.inl rfl)
    (by
      intro q seen old x _ ok
      have shape (row : Key × List α) (h : row ∈ old) : row.2.Sublist seen.reverse := by
        rcases ok with rfl | ⟨_,known⟩
        · have eq : row = ((0,0),([] : List α)) := by simpa [init] using h
          rw [eq]
          exact List.nil_sublist _
        · exact (known row h).2
      refine Or.inr ⟨List.length_filterMap_le _ _,?_⟩
      rintro ⟨k,ws⟩ found
      obtain ⟨present,skip | ⟨tail,rfl,_,take⟩⟩ := step_hit found
      · exact ⟨present,by simpa using (shape (k,ws) skip).cons x⟩
      · exact ⟨present,by simpa using (shape _ take).cons_cons x⟩)
    (size := size)
    ((PolyBounded.const _).add (inp.polyBounded_length.mul
      (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul inp.polyBounded_length).add
        (.const 1)).add items.polyBounded_length)).add (.const 1))))
    (by
      intro q seen acc sub ok
      rcases ok with rfl | ⟨length,entries⟩
      · exact Nat.le_add_right ..
      · have count := length.trans (length_le_length_encList encKey q.1)
        have source : seen.reverse.Sublist q.2 := by simpa using sub.sublist.reverse
        have cell : ∀ row ∈ acc, (Cell A row).length ≤ 2*(Ks q.1).length+1+(As A q.2).length := by
          intro row h
          obtain ⟨key,witness⟩ := entries row h
          rw [length_encPair]
          have first : (encKey row.1).length ≤ (Ks q.1).length := length_le_encList_of_mem encKey key
          have second : (As A row.2).length ≤ (As A q.2).length := length_encList_sublist A (witness.trans source)
          omega
        have bound := length_encList_le (Cell A) acc cell
        exact (bound.trans (Nat.mul_le_mul_right _ count)).trans (Nat.le_add_left ..))).1

private theorem improve_poly : ComputableInPolyTime (fun q : (Key × List α) × (Key × List α) => improve q.1 q.2)
    (encPair (Cell A) (Cell A)) (Cell A) := by
  let a := fst (Cell A) (Cell A)
  let b := snd (Cell A) (Cell A)
  exact (bool_and' (beq b.fst'.fst' (const 0)) (binary_lt' a.fst'.snd' b.fst'.snd')).ite b a

theorem best_poly (valueTime : ComputableInPolyTime value A encKey) :
    ComputableInPolyTime (fun q : List Key × List α => best value q.1 q.2)
      (encPair Ks (As A)) (As A) := by
  let start : Key × List α := ((0,0),[])
  let tbl := table_poly valueTime
  let invariant (q : List Key × List α) (_ : Table α) (r : Key × List α) :=
    r = start ∨ r ∈ table value q.1 q.2
  have run := (foldl_spec (step := improve) tbl (const (encOut := Cell A) start) improve_poly
    invariant (fun _ => Or.inl rfl)
    (by
      intro q seen old next path h
      by_cases wins : next.1.1 == 0 && decide (old.1.2 < next.1.2)
      · exact Or.inr (by
          rw [improve,ite_eq_left wins]
          exact path.subset (List.mem_append_right _ List.mem_cons_self))
      · simpa [improve,wins] using h)
    ((PolyBounded.const (Cell A start).length).add tbl.polyBounded_length)
    (by
      intro q seen old _ h
      rcases h with rfl | h
      · exact Nat.le_add_right ..
      · exact (length_le_encList_of_mem (Cell A) h).trans (Nat.le_add_left ..))).1
  exact (snd encKey (As A)).comp run

#print axioms table_poly
#print axioms best_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select
