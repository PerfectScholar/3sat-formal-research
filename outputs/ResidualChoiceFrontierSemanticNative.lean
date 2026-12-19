import ResidualChoiceFrontierSemanticEliminate
import ResidualChoiceFrontierBlockSummaryNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BlockSummary (check check_poly profile_poly)

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev P := encPair T encNat
private abbrev E := encPair P W
private abbrev A := encPair E V
private abbrev X := encPair F encNat

private theorem samples_poly (cap : Nat) : ComputableInPolyTime (samples cap) N (encList W) := by
  have offered := (ConsequenceClosure.shortWords_poly V cap).comp (const (encIn := N) palette)
  have same := beq ((length_list V).comp (snd N W)) ((length_list encNat).comp (fst N W))
  exact filterWithInput (test := fun (ns : List Nat) w => w.length == ns.length) offered same

private theorem original_eval_poly :
    ComputableInPolyTime (fun p : (Table × Nat) × Word => eval p.1.1 (read p.1.1.1 p.2)) E encBool := by
  let t := (fst P W).fst'
  let arg := (cons' t (const ([] : Network))).prod (t.fst'.prod (snd P W))
  exact (check_poly.comp arg).of_enc_eq (fun _ => by simp [BlockSummary.check])

private theorem changed_eval_poly :
    ComputableInPolyTime (fun p : ((Table × Nat) × Word) × Value =>
      eval p.1.1.1 (overwrite (read p.1.1.1.1 p.1.2) p.1.1.2 p.2)) A encBool := by
  let arg := fst A encNat
  let v := snd A encNat
  let t := (fst E V).fst'.fst'
  let job := arg.fst'
  have lookup := read_poly.comp (((job.fst'.fst'.fst').prod job.snd').prod v)
  have patched := (beq v job.fst'.snd').ite arg.snd' lookup
  have word := mapWithInput (f := fun (p : ((Table × Nat) × Word) × Value) v =>
    overwrite (read p.1.1.1.1 p.1.2) p.1.1.2 p.2 v) t.fst' patched
  exact contains t.snd' word

theorem essential_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Table × Nat => essential cap p.1 p.2) P encBool := by
  have changed := bool_not.comp (beq (original_eval_poly.comp (fst E V)) changed_eval_poly)
  have existsValue := anyWithInput (test := fun (p : (Table × Nat) × Word) x =>
    eval p.1.1 (read p.1.1.1 p.2) != eval p.1.1 (overwrite (read p.1.1.1 p.2) p.1.2 x))
    (const palette) changed
  exact anyWithInput (test := fun (p : Table × Nat) w => palette.any fun x =>
    eval p.1 (read p.1.1 w) != eval p.1 (overwrite (read p.1.1 w) p.2 x))
    ((samples_poly cap).comp (fst T encNat).fst') existsValue

theorem support_poly (cap : Nat) : ComputableInPolyTime (support cap) T N :=
  filterWithInput (test := fun t v => essential cap t v) (fst N (encList W)) (essential_poly cap)

theorem shrink_poly (cap : Nat) : ComputableInPolyTime (shrink cap) T T :=
  (profile_poly cap).comp ((support_poly cap).prod ((fst N (encList W)).prod
    (cons' (id' (encIn := T)) (const ([] : Network)))))

private theorem touches_poly :
    ComputableInPolyTime (fun p : (Network × Nat) × Table => p.2.1.contains p.1.2)
      (encPair X T) encBool :=
  contains (snd X T).fst' (fst X T).snd'

private theorem bucket_poly :
    ComputableInPolyTime (fun p : Network × Nat => bucket p.1 p.2) X F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => t.1.contains p.2)
    (fst F encNat) touches_poly
  exact raw.of_enc_eq (fun _ => rfl)

private theorem outside_poly :
    ComputableInPolyTime (fun p : Network × Nat => outside p.1 p.2) X F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => !t.1.contains p.2)
    (fst F encNat) (bool_not.comp touches_poly)
  exact raw.of_enc_eq (fun _ => rfl)

private theorem neighbors_poly :
    ComputableInPolyTime (fun p : Network × Nat => neighbors p.1 p.2) X N :=
  filterWithInput (test := fun (p : Network × Nat) v => v != p.2)
    (names_poly.comp bucket_poly) (bool_not.comp (beq (snd X encNat) (fst X encNat).snd'))

theorem emit_poly (work : Nat) :
    ComputableInPolyTime (fun p : Network × Nat => emit work p.1 p.2) X T :=
  (shrink_poly work).comp ((profile_poly work).comp
    (neighbors_poly.prod ((cons' (snd F encNat) (const (encOut := N) [])).prod bucket_poly)))

theorem tryAt_poly (work carry : Nat) :
    ComputableInPolyTime (fun p : Network × Nat => tryAt work carry p.1 p.2) X (encOption F) := by
  let ns := names_poly.comp bucket_poly
  let table := emit_poly work
  have check := bool_and' (contains ns (snd F encNat)) (unary_le' ((length_list encNat).comp ns) (const work))
  have small := unary_le' ((length_list encNat).comp table.fst') (const carry)
  have output := (optionSome F).comp (cons' table outside_poly)
  exact (check.ite (small.ite output (const none)) (const none)).of_enc_eq (fun _ => by
    simp only [tryAt,Function.comp_def,decide_eq_true_eq])

private theorem find_bind {B C : Type} (xs : List B) (f : B → Option C) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem select_poly (work carry : Nat) : ComputableInPolyTime (select work carry) F (encOption F) := by
  have first := findWithInput (test := fun ts v => (tryAt work carry ts v).isSome)
    names_poly (optionIsSome (tryAt_poly work carry))
  refine (first.optionElimWithInput (body := fun ts v => tryAt work carry ts v)
    (const none) (tryAt_poly work carry)).of_enc_eq ?_
  intro ts
  rw [select,← find_bind]
  cases (names ts).find? (fun v => (tryAt work carry ts v).isSome) <;> rfl

theorem advance_poly (work carry : Nat) : ComputableInPolyTime (advance work carry) F F :=
  optionGetDWithInput (select_poly work carry) id'

private def recordBits (work carry bits : Nat) : Nat :=
  2*(carry*(2*bits+1)) + 1 + (ConsequenceClosure.shortWords palette work).length * (2*(7*carry)+1)

private theorem emitted_bits {work carry : Nat} {ts out : Network} {v : Nat} {bits : Nat}
    (hit : tryAt work carry ts v = some out) (allNames : ∀ v ∈ names ts,(encNat v).length ≤ bits) :
    (T (emit work ts v)).length ≤ recordBits work carry bits := by
  have width := (tryAt_info hit).2.2.1
  have header : (N (emit work ts v).1).length ≤ carry*(2*bits+1) := by
    refine (length_encList_le encNat _ (fun u h => allNames u ?_)).trans (Nat.mul_le_mul_right _ width)
    have con := (mem_neighbors.mp (emit_scope h)).1
    obtain ⟨t,ht,hv⟩ := mem_names.mp con
    exact mem_names.mpr ⟨t,(mem_bucket.mp ht).1,hv⟩
  have smallValue (x : Value) : (V x).length ≤ 3 := by
    cases x with
    | none => decide
    | some val => cases val <;> decide
  have wordSize (w : Word) (used : w ∈ (emit work ts v).2) : (W w).length ≤ 7*carry := by
    have short : w.length ≤ carry := (emit_row_length used).symm ▸ width
    have raw := (length_encList_le V w (fun x _ => smallValue x)).trans (Nat.mul_le_mul_right _ short)
    simpa [Nat.mul_comm] using raw
  have rowsSize := (length_encList_le W _ wordSize).trans
    (Nat.mul_le_mul_right _ (emit_rows_bound work ts v))
  simp only [length_encPair,recordBits]
  omega

private def addedBits (work carry bits : Nat) : Nat := 2*recordBits work carry bits+1

private theorem advance_growth (work carry : Nat) (ts : Network) (bits : Nat)
    (allNames : ∀ v ∈ names ts,(encNat v).length ≤ bits) :
    (F (advance work carry ts)).length ≤ (F ts).length + addedBits work carry bits := by
  cases found : select work carry ts with
  | none => simp [advance,found]
  | some out =>
    obtain ⟨v,_,hit⟩ := List.exists_of_findSome?_eq_some found
    have shape := (tryAt_info hit).2.2.2
    have rest : (F (outside ts v)).length ≤ (F ts).length :=
      length_encList_sublist T List.filter_sublist
    have emitted := emitted_bits hit allNames
    have entry : (F (emit work ts v :: outside ts v)).length =
        2*(T (emit work ts v)).length+1+(F (outside ts v)).length := by
      simp only [length_encList,List.map_cons,List.sum_cons]
    simp only [advance,found,Option.getD_some,shape,entry,addedBits]
    omega

theorem close_poly (work carry : Nat) : ComputableInPolyTime (close work carry) F F := by
  let inc (source : Network) := addedBits work carry (N (names source)).length
  let inv (source : Network) (i : Nat) (state : Network) :=
    names state ⊆ names source ∧ (F state).length ≤ (F source).length + i*inc source
  have sizes := names_poly.polyBounded_length
  have header := (PolyBounded.const 2).mul ((PolyBounded.const carry).mul
    (((PolyBounded.const 2).mul sizes).add (PolyBounded.const 1)))
  have rate : PolyBounded (fun source => (F source).length) inc := by
    exact ((PolyBounded.const 2).mul ((header.add (PolyBounded.const 1)).add
      (PolyBounded.const ((ConsequenceClosure.shortWords palette work).length * (2*(7*carry)+1))))).add
      (PolyBounded.const 1)
  have counted := (length_list encNat).comp names_poly
  have bound := PolyBounded.self.add (counted.polyBounded.mul rate)
  refine (iterate_spec counted id' (advance_poly work carry) inv ?_ ?_ bound ?_).1
  · intro ts
    exact ⟨fun _ h => h,by simp⟩
  · intro source i state _ ih
    have bits (v : Nat) (used : v ∈ names state) : (encNat v).length ≤ (N (names source)).length :=
      SizedListEncoding.length_elem_le (encA := encNat) (encL := N) _ _ (ih.1 used)
    have grows := advance_growth work carry state _ bits
    have prior := ih.2
    exact ⟨fun _ h => ih.1 ((advance_names work carry state).1 h),by
      rw [Nat.succ_mul]
      change _ ≤ (F source).length + _ at prior
      change _ ≤ (F state).length + inc source at grows
      omega⟩
  · intro source i state hi hs
    exact hs.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

theorem decideEliminate_poly (work carry : Nat) :
    ComputableInPolyTime (decideEliminate work carry) F (encOption encBool) := by
  have state := close_poly work carry
  have remaining := ((length_list encNat).comp names_poly).comp state
  have empt := unary_le' remaining (const 0)
  have lengthTest (xs : List Nat) : xs.isEmpty = decide (xs.length ≤ 0) := by cases xs <;> rfl
  have test : ComputableInPolyTime (fun ts => (names (close work carry ts)).isEmpty) F encBool :=
    empt.of_enc_eq (fun ts => congrArg encBool (lengthTest (names (close work carry ts))))
  have tested := check_poly.comp (state.prod (const (([],[]) : List Nat × Word)))
  exact test.ite ((optionSome encBool).comp tested) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope
