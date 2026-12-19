import ResidualChoiceFrontierRowEliminate

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev X := encPair F encNat

private theorem touching_poly :
    ComputableInPolyTime (fun p : (Network × Nat) × Table => p.2.1.contains p.1.2)
      (encPair X T) encBool :=
  contains (snd X T).fst' (fst X T).snd'

private theorem bucket_poly :
    ComputableInPolyTime (fun p : Network × Nat => SemanticScope.bucket p.1 p.2) X F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => t.1.contains p.2)
    (fst F encNat) touching_poly
  exact raw.of_enc_eq (fun _ => rfl)

private theorem outside_poly :
    ComputableInPolyTime (fun p : Network × Nat => SemanticScope.outside p.1 p.2) X F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => !t.1.contains p.2)
    (fst F encNat) (bool_not.comp touching_poly)
  exact raw.of_enc_eq (fun _ => rfl)

theorem tryFactor_poly (work carry : Nat) :
    ComputableInPolyTime (fun p : Network × Nat => tryFactor work carry p.1 p.2) X (encOption F) := by
  let ns := names_poly.comp bucket_poly
  let proposed := (factorize_poly carry).comp (SemanticScope.emit_poly work)
  have scope := bool_and' (contains ns (snd F encNat)) (unary_le' ((length_list encNat).comp ns) (const work))
  have small : ComputableInPolyTime (fitsParts carry) F encBool :=
    allWithInput (test := fun (_ : Network) (t : Table) => decide (t.1.length ≤ carry)) id'
      (unary_le' ((length_list encNat).comp (snd F T).fst') (const carry))
  have output := (optionSome F).comp (listAppend' proposed outside_poly)
  exact scope.ite ((small.comp proposed).ite output (const none)) (const none)

private theorem find_bind {B C : Type} (xs : List B) (f : B → Option C) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem selectFactor_poly (work carry : Nat) : ComputableInPolyTime (selectFactor work carry) F (encOption F) := by
  have first := findWithInput (test := fun ts v => (tryFactor work carry ts v).isSome)
    names_poly (optionIsSome (tryFactor_poly work carry))
  refine (first.optionElimWithInput (body := fun ts v => tryFactor work carry ts v)
    (const none) (tryFactor_poly work carry)).of_enc_eq ?_
  intro ts
  rw [selectFactor,← find_bind]
  cases (names ts).find? (fun v => (tryFactor work carry ts v).isSome) <;> rfl

theorem advanceFactor_poly (work carry : Nat) : ComputableInPolyTime (advanceFactor work carry) F F :=
  optionGetDWithInput (selectFactor_poly work carry) id'

private def recordBits (work carry bits : Nat) : Nat :=
  2*(carry*(2*bits+1)) + 1 + (ConsequenceClosure.shortWords palette work).length * (2*(7*carry)+1)

private theorem pieceBits {work carry bits : Nat} {ts out : Network} {v : Nat} {f : Table}
    (hit : tryFactor work carry ts v = some out) (used : f ∈ pieces work carry ts v)
    (allNames : ∀ v ∈ names ts,(encNat v).length ≤ bits) :
    (T f).length ≤ recordBits work carry bits := by
  have width := (tryFactor_info hit).2.2.1 f used
  have header : (N f.1).length ≤ carry*(2*bits+1) := by
    refine (length_encList_le encNat _ (fun u h => allNames u ?_)).trans (Nat.mul_le_mul_right _ width)
    have on := (SemanticScope.mem_neighbors.mp (SemanticScope.emit_scope (factorize_scope used h))).1
    obtain ⟨t,ht,hv⟩ := mem_names.mp on
    exact mem_names.mpr ⟨t,(SemanticScope.mem_bucket.mp ht).1,hv⟩
  have isProjection : ∃ b,f = project (SemanticScope.emit work ts v) b := by
    rcases List.mem_cons.mp used with rfl | more
    · exact ⟨[],rfl⟩
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp more
      exact ⟨b,rfl⟩
  obtain ⟨b,rfl⟩ := isProjection
  have smallValue (x : Value) : (V x).length ≤ 3 := by
    cases x with
    | none => decide
    | some val => cases val <;> decide
  have wordSize (w : Word) (hw : w ∈ (project (SemanticScope.emit work ts v) b).2) : (W w).length ≤ 7*carry := by
    have short : w.length ≤ carry := (row_projection_length hw).symm ▸ width
    have raw := (length_encList_le V w (fun x _ => smallValue x)).trans (Nat.mul_le_mul_right _ short)
    simpa [Nat.mul_comm] using raw
  have rowsBound := (project_rows_le (SemanticScope.emit work ts v) b).trans (SemanticScope.emit_rows_bound work ts v)
  have rowsSize := (length_encList_le W _ wordSize).trans (Nat.mul_le_mul_right _ rowsBound)
  simp only [length_encPair,recordBits]
  omega

private def addedBits (work carry bits : Nat) : Nat := (work+1)*(2*recordBits work carry bits+1)

private theorem advance_growth (work carry : Nat) (ts : Network) (bits : Nat)
    (allNames : ∀ v ∈ names ts,(encNat v).length ≤ bits) :
    (F (advanceFactor work carry ts)).length ≤ (F ts).length + addedBits work carry bits := by
  cases found : selectFactor work carry ts with
  | none => simp [advanceFactor,found]
  | some out =>
    obtain ⟨v,_,hit⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨_,fits,_,shape⟩ := tryFactor_info hit
    have rest : (F (SemanticScope.outside ts v)).length ≤ (F ts).length :=
      length_encList_sublist T List.filter_sublist
    have emitted : (F (pieces work carry ts v)).length ≤ addedBits work carry bits :=
      (length_encList_le T _ (fun f hot => pieceBits hit hot allNames)).trans
        (Nat.mul_le_mul_right _ (pieces_count (carry := carry) fits))
    have appendBits : (F (pieces work carry ts v ++ SemanticScope.outside ts v)).length =
        (F (pieces work carry ts v)).length + (F (SemanticScope.outside ts v)).length := by
      simp only [length_encList,List.map_append,List.sum_append]
    have changed : advanceFactor work carry ts = pieces work carry ts v ++ SemanticScope.outside ts v := by
      rw [advanceFactor,found,Option.getD_some,shape]
    rw [changed,appendBits]
    exact (Nat.add_le_add emitted rest).trans (Nat.le_of_eq (Nat.add_comm ..))

theorem closeFactor_poly (work carry : Nat) : ComputableInPolyTime (closeFactor work carry) F F := by
  let inc (source : Network) := addedBits work carry (N (names source)).length
  let inv (source : Network) (i : Nat) (state : Network) :=
    names state ⊆ names source ∧ (F state).length ≤ (F source).length + i*inc source
  have sizes := names_poly.polyBounded_length
  have header := (PolyBounded.const 2).mul ((PolyBounded.const carry).mul
    (((PolyBounded.const 2).mul sizes).add (PolyBounded.const 1)))
  have rate : PolyBounded (fun source => (F source).length) inc := by
    exact (PolyBounded.const (work+1)).mul (((PolyBounded.const 2).mul ((header.add (PolyBounded.const 1)).add
      (PolyBounded.const ((ConsequenceClosure.shortWords palette work).length * (2*(7*carry)+1))))).add
      (PolyBounded.const 1))
  have counted := (length_list encNat).comp names_poly
  have bound := PolyBounded.self.add (counted.polyBounded.mul rate)
  refine (iterate_spec counted id' (advanceFactor_poly work carry) inv ?_ ?_ bound ?_).1
  · intro ts
    exact ⟨fun _ h => h,by simp⟩
  · intro source i state _ ih
    have bits (v : Nat) (used : v ∈ names state) : (encNat v).length ≤ (N (names source)).length :=
      SizedListEncoding.length_elem_le (encA := encNat) (encL := N) _ _ (ih.1 used)
    have grows := advance_growth work carry state _ bits
    have prior := ih.2
    exact ⟨fun _ h => ih.1 ((advanceFactor_names work carry state).1 h),by
      rw [Nat.succ_mul]
      change _ ≤ (F source).length + _ at prior
      change _ ≤ (F state).length+inc source at grows
      omega⟩
  · intro source i state hi hs
    exact hs.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

theorem decideFactor_poly (work carry : Nat) :
    ComputableInPolyTime (decideFactor work carry) F (encOption encBool) :=
  (SemanticScope.decideEliminate_poly work carry).comp (closeFactor_poly work carry)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection
