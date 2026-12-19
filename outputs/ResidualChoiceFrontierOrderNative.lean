import ResidualChoiceFrontierOrderRun
import ResidualChoiceFrontierTablesNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encList encNat
private abbrev V := encOption encBool
private abbrev T := encPair N (encList (encList V))
private abbrev F := encList T
private abbrev S := encPair F F
private abbrev Q := encPair S T
private abbrev O := encOption S

private theorem erase_poly : ComputableInPolyTime (fun p : Network × Table => p.1.erase p.2)
    (encPair F T) F := by
  let I := encPair F T
  let J := encPair T encUnary
  let job := fst I J
  let loc := snd I J
  have indices := (zipIdx T).comp (fst F T)
  have found := findWithInput (test := fun (p : Network × Table) q => q.1 == p.2)
    indices (beq loc.fst' job.snd')
  have rest := listAppend' (listTakeWithInput job.fst' loc.snd')
    (listDropWithInput job.fst' (unary_add' loc.snd' (const 1)))
  refine (optionElimWithInput (body := fun p q => p.1.take q.2 ++ p.1.drop (q.2+1))
    found (fst F T) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q => q.1 == p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]

private theorem move_poly : ComputableInPolyTime (fun p : State × Table => move p.1 p.2) Q S := by
  let job := fst S T
  let t := snd S T
  exact (cons' t job.fst').prod (erase_poly.comp (job.snd'.prod t))

private theorem live_poly : ComputableInPolyTime (fun s : State => live s.1 s.2) S N := by
  let job := fst S encNat
  exact filterWithInput (test := fun s : State => (names s.2).contains)
    (names_poly.comp (fst F F))
    (contains (names_poly.comp job.snd') (snd S encNat))

private theorem empty_poly {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime (List.isEmpty : List A → Bool) (encList e) encBool := by
  refine (unary_le' (length_list e) (const 0)).of_enc_eq ?_
  intro l
  cases l <;> rfl

private theorem fits_poly : ComputableInPolyTime fits S encBool :=
  unary_le' ((length_list encNat).comp live_poly) (const 1)

private theorem idle_poly : ComputableInPolyTime idle S encBool := (empty_poly encNat).comp live_poly

private theorem passive_poly : ComputableInPolyTime (fun p : State × Table => passive p.1 p.2) Q encBool :=
  allWithInput (test := fun p : State × Table => (live p.1.1 p.1.2).contains)
    (live_poly.comp move_poly)
    (contains (live_poly.comp (fst Q encNat).fst') (snd Q encNat))

private theorem choose_poly : ComputableInPolyTime choose S (encOption T) := by
  have first := findWithInput (test := passive) (snd F F) passive_poly
  have fitting := findWithInput (test := fun s t => fits (move s t)) (snd F F) (fits_poly.comp move_poly)
  exact (first.optionElimWithInput (body := fun _ t => some t) fitting
    ((optionSome T).comp (snd S T))).of_enc_eq (fun s => by unfold choose; cases s.2.find? (passive s) <;> rfl)

private theorem guarded_poly : ComputableInPolyTime (fun p : State × Table => guarded p.1 p.2) Q O :=
  (fits_poly.comp move_poly).ite ((optionSome S).comp move_poly) (const none)

private theorem bind_poly {A B C : Type} {a : A ↪ List Bool} {b : B ↪ List Bool} {c : C ↪ List Bool}
    {f : A → Option B} {g : A → B → Option C}
    (fPoly : ComputableInPolyTime f a (encOption b))
    (gPoly : ComputableInPolyTime (fun p : A × B => g p.1 p.2) (encPair a b) (encOption c)) :
    ComputableInPolyTime (fun p => (f p).bind (g p)) a (encOption c) :=
  (fPoly.optionElimWithInput (body := g) (const none) gPoly).of_enc_eq (fun p => by cases f p <;> rfl)

private theorem inner_poly : ComputableInPolyTime inner O O := by
  let take := bind_poly choose_poly guarded_poly
  let active := (idle_poly.ite (optionSome S) take).comp (snd O S)
  exact bind_poly (id' (encIn := O)) active

private theorem pass_poly {test : State → Bool} {A : Type} {a : A ↪ List Bool} {f : A → Option State}
    (run : ComputableInPolyTime f a O) (verify : ComputableInPolyTime test S encBool) :
    ComputableInPolyTime (fun p => (f p).filter test) a O := by
  have testOne := (verify.ite (optionSome S) (const none)).comp (snd a S)
  exact (bind_poly run testOne).of_enc_eq (fun p => by
    cases f p with
    | none => rfl
    | some s => cases test s <;> rfl)

private theorem trace_bits {s q : State} (walk : Trace s q) :
    (O (some q)).length ≤ 2*(S s).length+2 := by
  have eq : (F (q.1++q.2)).length = (F (s.1++s.2)).length := by
    simp only [length_encList]
    exact (walk.perm.map _).sum_eq
  have appendSize (a b : Network) : (F (a++b)).length = (F a).length + (F b).length := by
    simp only [length_encList,List.map_append,List.sum_append]
  simp only [appendSize] at eq
  simp only [encOption_some,List.length_cons,length_encPair]
  omega

private theorem loop_poly {A : Type} {a : A ↪ List Bool} {count : A → Nat} {start : A → State}
    {step : Option State → Option State}
    (counted : ComputableInPolyTime count a encUnary) (starts : ComputableInPolyTime start a S)
    (steps : ComputableInPolyTime step O O) (stop : step none = none)
    (sound : ∀ {s q}, step (some s) = some q → Trace s q) :
    ComputableInPolyTime (fun p => step^[count p] (some (start p))) a O := by
  let inv (p : A) (_ : Nat) (current : Option State) := ∀ s, current = some s → Trace (start p) s
  have growth := ((PolyBounded.const 2).mul starts.polyBounded_length).add (PolyBounded.const 2)
  refine (iterate_spec counted ((optionSome S).comp starts) steps inv ?_ ?_ growth ?_).1
  · intro p s same
    cases same
    exact .same _
  · intro p _ cur _ ih q eq
    cases cur with
    | none => rw [stop] at eq; contradiction
    | some s => exact (ih s rfl).trans (sound eq)
  · intro p _ cur _ ih
    cases cur with
    | none => change 0 ≤ 2*(S (start p)).length+2; omega
    | some s => exact trace_bits (ih s rfl)

theorem chase_poly : ComputableInPolyTime chase S O :=
  pass_poly (loop_poly ((length_list T).comp (snd F F)) id' inner_poly rfl (fun h => (inner_sound h).1)) idle_poly

private theorem seed_poly : ComputableInPolyTime (fun p : State × Table => seed p.1 p.2) Q O :=
  bind_poly guarded_poly (chase_poly.comp (snd Q S))

private theorem find_bind {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

private theorem launch_poly : ComputableInPolyTime launch S O := by
  have first := findWithInput (test := fun s t => (seed s t).isSome) (snd F F) (optionIsSome seed_poly)
  exact (bind_poly first seed_poly).of_enc_eq (fun s => congrArg O (find_bind s.2 (seed s)).symm)

private theorem closed_poly : ComputableInPolyTime (fun s : State => s.2.isEmpty) S encBool :=
  (empty_poly T).comp (snd F F)

private theorem outer_poly : ComputableInPolyTime outer O O :=
  bind_poly (id' (encIn := O)) ((closed_poly.ite (optionSome S) launch_poly).comp (snd O S))

theorem schedule_poly : ComputableInPolyTime schedule F (encOption F) := by
  let start : ComputableInPolyTime (fun ts : Network => ([],ts)) F S := (const []).prod id'
  have seek := loop_poly (length_list T) start outer_poly rfl outer_sound
  exact optionMapWithInput (f := fun (_ : Network) (s : State) => s.1.reverse) (pass_poly seek closed_poly)
    ((listReverse T).comp (snd F S).fst')

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order
