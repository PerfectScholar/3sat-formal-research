import ResidualChoiceBundleReduction
import ResidualChoiceBundleNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Interface

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encFamily
private abbrev G := encPair encUnary (encOption encUnary)
private abbrev C := encSum encNat encVertex
private abbrev B := encList C
private abbrev Menu := encList B
private abbrev A := encPair G Menu
private abbrev FG := encPair F G

private theorem reserves_poly : ComputableInPolyTime
    (fun p : ((Family × Group) × Color) => reserveElsewhere p.1.1 p.1.2 p.2)
    (encPair FG C) encBool := by
  let ctx := encPair FG C
  let p := fst ctx A
  let a := snd ctx A
  let env := encPair ctx A
  have different := bool_not.comp (beq a.fst' p.fst'.snd')
  let here := fst env B
  let b := snd env B
  have all := allWith (test := fun (p : ((((Family × Group) × Color) × Cell)) × Bundle) =>
      p.2.contains p.1.1.2)
    (contains b here.fst'.snd') id' a.snd'
  exact anyWithInput (test := fun (p : (Family × Group) × Color) (a : Cell) =>
    (a.1 != p.1.2) && a.2.all (fun b => b.contains p.2))
    (fst FG C).fst' (bool_and' different all)

private theorem forceMenu_poly : ComputableInPolyTime
    (fun p : Family × Cell => p.2.2.filter (fun b => b.all (fun c => !reserveElsewhere p.1 p.2.1 c)))
    (encPair F A) Menu := by
  let input := encPair F A
  let env := encPair input B
  let here := fst env C
  let c := snd env C
  have check := bool_not.comp (reserves_poly.comp
    ((here.fst'.fst'.prod here.fst'.snd'.fst').prod c))
  have all := allWith (test := fun (p : ((Family × Cell) × Bundle) × Color) =>
    !reserveElsewhere p.1.1.1 p.1.1.2.1 p.2)
    check id' (snd input B)
  exact filterWithInput (test := fun (p : Family × Cell) (b : Bundle) =>
    b.all (fun c => !reserveElsewhere p.1 p.2.1 c)) (snd F A).snd' all

theorem forceFilter_poly : ComputableInPolyTime forceFilter F F := by
  have built := (snd F A).fst'.prod forceMenu_poly
  have out := mapWithInput (f := fun (cells : Family) (a : Cell) =>
    (a.1,a.2.filter (fun b => b.all (fun c => !reserveElsewhere cells a.1 c))))
    (id' (encIn := F)) built
  exact out.of_enc_eq (fun _ => rfl)

private theorem flattenMenu_poly : ComputableInPolyTime (fun bs : List Bundle => bs.flatten) Menu B :=
  (flatMapWithInput (f := fun (_ : List Bundle) b => b) id' (snd Menu B)).of_enc_eq
    (fun bs => by simp [List.flatMap_def])

private theorem shared_poly : ComputableInPolyTime
    (fun p : (Family × Group) × Color => shared p.1.1 p.1.2 p.2)
    (encPair FG C) encBool := by
  let ctx := encPair FG C
  let p := fst ctx A
  let a := snd ctx A
  have different := bool_not.comp (beq a.fst' p.fst'.snd')
  have seen := contains (flattenMenu_poly.comp a.snd') p.snd'
  exact anyWithInput (test := fun (p : (Family × Group) × Color) (a : Cell) =>
    (a.1 != p.1.2) && a.2.flatten.contains p.2)
    (fst FG C).fst' (bool_and' different seen)

private theorem erasePrivate_poly : ComputableInPolyTime
    (fun p : (Family × Group) × Bundle => erasePrivate p.1.1 p.1.2 p.2)
    (encPair FG B) B := by
  let input := encPair FG B
  have test := shared_poly.comp ((fst input C).fst'.prod (snd input C))
  exact filterWithInput (test := fun (p : (Family × Group) × Bundle) (c : Color) =>
    shared p.1.1 p.1.2 c) (snd FG B) test

theorem project_poly : ComputableInPolyTime project F F := by
  let ctx := fst (encPair F A) B
  let b := snd (encPair F A) B
  have erased := erasePrivate_poly.comp ((ctx.fst'.prod ctx.snd'.fst').prod b)
  have bundles := mapWithInput (f := fun (p : Family × Cell) b => erasePrivate p.1 p.2.1 b)
    (snd F A).snd' erased
  exact mapWithInput (f := fun (cells : Family) (a : Cell) => (a.1,a.2.map (erasePrivate cells a.1)))
    id' ((snd F A).fst'.prod bundles)

private theorem contained_poly : ComputableInPolyTime (fun p : Bundle × Bundle => contained p.1 p.2)
    (encPair B B) encBool :=
  allWith (test := fun (p : Bundle × Color) => p.1.contains p.2)
    (contains (fst B C) (snd B C)) (snd B B) (fst B B)

private theorem proper_poly : ComputableInPolyTime (fun p : Bundle × Bundle => proper p.1 p.2)
    (encPair B B) encBool :=
  bool_and' contained_poly (bool_not.comp (contained_poly.comp ((snd B B).prod (fst B B))))

private theorem minimal_poly : ComputableInPolyTime minimal Menu Menu := by
  let args := fst (encPair Menu B) B
  let other := snd (encPair Menu B) B
  have better := anyWithInput (test := fun (p : List Bundle × Bundle) b => proper b p.2)
    (fst Menu B) (proper_poly.comp (other.prod args.snd'))
  exact filterWithInput (test := fun (opts : List Bundle) b => !opts.any (fun a => proper a b))
    id' (bool_not.comp better)

theorem trimMenus_poly : ComputableInPolyTime trimMenus F F := by
  let cell := snd F A
  let filtered := minimal_poly.comp ((AutarkyProfile.dedup_poly B).comp cell.snd')
  exact mapWithInput (f := fun (_ : Family) (a : Cell) => (a.1,minimal a.2.dedup)) id'
    (cell.fst'.prod filtered)

theorem step_poly : ComputableInPolyTime step F F := trimMenus_poly.comp (project_poly.comp forceFilter_poly)

private theorem sublist_size {α : Type} (enc : α ↪ List Bool) {as bs : List α}
    (sub : List.Sublist as bs) :
    (encList enc as).length ≤ (encList enc bs).length ∧
      ((encList enc as).length = (encList enc bs).length → as = bs) := by
  have encoded : List.Sublist (encList enc as) (encList enc bs) := sub.flatMap (frame ∘ enc)
  exact ⟨encoded.length_le,fun size => (encList enc).injective (encoded.eq_of_length size)⟩

private theorem map_size {α : Type} (enc : α ↪ List Bool) (edit : α → α) (xs : List α)
    (localSize : ∀ a ∈ xs, (enc (edit a)).length ≤ (enc a).length ∧
      ((enc (edit a)).length = (enc a).length → edit a = a)) :
    (encList enc (xs.map edit)).length ≤ (encList enc xs).length ∧
      ((encList enc (xs.map edit)).length = (encList enc xs).length → xs.map edit = xs) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have head := localSize a List.mem_cons_self
    have tail := ih (fun d hd => localSize d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons,encList_cons,List.length_append,length_frame]
    refine ⟨by omega,fun size => ?_⟩
    rw [head.2 (by omega),tail.2 (by omega)]

private theorem cell_size {g : Group} {as bs : List Bundle}
    (h : (Menu as).length ≤ (Menu bs).length ∧ ((Menu as).length = (Menu bs).length → as = bs)) :
    (A (g,as)).length ≤ (A (g,bs)).length ∧ (((A (g,as)).length = (A (g,bs)).length) → (g,as) = (g,bs)) := by
  simp only [length_encPair]
  exact ⟨by omega,fun same => congrArg (fun menus => (g,menus)) (h.2 (by omega))⟩

theorem filterMenus_size (test : Cell → Bundle → Bool) (cells : Family) :
    let out := cells.map (fun a => (a.1,a.2.filter (test a)))
    (F out).length ≤ (F cells).length ∧
      ((F out).length = (F cells).length → out = cells) :=
  map_size A _ _ (fun _ _ => cell_size (sublist_size B List.filter_sublist))

private theorem projection_size (cells : Family) :
    (F (project cells)).length ≤ (F cells).length ∧
      ((F (project cells)).length = (F cells).length → project cells = cells) :=
  map_size A _ _ (fun _ _ => cell_size (map_size B _ _ (fun _ _ => sublist_size C List.filter_sublist)))

private theorem menus_size (cells : Family) :
    (F (trimMenus cells)).length ≤ (F cells).length ∧
      ((F (trimMenus cells)).length = (F cells).length → trimMenus cells = cells) :=
  map_size A _ _ (fun _ _ => cell_size (sublist_size B (List.filter_sublist.trans (List.dedup_sublist _))))

theorem step_size (cells : Family) :
    (F (step cells)).length ≤ (F cells).length ∧
      ((F (step cells)).length = (F cells).length → step cells = cells) := by
  have a := filterMenus_size (fun a b => b.all (fun c => !reserveElsewhere cells a.1 c)) cells
  change (F (forceFilter cells)).length ≤ (F cells).length ∧
    ((F (forceFilter cells)).length = (F cells).length → forceFilter cells = cells) at a
  have b := projection_size (forceFilter cells)
  have c := menus_size (project (forceFilter cells))
  refine ⟨c.1.trans (b.1.trans a.1),fun eq => ?_⟩
  change (F (trimMenus (project (forceFilter cells)))).length = (F cells).length at eq
  unfold step
  exact (c.2 (by omega)).trans ((b.2 (by omega)).trans (a.2 (by omega)))

private theorem bounded_iterate_size (edit : Family → Family)
    (size : ∀ xs, (F (edit xs)).length ≤ (F xs).length)
    (cells : Family) (n : Nat) : (F (edit^[n] cells)).length ≤ (F cells).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (size _).trans ih

def normalizeBy (edit : Family → Family) (cells : Family) : Family :=
  edit^[(F cells).length] cells

theorem normalizeBy_fixed (edit : Family → Family)
    (size : ∀ xs, (F (edit xs)).length ≤ (F xs).length ∧
      ((F (edit xs)).length = (F xs).length → edit xs = xs))
    (cells : Family) : edit (normalizeBy edit cells) = normalizeBy edit cells := by
  have fixed (fuel : Nat) (xs : Family) (enough : (F xs).length ≤ fuel) :
      edit (edit^[fuel] xs) = edit^[fuel] xs := by
    induction fuel generalizing xs with
    | zero =>
      have progress := size xs
      exact progress.2 (by omega)
    | succ fuel ih =>
      by_cases settled : edit xs = xs
      · simpa [Function.iterate_fixed settled] using settled
      · have progress := size xs
        have shorter : (F (edit xs)).length < (F xs).length := by
          by_contra h
          exact settled (progress.2 (by omega))
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact fixed (F cells).length cells le_rfl

theorem normalizeBy_eq_fixed {edit : Family → Family} {cells settled : Family} {n : Nat}
    (reached : edit^[n] cells = settled) (fixed : edit settled = settled)
    (room : n ≤ (F cells).length) : normalizeBy edit cells = settled := by
  obtain ⟨rest,size⟩ := Nat.exists_eq_add_of_le room
  rw [normalizeBy,size,Nat.add_comm n rest,Function.iterate_add_apply,reached,Function.iterate_fixed fixed]

theorem normalizeBy_keys (edit : Family → Family) (keys : ∀ xs, (edit xs).map Prod.fst = xs.map Prod.fst)
    (cells : Family) : (normalizeBy edit cells).map Prod.fst = cells.map Prod.fst := by
  unfold normalizeBy
  have keeps (n : Nat) : (edit^[n] cells).map Prod.fst = cells.map Prod.fst := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',keys,ih]
  exact keeps _

theorem normalizeBy_exact (edit : Family → Family) (keys : ∀ xs, (edit xs).map Prod.fst = xs.map Prod.fst)
    (exactStep : ∀ {xs}, (xs.map Prod.fst).Nodup → (Packable (edit xs) ↔ Packable xs))
    {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (normalizeBy edit cells) ↔ Packable cells := by
  unfold normalizeBy
  have keeps (n : Nat) : (edit^[n] cells).map Prod.fst = cells.map Prod.fst ∧
      (Packable (edit^[n] cells) ↔ Packable cells) := by
    induction n with
    | zero => exact ⟨rfl,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',keys]
      exact ⟨ih.1,(exactStep (ih.1.symm ▸ unique)).trans ih.2⟩
  exact (keeps _).2

theorem normalizeBy_poly (edit : Family → Family) (cost : ComputableInPolyTime edit F F)
    (size : ∀ xs, (F (edit xs)).length ≤ (F xs).length) :
    ComputableInPolyTime (normalizeBy edit) F F := by
  have bits : ComputableInPolyTime (fun cells : Family => F cells) F encBits :=
    (id' (encIn := F)).of_enc_eq (fun _ => rfl)
  have count := Internal.DecoderWords.unary_degree.computableInPolyTime.comp bits
  have limit : PolyBounded (fun cells : Family => (F cells).length) (fun cells => (F cells).length) :=
    (id' (encIn := F)).polyBounded_length
  exact iterate (step := edit) count (id' (encIn := F)) cost limit
    (fun cells n _ => bounded_iterate_size edit size cells n)

def normalize (cells : Family) : Family := normalizeBy step cells

theorem iterate_size (cells : Family) (n : Nat) : (F (step^[n] cells)).length ≤ (F cells).length :=
  bounded_iterate_size step (fun xs => (step_size xs).1) cells n

theorem normalize_fixed (cells : Family) : step (normalize cells) = normalize cells :=
  normalizeBy_fixed step step_size cells

theorem normalize_eq_fixed {cells settled : Family} {n : Nat}
    (reached : step^[n] cells = settled) (fixed : step settled = settled)
    (room : n ≤ (F cells).length) : normalize cells = settled :=
  normalizeBy_eq_fixed reached fixed room

theorem normalize_keys (cells : Family) : (normalize cells).map Prod.fst = cells.map Prod.fst :=
  normalizeBy_keys step step_keys cells

theorem normalize_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (normalize cells) ↔ Packable cells :=
  normalizeBy_exact step step_keys step_exact unique

theorem normalize_poly : ComputableInPolyTime normalize F F :=
  normalizeBy_poly step step_poly (fun xs => (step_size xs).1)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Interface
