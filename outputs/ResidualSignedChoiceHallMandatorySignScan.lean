import ResidualSignedChoiceHallMandatoryMatching

/-! Recognize when the two signs of each free variable can be pooled before matching. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Choices := List (List Nat × List Nat)
abbrev SignQuery := List Nat × List Nat × Choices

def mergeSigns (q : SignQuery) : TokenQuery := (q.1,q.2.1,q.2.2.map fun row => row.1 ++ row.2)

def menuAt (q : SignQuery) (i : Fin (mergeSigns q).2.2.length) (s : Bool) : List Nat :=
  let pair := q.2.2[i.val]'(by simpa [mergeSigns] using i.isLt)
  if s then pair.2 else pair.1

def signOptions (q : SignQuery) (i : Fin (mergeSigns q).2.2.length) (s : Bool) : Finset (Token (mergeSigns q)) :=
  Finset.univ.filter (fun v => v.val ∈ menuAt q i s)

def pendingIn (pending menu : List Nat) : List Nat := (menu.filter pending.contains).dedup

def narrowMenu (pending menu : List Nat) : Bool := decide ((pendingIn pending menu).length ≤ 1)

def thinCheck (q : SignQuery) : Bool := q.2.2.all (fun p => narrowMenu q.2.1 p.1 && narrowMenu q.2.1 p.2)

def signedMatch (q : SignQuery) : Option Bool :=
  if thinCheck q then some (mandatoryMatch (mergeSigns q)) else none

theorem union_exact (q : SignQuery) (i : Fin (mergeSigns q).2.2.length) :
    tokenOptions (mergeSigns q) i = alternatives (signOptions q) i := by
  ext v
  constructor
  · intro used
    have atRow := (Finset.mem_filter.mp used).2
    have listed : v.val ∈ menuAt q i false ++ menuAt q i true := by simpa [mergeSigns,menuAt] using atRow
    apply Finset.mem_union.mpr
    rcases List.mem_append.mp listed with left | right
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,left⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,right⟩)
  · intro used
    have atMenu : v.val ∈ menuAt q i false ++ menuAt q i true := by
      apply List.mem_append.mpr
      rcases Finset.mem_union.mp used with left | right
      · exact Or.inl (Finset.mem_filter.mp left).2
      · exact Or.inr (Finset.mem_filter.mp right).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simpa [mergeSigns,menuAt] using atMenu⟩

theorem menu_scoped {q : SignQuery} (formed : TokenFormed (mergeSigns q))
    (i : Fin (mergeSigns q).2.2.length) (b : Bool) : menuAt q i b ⊆ q.1 := by
  let row := q.2.2[i.val]'(by simpa [mergeSigns] using i.isLt)
  have placed : row.1 ++ row.2 ∈ (mergeSigns q).2.2 := List.mem_map_of_mem (List.getElem_mem _)
  have known := formed.2.2 _ placed
  cases b
  · exact fun _ used => known (List.mem_append.mpr (Or.inl used))
  · exact fun _ used => known (List.mem_append.mpr (Or.inr used))

theorem thinMenu_exact {q : SignQuery} (formed : TokenFormed (mergeSigns q))
    (i : Fin (mergeSigns q).2.2.length) (b : Bool) : narrowMenu q.2.1 (menuAt q i b) = true ↔
    (signOptions q i b ∩ demanded (mergeSigns q)).card ≤ 1 := by
  have image : (signOptions q i b ∩ demanded (mergeSigns q)).image Subtype.val = (pendingIn q.2.1 (menuAt q i b)).toFinset := by
    ext v
    simp only [Finset.mem_image,Finset.mem_inter,signOptions,demanded,Finset.mem_filter,Finset.mem_univ,true_and,
      List.mem_toFinset,pendingIn,List.mem_dedup,List.mem_filter,List.contains_iff_mem]
    constructor
    · rintro ⟨w,used,rfl⟩; exact used
    · rintro ⟨used,required⟩
      exact ⟨⟨v,List.mem_toFinset.mpr (menu_scoped formed i b used)⟩,⟨used,required⟩,rfl⟩
  have size : (signOptions q i b ∩ demanded (mergeSigns q)).card = (pendingIn q.2.1 (menuAt q i b)).length := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective,image]
    exact List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [narrowMenu,decide_eq_true_eq,size]

theorem thinCheck_exact {q : SignQuery} (formed : TokenFormed (mergeSigns q)) : thinCheck q = true ↔
    ∀ i b,(signOptions q i b ∩ demanded (mergeSigns q)).card ≤ 1 := by
  rw [thinCheck,List.all_eq_true]
  constructor
  · intro scans i s
    let pair := q.2.2[i.val]'(by simpa [mergeSigns] using i.isLt)
    have both := Bool.and_eq_true_iff.mp (scans pair (List.getElem_mem _))
    cases s
    · exact (thinMenu_exact formed i false).mp both.1
    · exact (thinMenu_exact formed i true).mp both.2
  · intro scan pair used
    obtain ⟨j,bound,rfl⟩ := List.mem_iff_getElem.mp used
    let i : Fin (mergeSigns q).2.2.length := ⟨j,by simpa [mergeSigns] using bound⟩
    exact Bool.and_eq_true_iff.mpr ⟨(thinMenu_exact formed i false).mpr (scan i false),
      (thinMenu_exact formed i true).mpr (scan i true)⟩

theorem signedMatch_correct {q : SignQuery} (formed : TokenFormed (mergeSigns q)) (narrow : thinCheck q = true) :
    signedMatch q = some true ↔ ∃ choose : Fin (mergeSigns q).2.2.length → Bool,
      Fits (fun i => signOptions q i (choose i)) (fun _ => 1) ∧
      Covers (demanded (mergeSigns q)) (fun i => signOptions q i (choose i)) := by
  have thin := (thinCheck_exact formed).mp narrow
  rw [signedMatch,ite_eq_left narrow,Option.some.injEq,mandatoryMatch_exact formed]
  have same (i : Fin (mergeSigns q).2.2.length) :
      ((alternatives (signOptions q) i).filter (fun (_ : Token (mergeSigns q)) => 1 ≤ 1)) = tokenOptions (mergeSigns q) i := by
    simp [union_exact]
  have unit := unit_capacity_iff (required := demanded (mergeSigns q)) (options := alternatives (signOptions q))
    (capacity := fun _ => 1) (fun _ => Nat.le_refl 1)
  rw [funext same] at unit
  exact unit.symm.trans (choose_signs_iff_mandatory thin (fun _ _ => Nat.le_refl 1)).symm

set_option maxHeartbeats 1150000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev Menu := encPair V V
private abbrev Menus := encList Menu
private abbrev A := encList V
abbrev encSignQuery : SignQuery ↪ List Bool := encPair V (encPair V Menus)

theorem mergeSigns_poly : ComputableInPolyTime mergeSigns encSignQuery encTokenQuery := by
  let p := snd V (encPair V Menus)
  have merge := map (listAppend' (fst V V) (snd V V))
  exact (fst V (encPair V Menus)).prod (p.fst'.prod (merge.comp p.snd'))

theorem pendingIn_poly : ComputableInPolyTime (fun p : List Nat × List Nat => pendingIn p.1 p.2) Menu V := by
  let data := fst Menu N
  let value := snd Menu N
  exact (AutarkyProfile.dedup_poly N).comp
    (filterWithInput (test := fun (p : List Nat × List Nat) n => p.1.contains n) (snd V V)
      (contains data.fst' value))

theorem thinCheck_poly : ComputableInPolyTime thinCheck encSignQuery B := by
  let I := encPair encSignQuery Menu
  let data := fst encSignQuery Menu
  let pair := snd encSignQuery Menu
  let pending := data.snd'.fst'
  have narrow : ComputableInPolyTime (fun p : List Nat × List Nat => narrowMenu p.1 p.2) Menu B :=
    unary_le' ((length_list N).comp pendingIn_poly) (const 1)
  have left : ComputableInPolyTime (fun p : SignQuery × (List Nat × List Nat) => narrowMenu p.1.2.1 p.2.1) I B :=
    narrow.comp (pending.prod pair.fst')
  have right : ComputableInPolyTime (fun p : SignQuery × (List Nat × List Nat) => narrowMenu p.1.2.1 p.2.2) I B :=
    narrow.comp (pending.prod pair.snd')
  exact allWithInput (test := fun (q : SignQuery) (r : List Nat × List Nat) => narrowMenu q.2.1 r.1 && narrowMenu q.2.1 r.2)
    ((snd V (encPair V Menus)).snd')
    (bool_and' left right)

theorem signedMatch_poly : ComputableInPolyTime signedMatch encSignQuery (encOption B) :=
  thinCheck_poly.ite ((optionSome B).comp (mandatoryMatch_poly.comp mergeSigns_poly)) (const none)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
