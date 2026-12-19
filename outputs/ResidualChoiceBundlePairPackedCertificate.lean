import ResidualChoiceBundlePairCertificate

/-! For catalogues with menus of at most three consecutive options, fold the three
positions onto the first position. The layout is itself checked before this shortcut is used. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Certificate.Packed

open Interface (Cell)

structure Layout where
  heads : Nat
  second : Nat
  third : Nat

abbrev Locations := List (Group × Nat)
abbrev Stamp := Entry × Nat

def headFor (locations : Locations) (g : Group) : Nat :=
  ((locations.find? (fun p => p.1 == g)).map Prod.snd).getD 0

def positions (layout : Layout) (allowed : Nat) : Nat :=
  (allowed &&& layout.heads) ||| ((allowed &&& layout.second) / 2) |||
    ((allowed &&& layout.third) / 4)

def covers (layout : Layout) (allowed skip : Nat) : Bool :=
  (((positions layout allowed ||| skip) &&& layout.heads) == layout.heads)

def goodLocation (layout : Layout) (head mask : Nat) : Bool :=
  layout.heads.testBit head && mask.testBit head &&
    (!layout.second.testBit (head+1) || mask.testBit (head+1)) &&
    (!layout.third.testBit (head+2) || mask.testBit (head+2))

def links (layout : Layout) (rows : Mask) (a b : Stamp) : Bool :=
  !((marked rows a.1).testBit b.1.2) ||
    (a.1.1.1 != b.1.1.1 && Support.compatible a.1.1.2 b.1.1.2 &&
      covers layout (marked rows a.1 &&& marked rows b.1) (2^a.2 ||| 2^b.2))

def outgoing (items : List Entry) (rows : Mask) (mask : Nat) : Nat :=
  items.foldr (fun x acc => if mask.testBit x.2 then marked rows x ||| acc else acc) 0

def check (cells : Family) (rows : Mask) (layout : Layout) (locations : Locations) : Bool :=
  let items := catalog cells
  let groups := maskRows items cells
  let head := headFor locations
  let stamps := items.map (fun x => (x,head x.1.1))
  distinctList (cells.map (head ∘ Prod.fst)) &&
    groups.all (fun g => goodLocation layout (head g.1.1) g.2) &&
    stamps.all (fun a => stamps.all (links layout rows a)) &&
    groups.all (fun g => covers layout (outgoing items rows g.2) (2^(head g.1.1)))

private theorem projected {layout : Layout} {head mask allowed skip : Nat}
    (good : goodLocation layout head mask = true) (all : covers layout allowed skip = true)
    (on : skip.testBit head = false) : (allowed &&& mask) ≠ 0 := by
  have observations : ((layout.heads.testBit head = true ∧ mask.testBit head = true) ∧
      (layout.second.testBit (head+1) = false ∨ mask.testBit (head+1) = true)) ∧
      (layout.third.testBit (head+2) = false ∨ mask.testBit (head+2) = true) := by
    simpa only [goodLocation,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] using good
  have same := congrArg (fun n : Nat => n.testBit head) (beq_iff_eq.mp all)
  have atHead : (positions layout allowed).testBit head = true := by
    simpa only [Nat.testBit_land,Nat.testBit_lor,on,observations.1.1.1,Bool.or_false,Bool.and_true]
      using same
  have options : (allowed.testBit head = true ∧ layout.heads.testBit head = true) ∨
        (allowed.testBit (head+1) = true ∧ layout.second.testBit (head+1) = true) ∨
        (allowed.testBit (head+2) = true ∧ layout.third.testBit (head+2) = true) := by
    have bits := atHead
    change (((allowed &&& layout.heads) ||| ((allowed &&& layout.second) / 2^1) |||
      ((allowed &&& layout.third) / 2^2))).testBit head = true at bits
    simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_div_two_pow,Bool.or_eq_true,
      Bool.and_eq_true] at bits
    exact bits.elim (fun first => first.elim Or.inl (fun x => Or.inr (Or.inl x)))
      (fun x => Or.inr (Or.inr x))
  apply bitIntersection.mpr
  rcases options with h | h | h
  · exact ⟨head,h.1,observations.1.1.2⟩
  · exact ⟨head+1,h.1,observations.1.2.resolve_left (by simp [h.2])⟩
  · exact ⟨head+2,h.1,observations.2.resolve_left (by simp [h.2])⟩

private theorem outgoing_exact (items : List Entry) (rows : Mask) (mask bit : Nat) :
    (outgoing items rows mask).testBit bit = true ↔
      ∃ p ∈ items, mask.testBit p.2 = true ∧ (marked rows p).testBit bit = true := by
  induction items with
  | nil => simp [outgoing]
  | cons a rest ih =>
    have step : outgoing (a::rest) rows mask =
        if mask.testBit a.2 then marked rows a ||| outgoing rest rows mask else outgoing rest rows mask := rfl
    rw [step]
    by_cases mark : mask.testBit a.2 = true
    · rw [ite_eq_left mark,Nat.testBit_lor,Bool.or_eq_true,ih]
      constructor
      · rintro (first | ⟨p,h,b,t⟩)
        · exact ⟨a,List.mem_cons_self,mark,first⟩
        · exact ⟨p,List.mem_cons_of_mem _ h,b,t⟩
      · rintro ⟨p,h,b,t⟩
        rcases List.mem_cons.mp h with rfl | next
        · exact Or.inl t
        · exact Or.inr ⟨p,next,b,t⟩
    · rw [ite_eq_right mark,ih]
      constructor
      · rintro ⟨p,h,b,t⟩
        exact ⟨p,List.mem_cons_of_mem _ h,b,t⟩
      · rintro ⟨p,h,b,t⟩
        rcases List.mem_cons.mp h with rfl | next
        · exact (mark b).elim
        · exact ⟨p,next,b,t⟩

theorem check_survives_and_passes {cells : Family} {rows : Mask} {layout : Layout} {locations : Locations}
    (verified : check cells rows layout locations = true) :
    decode (catalog cells) rows ⊆ (close cells).2 ∧ passes (close cells) = true := by
  let items := catalog cells
  let groups := maskRows items cells
  let head := headFor locations
  let stamps := items.map (fun x => (x,head x.1.1))
  have facts : ((distinctList (cells.map (head ∘ Prod.fst)) = true ∧
      groups.all (fun g => goodLocation layout (head g.1.1) g.2) = true) ∧
      stamps.all (fun a => stamps.all (links layout rows a)) = true) ∧
      groups.all (fun g => covers layout (outgoing items rows g.2) (2^(head g.1.1))) = true := by
    simpa only [check,Bool.and_eq_true] using verified
  have distinct : (cells.map (head ∘ Prod.fst)).Nodup := by
    simpa only [distinctList,beq_iff_eq,List.nodup_iff_length_dedup_eq] using facts.1.1.1
  have good (a : Cell × Nat) (ha : a ∈ groups) : goodLocation layout (head a.1.1) a.2 = true :=
    List.all_eq_true.mp facts.1.1.2 a ha
  have represented (a : Cell × Nat) (ha : a ∈ groups) : a.1 ∈ cells := by
    obtain ⟨_,found,rfl⟩ := List.mem_map.mp ha
    exact found
  have offered (a : Entry) (ha : a ∈ items) : ∃ d ∈ cells, a.1.1 = d.1 := by
    have listed := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ha)
    obtain ⟨d,hd,here⟩ := List.mem_flatMap.mp listed
    exact ⟨d,hd,((offers_exact _ _).mp here).1⟩
  have unique (a b : Cell) (ha : a ∈ cells) (hb : b ∈ cells) (ne : a.1 ≠ b.1) :
      head a.1 ≠ head b.1 :=
    fun same => ne (congrArg Prod.fst (List.inj_on_of_nodup_map distinct ha hb same))
  have skipOff {i j : Nat} (different : i ≠ j) : (2^i).testBit j = false := by
    rw [Nat.testBit_two_pow]
    simp [different]
  apply check_parts (rows := rows) (cells := cells)
  · intro a ha b hb
    have checked := List.all_eq_true.mp (List.all_eq_true.mp facts.1.2
      (a,head a.1.1) (List.mem_map_of_mem ha)) (b,head b.1.1) (List.mem_map_of_mem hb)
    by_cases bit : (marked rows a).testBit b.2 = true
    · have info : (a.1.1 ≠ b.1.1 ∧ Support.compatible a.1.2 b.1.2 = true) ∧
          covers layout (marked rows a &&& marked rows b) (2^(head a.1.1) ||| 2^(head b.1.1)) = true := by
        simpa only [links,bit,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne] using checked
      simp only [validLink,bit,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne]
      refine ⟨info.1,List.all_eq_true.mpr (fun d hd => ?_)⟩
      by_cases first : d.1.1 = a.1.1
      · simp [through,first]
      by_cases second : d.1.1 = b.1.1
      · simp [through,second]
      obtain ⟨x,hx,xkey⟩ := offered a ha
      obtain ⟨y,hy,ykey⟩ := offered b hb
      have neA : head a.1.1 ≠ head d.1.1 :=
        xkey.symm ▸ unique x d.1 hx (represented d hd) (xkey ▸ Ne.symm first)
      have neB : head b.1.1 ≠ head d.1.1 :=
        ykey.symm ▸ unique y d.1 hy (represented d hd) (ykey ▸ Ne.symm second)
      have none := projected (good d hd) info.2 (by
        rw [Nat.testBit_lor,skipOff neA,skipOff neB]
        rfl)
      simpa [through,first,second] using none
    · have absent := Bool.eq_false_iff.mpr bit
      simp [validLink,absent]
  · intro a ha
    have loc := good a ha
    have headBit : a.2.testBit (head a.1.1) = true := by
      simp only [goodLocation,Bool.and_eq_true] at loc
      exact loc.1.1.2
    refine ⟨fun zero => by simp [zero] at headBit,fun b hb => ?_⟩
    by_cases same : a.1.1 = b.1.1
    · simp [livePair,same]
    have yes := List.all_eq_true.mp facts.2 a ha
    have neq := unique a.1 b.1 (represented a ha) (represented b hb) same
    obtain ⟨i,available,group⟩ := bitIntersection.mp (projected (good b hb) yes (skipOff neq))
    obtain ⟨p,hp,first,last⟩ := (outgoing_exact items rows a.2 i).mp available
    have nonzero := bitIntersection.mpr ⟨i,last,group⟩
    rw [livePair,Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨p,hp,(Bool.and_eq_true _ _).mpr ⟨first,bne_iff_ne.mpr nonzero⟩⟩)

theorem check_sound {cells : Family} {rows : Mask} {layout : Layout} {locations : Locations}
    (verified : check cells rows layout locations = true) : passes (close cells) = true :=
  (check_survives_and_passes verified).2

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Certificate.Packed
