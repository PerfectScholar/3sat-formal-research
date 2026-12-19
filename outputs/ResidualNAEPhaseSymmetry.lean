import ResidualNAECharged

/-! Complementary phases share an answer, and the pinned connected formula loses this symmetry. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

def flipLiteral (mask : Nat → Bool) (l : Literal Nat) : Literal Nat := (l.1,l.2 ^^ mask l.1)

private theorem flipLiteral_twice (mask : Nat → Bool) (l : Literal Nat) :
    flipLiteral mask (flipLiteral mask l) = l := by
  rcases l with ⟨v,s⟩
  cases s <;> cases h : mask v <;> simp [flipLiteral,h]

private def flipEmbedding (mask : Nat → Bool) : Literal Nat ↪ Literal Nat :=
  ⟨flipLiteral mask,fun _ _ equal => by
    simpa only [flipLiteral_twice] using congrArg (flipLiteral mask) equal⟩

def flipRow (mask : Nat → Bool) (r : Row) : Row := r.map (flipEmbedding mask)

def flipKey (mask : Nat → Bool) (f : Key) : Key := f.image (flipRow mask)

private theorem mem_flipRow {mask : Nat → Bool} {r : Row} {l : Literal Nat} :
    l ∈ flipRow mask r ↔ flipLiteral mask l ∈ r := by
  constructor
  · intro present
    obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp present
    exact (flipLiteral_twice mask m).symm ▸ hm
  · intro present
    exact Finset.mem_map.mpr ⟨flipLiteral mask l,present,flipLiteral_twice mask l⟩

private theorem flipRow_twice (mask : Nat → Bool) (r : Row) : flipRow mask (flipRow mask r) = r := by
  ext l
  simp only [mem_flipRow,flipLiteral_twice]

private theorem xor_change_side {a b c : Bool} : a = (b ^^ c) ↔ (a ^^ c) = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem holds_flipKey (mask : Nat → Bool) (f : Key) (a : Nat → Bool) :
    Holds a (flipKey mask f) ↔ Holds (fun v => a v ^^ mask v) f := by
  constructor
  · intro model r hr
    obtain ⟨_,inFlip,evaluated⟩ := model _ (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp inFlip
    exact ⟨l,hl,xor_change_side.mp evaluated⟩
  · intro model q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨l,hl,evaluated⟩ := model r hr
    exact ⟨flipLiteral mask l,Finset.mem_map.mpr ⟨l,hl,rfl⟩,xor_change_side.mpr evaluated⟩

theorem sat_flipKey (mask : Nat → Bool) (f : Key) : Sat (flipKey mask f) ↔ Sat f := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(holds_flipKey mask f a).mp model⟩
  · rintro ⟨a,model⟩
    refine ⟨fun v => a v ^^ mask v,(holds_flipKey mask f _).mpr ?_⟩
    have twice : (fun v => (a v ^^ mask v) ^^ mask v) = a := by
      funext v
      cases a v <;> cases mask v <;> rfl
    exact twice.symm ▸ model

private theorem flip_all_signedRow (e : Finset Nat) (b : Bool) :
    flipRow (fun _ => true) (signedRow e b) = signedRow e (!b) := by
  ext l
  rcases l with ⟨v,s⟩
  cases s <;> cases b <;> simp [mem_flipRow,flipLiteral,mem_signedRow]

private theorem flip_all_fixed_subset (edges : Hypergraph) (v : Nat) (b : Bool) :
    flipKey (fun _ => true) (fixed edges v b) ⊆ fixed edges v (!b) := by
  intro q listed
  obtain ⟨r,used,rfl⟩ := Finset.mem_image.mp listed
  obtain ⟨e,he,s,allowed,rfl⟩ := mem_fixed.mp used
  refine mem_fixed.mpr ⟨e,he,!s,?_,flip_all_signedRow _ _⟩
  exact allowed.elim Or.inl (fun eq => Or.inr (congrArg Bool.not eq))

theorem flip_all_fixed (edges : Hypergraph) (v : Nat) (b : Bool) :
    flipKey (fun _ => true) (fixed edges v b) = fixed edges v (!b) := by
  apply Finset.Subset.antisymm (flip_all_fixed_subset edges v b)
  intro q listed
  have flipped : flipRow (fun _ => true) q ∈ flipKey (fun _ => true) (fixed edges v (!b)) :=
    Finset.mem_image.mpr ⟨q,listed,rfl⟩
  have original := flip_all_fixed_subset edges v (!b) flipped
  rw [Bool.not_not] at original
  exact Finset.mem_image.mpr ⟨_,original,flipRow_twice _ _⟩

theorem one_fixed_answer (edges : Hypergraph) (v : Nat) : Sat (signedKey edges) ↔ Sat (fixed edges v true) := by
  rw [← colourKey_eq_signedKey,sat_iff_anchored edges (Finset.mem_singleton_self v)]
  have anchoredOne : anchored {v} v = {{v}} := by simp [anchored]
  rw [anchoredOne]
  simp only [Finset.mem_singleton,exists_eq_left]
  rw [colourKey_eq_signedKey]
  exact Iff.of_eq (congrArg Sat (BatchSeparators.residual_single (signedKey edges) v true))

theorem single_answer_budget {edges : Hypergraph} {v : Nat} (active : v ∈ vars (signedKey edges)) :
    1 + (vars (fixed edges v true)).card = (vars (signedKey edges)).card := by
  have positive := Finset.card_pos.mpr ⟨v,active⟩
  rw [fixed_vars,Finset.card_erase_of_mem active]
  omega

def UniformSigns (f : Key) : Prop :=
  ∀ r ∈ f, ∀ l ∈ r, ∀ m ∈ r, l.2 = m.2

theorem fixed_uniform (edges : Hypergraph) (v : Nat) (b : Bool) : UniformSigns (fixed edges v b) := by
  intro r listed l hl m hm
  obtain ⟨_,_,s,_,rfl⟩ := mem_fixed.mp listed
  rcases l with ⟨x,t⟩
  rcases m with ⟨y,u⟩
  exact (mem_signedRow.mp hl).2.trans (mem_signedRow.mp hm).2.symm

theorem restrict_uniform {f : Key} (signs : UniformSigns f) (v : Nat) (b : Bool) :
    UniformSigns (restrict f v b) := by
  intro r used l hl m hm
  obtain ⟨q,hq,_,rfl⟩ := mem_restrict.mp used
  exact signs q hq l (Finset.mem_filter.mp hl).1 m (Finset.mem_filter.mp hm).1

private theorem xor_cancel_left {a b c : Bool} (equal : (a ^^ b) = (a ^^ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem mask_constant_in_row {f g : Key} {mask : Nat → Bool}
    (singleF : UniformSigns f) (singleG : UniformSigns g) (maps : flipKey mask f = g)
    {r : Row} (listed : r ∈ f) {l m : Literal Nat} (hl : l ∈ r) (hm : m ∈ r) :
    mask l.1 = mask m.1 := by
  have flipped : flipRow mask r ∈ g := maps ▸ Finset.mem_image.mpr ⟨r,listed,rfl⟩
  have sign := singleG _ flipped (flipLiteral mask l) (Finset.mem_map.mpr ⟨l,hl,rfl⟩)
    (flipLiteral mask m) (Finset.mem_map.mpr ⟨m,hm,rfl⟩)
  change (l.2 ^^ mask l.1) = (m.2 ^^ mask m.1) at sign
  rw [singleF _ listed l hl m hm] at sign
  exact xor_cancel_left sign

theorem mask_constant_of_uniform {f g : Key} {mask : Nat → Bool} {start : Nat}
    (singleF : UniformSigns f) (singleG : UniformSigns g) (maps : flipKey mask f = g)
    (connected : vars f ∈ Components.blocks f) (live : start ∈ vars f) :
    ∀ w ∈ vars f, mask w = mask start := by
  let keep := (vars f).filter (fun w => mask w = mask start)
  have closed : Separator.IsBoundary f ∅ keep := by
    intro w seen
    obtain ⟨r,traced,s,hit⟩ := mem_vars.mp seen
    obtain ⟨part,l,used,agrees⟩ := mem_touched.mp traced
    have same := mask_constant_in_row singleF singleG maps part hit used
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_vars.mpr ⟨r,part,s,hit⟩,?_⟩)
    exact same.trans (Finset.mem_filter.mp agrees).2
  have cover : vars f ⊆ keep := by
    obtain ⟨root,rootLive,equal⟩ := Finset.mem_image.mp connected
    have same := Components.component_eq live rootLive (Separator.component_seed f ∅ start) (equal.symm ▸ live)
    rw [← equal,← same]
    exact Separator.component_least closed (Finset.mem_filter.mpr ⟨live,rfl⟩)
  exact fun _ present => (Finset.mem_filter.mp (cover present)).2

private theorem flipKey_agrees {f : Key} {a b : Nat → Bool} (same : ∀ w ∈ vars f, a w = b w) :
    flipKey a f = flipKey b f := by
  unfold flipKey
  apply Finset.image_congr
  intro r listed
  ext l
  rw [mem_flipRow,mem_flipRow]
  by_cases live : l.1 ∈ vars f
  · simp only [flipLiteral,same _ live]
  · constructor <;> intro used <;> exact (live (mem_vars.mpr ⟨r,listed,_,used⟩)).elim

private theorem flipKey_zero (f : Key) : flipKey (fun _ => false) f = f := by
  have identity : flipRow (fun _ => false) = (id : Row → Row) := by
    funext r
    ext l
    rcases l with ⟨v,s⟩
    simp [mem_flipRow,flipLiteral]
  rw [flipKey,identity,Finset.image_id]

theorem uniform_flip_iff {f g : Key} (singleF : UniformSigns f) (singleG : UniformSigns g)
    (connected : vars f ∈ Components.blocks f) :
    (∃ mask : Nat → Bool, flipKey mask f = g) ↔ f = g ∨ flipKey (fun _ => true) f = g := by
  constructor
  · rintro ⟨mask,maps⟩
    obtain ⟨v,live⟩ := Components.block_nonempty connected
    have same := mask_constant_of_uniform singleF singleG maps connected live
    have reduced := (flipKey_agrees same).symm.trans maps
    cases h : mask v
    · exact Or.inl (by simpa only [h,flipKey_zero] using reduced)
    · exact Or.inr (by simpa only [h] using reduced)
  · rintro (same | same)
    · exact ⟨fun _ => false,(flipKey_zero f).trans same⟩
    · exact ⟨fun _ => true,same⟩

theorem mask_zero_of_unpaired {f : Key} {mask : Nat → Bool} {r : Row}
    (singleSign : UniformSigns f) (connected : vars f ∈ Components.blocks f)
    (listed : r ∈ f) (missing : flipRow (fun _ => true) r ∉ f) (stable : flipKey mask f = f) :
    ∀ w ∈ vars f, mask w = false := by
  obtain ⟨v,live⟩ := Components.block_nonempty connected
  have common := mask_constant_of_uniform singleSign singleSign stable connected live
  have phase : mask v = false := by
    cases hv : mask v
    · rfl
    · exfalso
      have all : flipKey mask f = flipKey (fun _ => true) f :=
        flipKey_agrees (fun w used => (common w used).trans hv)
      have inside : flipRow (fun _ => true) r ∈ flipKey (fun _ => true) f :=
        Finset.mem_image.mpr ⟨r,listed,rfl⟩
      exact missing ((all.symm.trans stable) ▸ inside)
  exact fun w used => (common w used).trans phase

theorem fixed_trivial_mask {edges : Hypergraph} (size : ThreeUniform edges) {v : Nat}
    (active : v ∈ vars (signedKey edges)) (connected : cutBlocks edges {v} = {(vars (signedKey edges)).erase v})
    {b : Bool} {mask : Nat → Bool} (stable : flipKey mask (fixed edges v b) = fixed edges v b) :
    ∀ w ∈ vars (fixed edges v b), mask w = false := by
  let f := fixed edges v b
  have full : vars f ∈ Components.blocks f := by
    change vars (fixed edges v b) ∈ Components.blocks (fixed edges v b)
    rw [fixed_vars,fixed_blocks,connected]
    exact Finset.mem_singleton_self _
  have pivot := active
  rw [← colourKey_eq_signedKey,vars_colourKey] at pivot
  obtain ⟨e,he,incident⟩ := Finset.mem_biUnion.mp pivot
  change v ∈ e at incident
  let r := signedRow (e.erase v) (!b)
  have two : r.card = 2 := by rw [card_signedRow,Finset.card_erase_of_mem incident,size e he]
  have listed : r ∈ f := mem_fixed.mpr ⟨e,he,!b,Or.inr rfl,rfl⟩
  have missing : flipRow (fun _ => true) r ∉ f := by
    intro used
    have card : (flipRow (fun _ => true) r).card = 2 := (Finset.card_map _).trans two
    have live : (e.erase v).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem incident,size e he]; decide)
    obtain ⟨w,hw⟩ := live
    have member : (w,b) ∈ flipRow (fun _ => true) r := by
      dsimp only [r]
      rw [flip_all_signedRow,Bool.not_not]
      exact mem_signedRow.mpr ⟨hw,rfl⟩
    have impossible := fixed_binary_sign size used card member
    change b = !b at impossible
    cases b <;> contradiction
  exact mask_zero_of_unpaired (fixed_uniform _ _ _) full listed missing stable

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.sat_flipKey
#print axioms CanonicalResidual.NAE.flip_all_fixed
#print axioms CanonicalResidual.NAE.one_fixed_answer
#print axioms CanonicalResidual.NAE.single_answer_budget
#print axioms CanonicalResidual.NAE.uniform_flip_iff
#print axioms CanonicalResidual.NAE.mask_zero_of_unpaired
#print axioms CanonicalResidual.NAE.fixed_trivial_mask
