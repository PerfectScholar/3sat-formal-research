import ResidualCNFPinHallGuardProjectionImage

/-! Check that the actual exterior component discovery and guard compiler accept the relayed image. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell resources touches merge components components_perm)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open ConflictTransversal.ClassRelaxation (Color)
open GuardComponents (Block)

private def Uniform (b : Family) : Prop :=
  b ≠ [] ∧ ∃ c : Color, ∀ a ∈ b, a.2.flatten = [c]

private theorem merge_uniform {bs : List Family} (old : ∀ b ∈ bs, Uniform b)
    {a : Cell} {color : Color} (one : a.2.flatten = [color]) :
    ∀ b ∈ merge bs a, Uniform b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | unchanged
  · refine ⟨List.cons_ne_nil _ _,color,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | more
    · exact one
    · obtain ⟨k,related,member⟩ := List.mem_flatten.mp more
      obtain ⟨hk,shares⟩ := List.mem_filter.mp related
      obtain ⟨_,target,all⟩ := old k hk
      have source : color ∈ resources k := by simpa [touches,one] using shares
      obtain ⟨local_,inside,lit⟩ := List.mem_flatMap.mp source
      rw [all local_ inside] at lit
      have equal : color = target := List.mem_singleton.mp lit
      simpa only [equal] using all d member
  · exact old b (List.mem_filter.mp unchanged).1

private theorem components_uniform (cells : Family)
    (single : ∀ a ∈ cells, ∃ col : Color, a.2.flatten = [col]) :
    ∀ b ∈ components cells, Uniform b := by
  have loop (todo : Family) (bs : List Family) (ready : ∀ b ∈ bs, Uniform b)
      (one : ∀ a ∈ todo, ∃ col : Color, a.2.flatten = [col]) :
      ∀ b ∈ todo.foldl merge bs, Uniform b := by
    induction todo generalizing bs with
    | nil => exact ready
    | cons first rest ih =>
      obtain ⟨col,names⟩ := one first List.mem_cons_self
      exact ih _ (merge_uniform ready names) (fun x hx => one x (List.mem_cons_of_mem _ hx))
  exact loop cells [] (by simp) single

private def exteriorRows (f : CNF Nat) : Block :=
  GuardComponents.outsideRows (GuardComponents.splitRows (encodeImage f))

private theorem exteriorRow_from_source {f : CNF Nat} {r : GuardComponents.Row} (seen : r ∈ exteriorRows f) :
    ∃ base i b, f[i]? = some base ∧ r = (side base b,[(relay i,b)]) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_filter.mp seen).1
  obtain ⟨base,i,b,read,rfl⟩ := mem_lifted.mp hc
  exact ⟨base,i,b,read,split_exact (List.mem_of_getElem? read) i b⟩

private theorem tag_color {f : CNF Nat} {a : Cell} (inTags : a ∈ GuardComponents.tags (exteriorRows f)) :
    ∃ base i b, f[i]? = some base ∧ GuardComponents.read (exteriorRows f) a = (side base b,[(relay i,b)]) ∧
      a.2.flatten = [Sum.inl (relay i)] := by
  obtain ⟨⟨r,j⟩,listed,rfl⟩ := List.mem_map.mp inTags
  have read := List.mem_zipIdx_iff_getElem?.mp listed
  have same : GuardComponents.read (exteriorRows f) (GuardComponents.tag (r,j)) = r := by
    simp [GuardComponents.read,GuardComponents.tag,List.getD_eq_getElem?_getD,read]
  obtain ⟨base,i,b,owner,content⟩ := exteriorRow_from_source (List.mem_of_getElem? read)
  change r = (side base b,[(relay i,b)]) at content
  refine ⟨base,i,b,owner,same.trans content,?_⟩
  rw [content]
  rfl

theorem component_one_relay {f : CNF Nat} {b : Block}
    (component : b ∈ (GuardFactor.plan (encodeImage f)).2) :
    ∃ r i, f[i]? = some r ∧ ∀ row ∈ b, ∃ sign : Bool, row = (side r sign,[(relay i,sign)]) := by
  change b ∈ (components (GuardComponents.tags (exteriorRows f))).map
    (List.map (GuardComponents.read (exteriorRows f))) at component
  obtain ⟨group,found,rfl⟩ := List.mem_map.mp component
  have lift (a : Cell) (ha : a ∈ group) : a ∈ GuardComponents.tags (exteriorRows f) :=
    (components_perm _).mem_iff.mp (List.mem_flatten.mpr ⟨group,found,ha⟩)
  have units (a : Cell) (ha : a ∈ GuardComponents.tags (exteriorRows f)) :
      ∃ color : Color, a.2.flatten = [color] := by
    obtain ⟨_,i,_,_,_,h⟩ := tag_color ha
    exact ⟨Sum.inl (relay i),h⟩
  obtain ⟨nonempty,col,uniform⟩ := components_uniform _ units group found
  obtain ⟨first,inGroup⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨r,i,_,read,_,firstName⟩ := tag_color (lift first inGroup)
  refine ⟨r,i,read,?_⟩
  intro row received
  obtain ⟨cell,member,rfl⟩ := List.mem_map.mp received
  obtain ⟨d,j,s,readD,content,name⟩ := tag_color (lift cell member)
  have sameNames : [Sum.inl (relay i)] = ([Sum.inl (relay j)] : List Color) :=
    (firstName.symm.trans (uniform first inGroup)).trans ((uniform cell member).symm.trans name)
  have sameIndex : i = j := relay_injective (Sum.inl.inj (List.singleton_inj.mp sameNames))
  subst j
  have sameRow : r = d := Option.some.inj (read.symm.trans readD)
  subst d
  exact ⟨s,content⟩

private theorem allowed_after_release {b : Block} {r : Clause Nat} {i : Nat}
    (local_ : ∀ row ∈ b, ∃ s : Bool, row = (side r s,[(relay i,s)]))
    (short : GuardComparable.narrow b = true) {k : Clause Nat} (inKeys : k ∈ GuardComponents.keys b) :
    GuardKnockout.good b (GuardKnockout.cut (GuardComponents.keys b) k k) = true := by
  obtain ⟨nonempty,c,hc,eq⟩ := GuardComponents.keys_iff.mp inKeys
  obtain ⟨s,content⟩ := local_ c hc
  have left : k = side r s := eq.symm.trans (congrArg Prod.fst content)
  apply (GuardKnockout.good_exact short _).mpr
  refine ⟨fun _ => !s,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q used
  obtain ⟨d,keep,rfl⟩ := List.mem_map.mp used
  obtain ⟨belongs,flag⟩ := List.mem_filter.mp keep
  obtain ⟨v,rfl⟩ := local_ d belongs
  have different : v ≠ s := by
    intro same
    subst v
    change ((side r s).isEmpty ||
      (GuardKnockout.cut (GuardComponents.keys b) k k).contains (side r s)) = true at flag
    rw [← left] at flag
    have cases_ : k = [] ∨ k ∈ GuardKnockout.cut (GuardComponents.keys b) k k := by simpa using flag
    exact cases_.elim nonempty (fun bad => (GuardKnockout.cut_mem.mp bad).2.1 rfl)
  cases v <;> cases s <;> simp_all [Clause.eval_cons,Literal.eval]

private theorem component_admitted {b : Block} {r : Clause Nat} {i : Nat}
    (local_ : ∀ row ∈ b, ∃ s : Bool, row = (side r s,[(relay i,s)])) :
    (GuardKnockout.classify b).isSome = true := by
  have short : GuardComparable.narrow b = true := by
    apply (GuardGroups.guardNarrow_exact _).mpr
    intro row used
    obtain ⟨g,found,rfl⟩ := List.mem_map.mp used
    obtain ⟨s,rfl⟩ := local_ g found
    change 1 ≤ 2
    decide
  let ks := GuardComponents.keys b
  have all_required : GuardKnockout.forced ks (GuardKnockout.records b ks) = ks := by
    apply List.filter_eq_self.mpr
    intro k hk
    exact (GuardKnockout.hit_exact b ks k k).mpr
      ⟨hk,hk,allowed_after_release local_ short hk⟩
  by_cases possible : GuardKnockout.good b ks = true
  · simp only [GuardKnockout.classify,ite_eq_left short,show GuardComponents.keys b = ks from rfl,
      ite_eq_left possible,Option.isSome_some]
  · simp only [GuardKnockout.classify,ite_eq_left short,show GuardComponents.keys b = ks from rfl,
      ite_eq_right possible,GuardKnockout.finish,all_required,Option.isSome_some]

theorem compiler_accepts (f : CNF Nat) :
    ∃ g, GuardFactor.compile (trim (encodeImage f),(encodeImage f).2) = some g := by
  rw [trim_image]
  have works : (GuardFactor.compile (encodeImage f)).isSome = true :=
    (GuardFactor.compile_ready _).mpr (fun b hb => by
      obtain ⟨r,i,_,shape⟩ := component_one_relay hb
      exact component_admitted shape)
  cases status : GuardFactor.compile (encodeImage f) with
  | none => simp [status] at works
  | some g => exact ⟨g,rfl⟩

theorem actual_projection_exact {f g : CNF Nat}
    (made : GuardFactor.compile (trim (encodeImage f),(encodeImage f).2) = some g) (a : Nat → Bool) :
    g.eval a = (CNF.relabel visible f).eval a := by
  rw [trim_image] at made
  exact Bool.eq_iff_iff.mpr ((GuardFactor.compile_exact made a).trans (pointwise_projection f a).symm)

#print axioms component_one_relay
#print axioms compiler_accepts
#print axioms actual_projection_exact

end CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage
