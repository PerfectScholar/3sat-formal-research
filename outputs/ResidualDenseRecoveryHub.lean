import ResidualDenseRecovery
import ResidualDenseCoreAutarky

/-! The hub is uniquely determined by the clause supports, up to relabeling. -/
namespace CanonicalResidual.DenseRecovery

open Cslib.Logic.PL DistinctSupports
open DenseCore (complete shift originalName link)
open SignedAttachments (attach address address_occurs sourceName)
open SignedPropagationSubstitution (signedValue)

/-- An arbitrary presentation of the constructed CNF under an injective name map. -/
abbrev Image (g f : CNF Nat) (ρ : Nat → Nat) : Prop := View g ((complete f).relabel ρ)

theorem mapped_lit_iff {ρ : Nat → Nat} (inj : Function.Injective ρ) {r s : Clause Nat}
    (same : RowEq r (s.relabel ρ)) (v : Nat) (b : Bool) :
    (ρ v,b) ∈ r ↔ (v,b) ∈ s := by
  rw [same (ρ v,b)]
  constructor
  · intro yes
    obtain ⟨⟨u,c⟩,hl,eq⟩ := List.mem_map.mp yes
    have name : u = v := inj (congrArg Prod.fst eq)
    have sign := congrArg (fun l : Literal Nat => l.2) eq
    change c = b at sign
    exact name ▸ sign ▸ hl
  · exact fun yes => List.mem_map_of_mem yes

theorem mapped_name_iff {ρ : Nat → Nat} (inj : Function.Injective ρ) {r s : Clause Nat}
    (same : RowEq r (s.relabel ρ)) (v : Nat) :
    hasName (ρ v) r = true ↔ v ∈ support s := by
  rw [hasName_iff,support_mem]
  constructor
  · rintro ⟨⟨x,b⟩,hl,eq⟩
    change x = ρ v at eq
    subst x
    exact ⟨(v,b),(mapped_lit_iff inj same v b).mp hl,rfl⟩
  · rintro ⟨⟨x,b⟩,hl,eq⟩
    change x = v at eq
    subst x
    exact ⟨(ρ v,b),(mapped_lit_iff inj same v b).mpr hl,rfl⟩

theorem image_row {g f : CNF Nat} {ρ : Nat → Nat} (view : Image g f ρ) {r : Clause Nat} (hr : r ∈ g) :
    ∃ s ∈ complete f, RowEq r (s.relabel ρ) := by
  obtain ⟨w,hw,matchRow⟩ := view.1 r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
  exact ⟨s,hs,matchRow⟩

theorem image_row_back {g f : CNF Nat} {ρ : Nat → Nat} (view : Image g f ρ)
    {s : Clause Nat} (hs : s ∈ complete f) : ∃ r ∈ g, RowEq r (s.relabel ρ) :=
  view.2 _ (List.mem_map_of_mem hs)

theorem image_names {g f : CNF Nat} {ρ : Nat → Nat} (view : Image g f ρ)
    {w : Nat} (used : w ∈ g.vars) : w = ρ 0 ∨ ∃ v ∈ (attach f).vars, w = ρ (shift v) := by
  have raw := (view.vars_iff w).mp used
  rw [CNF.vars_relabel] at raw
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp raw
  rcases DenseCore.variable_cases hs with eq | ⟨u,hu,eq⟩
  · exact Or.inl (congrArg ρ eq)
  · exact Or.inr ⟨u,hu,congrArg ρ eq⟩

theorem image_live {g f : CNF Nat} {ρ : Nat → Nat} (view : Image g f ρ)
    {w : Nat} (used : w ∈ (complete f).vars) : ρ w ∈ g.vars := by
  apply (view.vars_iff _).mpr
  rw [CNF.vars_relabel]
  exact List.mem_map_of_mem used

theorem core_source (r : Clause Nat) :
    (PolarityChange.row DenseCore.flip (r.relabel sourceName)).relabel shift = r.relabel originalName := by
  simp [PolarityChange.row,Clause.relabel,PolarityChange.lit,List.map_map,Function.comp_def,
    DenseCore.flip,signedValue,DenseCore.originalName]

theorem core_cases {f : CNF Nat} {r : Clause Nat} (hr : r ∈ DenseCore.core f) :
    (∃ s ∈ f, r = s.relabel originalName) ∨ ∃ v ∈ f.distinctVars, ∃ s ∈ SignedAttachments.block v,
      r = (PolarityChange.row DenseCore.flip s).relabel shift := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  rcases SignedAttachments.row_cases hs with source | ⟨v,hv,block⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp source
    exact Or.inl ⟨q,hq,core_source q⟩
  · exact Or.inr ⟨v,hv,s,block,rfl⟩

theorem block_scope {v w : Nat} {r : Clause Nat} (hr : r ∈ SignedAttachments.block v)
    (used : w ∈ support ((PolarityChange.row DenseCore.flip r).relabel shift)) :
    ∃ i : Fin 6, w = shift (address v i) := by
  rw [SupportBlindReduction.support_relabel,PolarityChange.support_row] at used
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp used
  obtain ⟨i,eq⟩ := SignedAttachments.block_name hr hu
  exact ⟨i,congrArg shift eq⟩

theorem not_source_marker (u v : Nat) (i : Fin 6) (marker : i.val < 5) :
    shift (address v i) ≠ originalName u := by
  intro eq
  have he := congrArg (fun w : Nat => w%6) (DenseCore.shift_injective eq)
  rw [SignedAttachments.address_mod,SignedAttachments.source_mod] at he
  omega

private theorem hub_passes {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ) (view : Image g f ρ) :
    hubTest g (ρ 0) = true := by
  apply (hubTest_iff ..).mpr
  intro u hu v hv uh vh uv
  obtain ⟨x,hx,rfl⟩ := (image_names view hu).resolve_left uh
  obtain ⟨y,hy,rfl⟩ := (image_names view hv).resolve_left vh
  have different : x ≠ y := fun eq => uv (congrArg (ρ ∘ shift) eq)
  obtain ⟨r,hr,same⟩ := image_row_back view (DenseCore.link_used hx hy different)
  have all : support (link x y) = {0,shift x,shift y} := DenseCore.link_support x y
  exact ⟨r,hr,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨(mapped_name_iff inj same 0).mpr (by simp [all]),
      (mapped_name_iff inj same (shift x)).mpr (by simp [all])⟩,
      (mapped_name_iff inj same (shift y)).mpr (by simp [all])⟩⟩

private theorem wrong_hub_fails {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ) (view : Image g f ρ)
    (roots : DenseCore.HasTwoRoots f) {w : Nat} (used : w ∈ g.vars) (wrong : w ≠ ρ 0) :
    hubTest g w ≠ true := by
  obtain ⟨x,hx,rfl⟩ := (image_names view used).resolve_left wrong
  obtain ⟨u,hu,i,rfl⟩ := SignedAttachments.vars_address f hx
  obtain ⟨a,ha,b,hb,ab⟩ := roots
  have other : ∃ v ∈ f.distinctVars, u ≠ v := by
    by_cases eq : u = a
    · exact ⟨b,hb,fun same => ab (eq.symm.trans same)⟩
    · exact ⟨a,ha,eq⟩
  obtain ⟨v,hv,apart⟩ := other
  let l := shift (address u i)
  let p := shift (address v 0)
  let q := shift (address v 1)
  have lp : l ≠ p := fun eq => apart (SignedAttachments.address_injective (DenseCore.shift_injective eq)).1
  have lq : l ≠ q := fun eq => apart (SignedAttachments.address_injective (DenseCore.shift_injective eq)).1
  have pq : p ≠ q := fun eq => (by decide : (0 : Fin 6) ≠ 1)
    (SignedAttachments.address_injective (DenseCore.shift_injective eq)).2
  intro pass
  obtain ⟨r,hr,test⟩ := (hubTest_iff g (ρ l)).mp pass (ρ p)
    (image_live view (DenseCore.shift_occurs (address_occurs hv 0))) (ρ q)
    (image_live view (DenseCore.shift_occurs (address_occurs hv 1)))
    (fun eq => lp (inj eq).symm) (fun eq => lq (inj eq).symm) (fun eq => pq (inj eq))
  obtain ⟨s,hs,same⟩ := image_row view hr
  obtain ⟨lIn,pIn,qIn⟩ := (show hasName (ρ l) r = true ∧ hasName (ρ p) r = true ∧
    hasName (ρ q) r = true by simpa [triple,Bool.and_eq_true,and_assoc] using test)
  have hasL := (mapped_name_iff inj same l).mp lIn
  have hasP := (mapped_name_iff inj same p).mp pIn
  have hasQ := (mapped_name_iff inj same q).mp qIn
  rcases DenseCore.row_cases hs with old | ⟨j,_,k,_,_,rfl⟩
  · rcases core_cases old with ⟨orig,_,rfl⟩ | ⟨root,_,source,src,rfl⟩
    · rw [SupportBlindReduction.support_relabel] at hasP
      obtain ⟨origin,_,eq⟩ := Finset.mem_image.mp hasP
      exact not_source_marker origin v 0 (by decide) eq.symm
    · obtain ⟨j,lEq⟩ := block_scope src hasL
      obtain ⟨k,pEq⟩ := block_scope src hasP
      have first : u = root := (SignedAttachments.address_injective (DenseCore.shift_injective lEq)).1
      have second : v = root := (SignedAttachments.address_injective (DenseCore.shift_injective pEq)).1
      exact apart (first.trans second.symm)
  · simp only [DenseCore.link_support,Finset.mem_insert,Finset.mem_singleton] at hasL hasP hasQ
    have zl : l ≠ 0 := DenseCore.shift_ne_zero _
    have zp : p ≠ 0 := DenseCore.shift_ne_zero _
    have zq : q ≠ 0 := DenseCore.shift_ne_zero _
    rcases hasL.resolve_left zl with h | h <;>
      rcases hasP.resolve_left zp with h' | h' <;>
      rcases hasQ.resolve_left zq with h'' | h'' <;> omega

theorem locate_image {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ) (view : Image g f ρ)
    (roots : DenseCore.HasTwoRoots f) : locate g = some (ρ 0) := by
  obtain ⟨u,hu,v,hv,apart⟩ := roots
  have different : address u 0 ≠ address v 0 :=
    fun eq => apart (SignedAttachments.address_injective eq).1
  have hasHub : 0 ∈ (complete f).vars := CNF.mem_vars.mpr
    ⟨link (address u 0) (address v 0),DenseCore.link_used (address_occurs hu 0) (address_occurs hv 0) different,
      DenseCore.pairSign (address u 0) (address v 0),DenseCore.mem_link.mpr ⟨rfl,Or.inl rfl⟩⟩
  cases hit : locate g with
  | none =>
    have fail := List.find?_eq_none.mp hit _ (CNF.mem_distinctVars.mpr (image_live view hasHub))
    exact (fail (hub_passes inj view)).elim
  | some w =>
    have picked : g.distinctVars.find? (hubTest g) = some w := hit
    have hw := CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some picked)
    have yes := List.find?_some (p := hubTest g) picked
    by_contra differs
    exact wrong_hub_fails inj view ⟨u,hu,v,hv,apart⟩ hw (fun same => differs (congrArg some same)) yes

end CanonicalResidual.DenseRecovery

#print axioms CanonicalResidual.DenseRecovery.locate_image
