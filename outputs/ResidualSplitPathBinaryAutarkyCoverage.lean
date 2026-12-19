import ResidualSplitPathBinaryAutarky

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local outsideRows mem_outside)
open PhaseJoin.Cofactor.Blocks (Closed mem_active)
open TwoTerminal.SignedIncidence.Components
  (discover discover_mem discover_count atSeed seed_catalogued seed_hit block_walk catalogue_closed hop)

theorem masks_count (f : CNF Nat) : (masks f).length ≤ 2 * f.numVars := by
  have enough : (levels (profile f)).length ≤ f.numVars := by
    have length := (List.dedup_sublist ((profile f).map Prod.snd)).length_le
    simpa only [levels,List.length_map,profile,CNF.length_distinctVars] using length
  simp only [masks,List.length_append,List.length_map,CNF.length_distinctVars]
  omega

theorem regions_count (f : CNF Nat) : (regions f).length ≤ 2 * f.numVars ^ 2 := by
  have atMost (mask : Names) : (discover (f,mask)).length ≤ f.numVars := by
    refine (discover_count (f,mask)).trans ?_
    simpa only [PhaseJoin.Cofactor.Blocks.active,CNF.length_distinctVars] using
      List.length_filter_le mask.contains f.distinctVars
  have together (ms : List Names) :
      (ms.flatMap fun scope => discover (f,scope)).length ≤ ms.length * f.numVars := by
    induction ms with
    | nil => simp
    | cons m more ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (atMost m) ih).trans_eq (Nat.add_comm ..)
  calc
    _ ≤ (masks f).length * f.numVars := (List.dedup_sublist _).length_le.trans (together _)
    _ ≤ (2 * f.numVars) * f.numVars := Nat.mul_le_mul_right _ (masks_count f)
    _ = _ := by simp only [pow_two,Nat.mul_assoc]

theorem mask_seed_certificate {f : CNF Nat} {mask scope : Names}
    (live : scope ⊆ f.distinctVars) (allowed : scope ⊆ mask)
    (closed : Closed (f,mask) scope) (width : BinaryBody f scope) (model : InternalModel f scope)
    {v : Nat} (hv : v ∈ scope) : passes f (atSeed (f,mask) v) = true := by
  let q : PhaseJoin.Cofactor.Trim.Query := (f,mask)
  let b := atSeed q v
  have active : v ∈ PhaseJoin.Cofactor.Blocks.active q := mem_active.mpr ⟨live hv,allowed hv⟩
  have block := seed_catalogued active
  have stays {u : Nat} (path : Relation.ReflTransGen (hop q) v u) : u ∈ scope := by
    induction path with
    | refl => exact hv
    | tail _ edge ih =>
      obtain ⟨permit,r,hr,⟨left,hleft⟩,⟨right,hright⟩⟩ := edge
      exact closed r (mem_local.mpr ⟨hr,(_,left),hleft,ih⟩) (_,right) hright (mem_active.mp permit).2
  have sub : b ⊆ scope := fun _ h => stays (block_walk active rfl h)
  have localSub : localRows f b ⊆ localRows f scope := by
    intro r hr
    obtain ⟨inF,l,hl,here⟩ := mem_local.mp hr
    exact mem_local.mpr ⟨inF,l,hl,sub here⟩
  have together {r : Clause Nat} (hr : r ∈ localRows f b) {l : Literal Nat} (hl : l ∈ r)
      (inScope : l.1 ∈ scope) : l.1 ∈ b := catalogue_closed block r hr l hl (allowed inScope)
  have narrow : BinaryBody f b := by
    intro r hr
    have same : trim b r = trim scope r := by
      apply List.filter_congr
      intro l hl
      exact Bool.eq_iff_iff.mpr (by
        simp only [List.contains_iff_mem]
        exact ⟨fun h => sub h,together hr hl⟩)
    rw [same]
    exact width r (localSub hr)
  have solves : InternalModel f b := by
    obtain ⟨w,all⟩ := model
    refine ⟨w,fun r hr => ?_⟩
    obtain ⟨l,hl,inScope,yes⟩ := all r (localSub hr)
    exact ⟨l,hl,together hr hl inScope,yes⟩
  exact passes_iff.mpr ⟨narrow,solves⟩

theorem mask_component_certificate {f : CNF Nat} {mask scope : Names}
    (live : scope ⊆ f.distinctVars) (allowed : scope ⊆ mask)
    (closed : Closed (f,mask) scope) (width : BinaryBody f scope) (model : InternalModel f scope) :
    ∀ v ∈ scope, ∃ b ∈ discover (f,mask), v ∈ b ∧ passes f b = true := by
  intro v hv
  have active : v ∈ PhaseJoin.Cofactor.Blocks.active (f,mask) := mem_active.mpr ⟨live hv,allowed hv⟩
  exact ⟨_,discover_mem.mpr (seed_catalogued active),seed_hit active,
    mask_seed_certificate live allowed closed width model hv⟩

theorem scope_erased {f : CNF Nat} {mask scope : Names}
    (offered : mask ∈ masks f) (live : scope ⊆ f.distinctVars) (allowed : scope ⊆ mask)
    (closed : Closed (f,mask) scope) (width : BinaryBody f scope) (model : InternalModel f scope) :
    scope ⊆ erasedNames f := by
  intro v hv
  obtain ⟨b,hb,on,good⟩ := mask_component_certificate live allowed closed width model v hv
  have there : b ∈ regions f := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨mask,offered,hb⟩)
  exact List.mem_flatten.mpr ⟨b,List.mem_filter.mpr ⟨there,good⟩,on⟩

theorem mem_atLevel {f : CNF Nat} {k v : Nat} :
    v ∈ atLevel (profile f) k ↔ v ∈ f.distinctVars ∧ degree f v ≤ k := by
  constructor
  · intro h
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp h
    obtain ⟨entry,check⟩ := List.mem_filter.mp hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp entry
    exact equal ▸ ⟨hu,of_decide_eq_true check⟩
  · rintro ⟨hv,small⟩
    exact List.mem_map.mpr ⟨(v,degree f v),
      List.mem_filter.mpr ⟨List.mem_map_of_mem hv,decide_eq_true small⟩,rfl⟩

theorem degree_is_level {f : CNF Nat} {v : Nat} (h : v ∈ f.distinctVars) :
    degree f v ∈ levels (profile f) :=
  List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_map_of_mem h))

theorem degree_gap_erased {f : CNF Nat} {scope : Names} {top : Nat}
    (topLive : top ∈ f.distinctVars) (live : scope ⊆ f.distinctVars)
    (insideSmall : ∀ v ∈ scope, degree f v ≤ degree f top)
    (outsideBig : ∀ r ∈ localRows f scope, ∀ l ∈ r, l.1 ∉ scope → degree f top < degree f l.1)
    (width : BinaryBody f scope) (model : InternalModel f scope) : scope ⊆ erasedNames f := by
  let mask := atLevel (profile f) (degree f top)
  have listed : mask ∈ masks f := List.mem_append_left _ (List.mem_map_of_mem (degree_is_level topLive))
  refine scope_erased listed live (fun v hv => mem_atLevel.mpr ⟨live hv,insideSmall v hv⟩) ?_ width model
  intro r hr l hl active
  by_contra off
  exact (Nat.not_lt_of_ge (mem_atLevel.mp active).2) (outsideBig r hr l hl off)

theorem one_boundary_erased {f : CNF Nat} {scope : Names} {cut : Nat}
    (cutLive : cut ∈ f.distinctVars) (live : scope ⊆ f.distinctVars) (away : cut ∉ scope)
    (boundary : ∀ r ∈ localRows f scope, ∀ l ∈ r, l.1 ∈ scope ∨ l.1 = cut)
    (width : BinaryBody f scope) (model : InternalModel f scope) : scope ⊆ erasedNames f := by
  let mask := without f.distinctVars cut
  have listed : mask ∈ masks f := List.mem_append_right _ (List.mem_map_of_mem cutLive)
  have memMask {v : Nat} : v ∈ mask ↔ v ∈ f.distinctVars ∧ v ≠ cut := by simp [mask,without]
  refine scope_erased listed live (fun v hv => memMask.mpr ⟨live hv,fun eq => away (eq ▸ hv)⟩) ?_ width model
  intro r hr l hl active
  exact (boundary r hr l hl).resolve_right (memMask.mp active).2

theorem split_rejects_after_erasing_names {name : SplitRetag.SplitName ↪ Nat}
    {source seed noise raw : CNF Nat} {scope area : Names}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : raw.Perm (seed ++ noise)) (gone : scope ⊆ area)
    (coreSafe : ∀ r ∈ seed, ∀ l ∈ r, l.1 ∉ area)
    (interference : ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ bit : Bool,
      ∀ s ∈ noise, (name (.inr (i,j)),bit) ∈ s → ∃ l ∈ s, l.1 ∈ scope)
    (separated : SplitRetag.Separated source)
    (refuted : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    SplitPath.attempt (outsideRows raw area) = some false := by
  let extras := outsideRows noise area
  have keep : outsideRows seed area = seed := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact (List.mem_filter.mp (mem_outside.mpr ⟨hr,coreSafe r hr⟩)).2
  have perm : (outsideRows raw area).Perm (seed ++ extras) := by
    have kept := whole.filter (fun r => !TwoTerminal.touches area r)
    change (outsideRows raw area).Perm (outsideRows (seed ++ noise) area) at kept
    have split : outsideRows (seed ++ noise) area = outsideRows seed area ++ extras :=
      List.filter_append seed noise
    rwa [split,keep] at kept
  have privateLinks : LeavesPrivate name source extras := by
    intro i r atI j below bit
    apply List.countP_eq_zero.mpr
    intro s hs bad
    obtain ⟨fromNoise,away⟩ := mem_outside.mp hs
    obtain ⟨l,hl,live⟩ := interference i r atI j below bit s fromNoise (List.contains_iff_mem.mp bad)
    exact away l hl (gone live)
  have partition : SplitAlign.Scrambled (outsideRows raw area) (seed ++ extras) :=
    ⟨_,perm,List.forall₂_same.mpr fun _ _ => List.Perm.refl _⟩
  exact attempt_with_other_rows name core partition separated privateLinks refuted

theorem rejects_split_with_binary_noise {name : SplitRetag.SplitName ↪ Nat}
    {source seed noise raw : CNF Nat} {scope : Names}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : raw.Perm (seed ++ noise)) (gone : scope ⊆ erasedNames raw)
    (coreSafe : ∀ r ∈ seed, ∀ l ∈ r, l.1 ∉ erasedNames raw)
    (interference : ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ bit : Bool,
      ∀ s ∈ noise, (name (.inr (i,j)),bit) ∈ s → ∃ l ∈ s, l.1 ∈ scope)
    (separated : SplitRetag.Separated source)
    (refuted : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt raw = some false := by
  have recovered := split_rejects_after_erasing_names core whole gone coreSafe interference separated refuted
  exact attempt_of_erased_reject (ComponentPeel.attempt_extends (Subsumption.attempt_extends recovered))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky
