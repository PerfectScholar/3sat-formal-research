import ResidualChoiceFrontierMajorityValueSplitSignedCopyRigidity

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies

abbrev Tagged := Triple × Swaps
abbrev TaggedForm := List Tagged

def origin (x : Nat) : Nat := 2 * x

def slot (i j : Nat) : Nat := 2 * (3 * i + j) + 1

def stamp (p : Tagged × Nat) : Local :=
  (p.1.1,(slot p.2 0,slot p.2 1,slot p.2 2),p.1.2)

def separate (f : TaggedForm) : Layout := f.zipIdx.map stamp

theorem source_separate (f : TaggedForm) : source (separate f) = f.map Prod.fst := by
  unfold source separate
  rw [List.map_map]
  change List.map (Prod.fst ∘ Prod.fst) f.zipIdx = f.map Prod.fst
  rw [← List.map_map,List.zipIdx_map_fst]

theorem separate_distinct {f : TaggedForm} {r : Local} (seen : r ∈ separate f) : DistinctPins r := by
  obtain ⟨⟨t,i⟩,_,rfl⟩ := List.mem_map.mp seen
  change slot i 0 ≠ slot i 1 ∧ slot i 0 ≠ slot i 2 ∧ slot i 1 ≠ slot i 2
  simp only [slot]
  omega

def defaultTag : Tagged := ((0,0,0),(false,false,false))

def ownership (f : TaggedForm) (p : Nat) : Nat × Bool :=
  if p % 2 = 0 then (p / 2,false) else
    let r := f.getD ((p/2)/3) defaultTag
    if (p/2)%3 = 0 then (r.1.1,r.2.1)
    else if (p/2)%3 = 1 then (r.1.2.1,r.2.2.1)
    else (r.1.2.2,r.2.2.2)

private theorem slot_odd (i j : Nat) : slot i j % 2 ≠ 0 := by
  unfold slot
  omega

private theorem slot_row (i j : Nat) (h : j < 3) : (slot i j / 2) / 3 = i := by
  unfold slot
  omega

private theorem slot_column (i j : Nat) (h : j < 3) : (slot i j / 2) % 3 = j := by
  unfold slot
  omega

theorem separate_fits (f : TaggedForm) : Fits (separate f) origin (ownership f) := by
  constructor
  · intro x
    have even : origin x % 2 = 0 := by unfold origin; omega
    have half : origin x / 2 = x := by unfold origin; omega
    simp [ownership,even,half]
  · intro r used s hs
    obtain ⟨⟨t,i⟩,listed,rfl⟩ := List.mem_map.mp used
    have get : f[i]?.getD defaultTag = t := by
      rw [List.mk_mem_zipIdx_iff_getElem?.mp listed]
      rfl
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · change ownership f (slot i 0) = (t.1.1,t.2.1)
      simp [ownership,slot_odd,slot_row i 0 (by decide),slot_column i 0 (by decide),get]
    · change ownership f (slot i 1) = (t.1.2.1,t.2.2.1)
      simp [ownership,slot_odd,slot_row i 1 (by decide),slot_column i 1 (by decide),get]
    · change ownership f (slot i 2) = (t.1.2.2,t.2.2.2)
      simp [ownership,slot_odd,slot_row i 2 (by decide),slot_column i 2 (by decide),get]

/-- The added tables may use arbitrary additional ports. They must preserve a common
coordinatewise majority operation and enforce decoded agreement at the declared copies. -/
def Extensible (f : Layout) (readAt : Nat → Nat) : Prop :=
  ∃ extra : Network, ∃ op : Operations,
    (∀ t ∈ f.map table ++ extra,TableClosedBy op t) ∧
    Tracks f readAt (Holds (f.map table ++ extra)) ∧
    Covers f readAt (Holds (f.map table ++ extra))

theorem extensible_sound {f : Layout} {readAt : Nat → Nat}
    (distinct : ∀ r ∈ f,DistinctPins r) (possible : Extensible f readAt) : Faithful (source f) := by
  obtain ⟨extra,op,all,read,cover⟩ := possible
  have localMem (r : Local) (used : r ∈ f) : table r ∈ f.map table ++ extra :=
    List.mem_append_left _ (List.mem_map_of_mem used)
  exact faithful_of_locally_closed_extension distinct (fun r hr => all _ (localMem r hr))
    (holds_closed_by all) read (fun a good r hr => good _ (localMem r hr)) cover

theorem extensible_iff {f : Layout} {readAt : Nat → Nat} {owner : Nat → Nat × Bool}
    (distinct : ∀ r ∈ f,DistinctPins r) (fits : Fits f readAt owner) :
    Extensible f readAt ↔ Faithful (source f) := by
  refine ⟨extensible_sound distinct,?_⟩
  · intro good
    exact ⟨f.flatMap (tableLinks readAt),phaseRule,compiled_closed f readAt,compiled_tracks f readAt,
      fun b src => compiled_projects_of_lift fits ((good b).mpr src)⟩

theorem separate_extension_iff (f : TaggedForm) :
    Extensible (separate f) origin ↔ Faithful (f.map Prod.fst) := by
  rw [extensible_iff (fun _ used => separate_distinct used) (separate_fits f),source_separate]

def compileSeparate (f : TaggedForm) : Network := compiled (separate f) origin

theorem compileSeparate_faithful_iff (f : TaggedForm) :
    (∀ b,Projects origin (Holds (compileSeparate f)) b ↔ Source (f.map Prod.fst) b) ↔
    Faithful (f.map Prod.fst) := by
  have result := compiled_faithful_iff (separate_fits f)
  rwa [source_separate] at result

theorem compileSeparate_count (f : TaggedForm) : (compileSeparate f).length = 4 * f.length := by
  have localAssumptions (r : Local) : (tableLinks origin r).length = 3 := by simp [tableLinks,sites]
  have edges (rs : Layout) : (rs.flatMap (tableLinks origin)).length = 3 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r tail ih => simp [localAssumptions,ih,Nat.mul_succ,Nat.add_comm]
  simp [compileSeparate,compiled,separate,edges]
  omega

def canExtend (f : Form) : Prop :=
  ∃ layout : Layout,source layout = f ∧ (∀ r ∈ layout,DistinctPins r) ∧
    ∃ readAt : Nat → Nat,Extensible layout readAt

theorem canExtend_iff (f : Form) : canExtend f ↔ Faithful f := by
  constructor
  · rintro ⟨layout,rfl,distinct,readAt,possible⟩
    exact extensible_sound distinct possible
  · intro good
    let tagged : TaggedForm := f.map fun t => (t,(false,false,false))
    have shape : tagged.map Prod.fst = f := by simp [tagged,List.map_map,Function.comp_def]
    have ready : Faithful (tagged.map Prod.fst) := shape.symm ▸ good
    exact ⟨separate tagged,(source_separate tagged).trans shape,
      fun _ used => separate_distinct used,origin,(separate_extension_iff tagged).mpr ready⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies
