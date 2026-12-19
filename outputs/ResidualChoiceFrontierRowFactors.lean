import ResidualChoiceFrontierRowProduct

/-! Group names by their membership in all small certified Cartesian splits. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection

open BlockSummary (agrees)

def tests (cap : Nat) (t : Table) : List (List Nat) :=
  (ConsequenceClosure.shortWords (columns t) cap).filter (productCheck t)

theorem mem_tests {cap : Nat} {t : Table} {s : List Nat} :
    s ∈ tests cap t ↔ s ⊆ t.1 ∧ s.length ≤ cap ∧ Rectangle t s := by
  unfold tests
  rw [List.mem_filter,ConsequenceClosure.mem_shortWords,productCheck_iff]
  have same : s ⊆ columns t ↔ s ⊆ t.1 := by
    constructor
    · exact fun h _ used => List.mem_dedup.mp (h used)
    · exact fun h _ used => List.mem_dedup.mpr (h used)
  rw [same]
  tauto

def blockFrom (t : Table) (cuts : List (List Nat)) (v : Nat) : List Nat :=
  (columns t).filter fun w => cuts.all fun s => s.contains w == s.contains v

theorem mem_blockFrom {t : Table} {cuts : List (List Nat)} {v w : Nat} :
    w ∈ blockFrom t cuts v ↔ w ∈ t.1 ∧ ∀ s ∈ cuts,s.contains w = s.contains v := by
  simp [blockFrom,columns,List.all_eq_true]

private theorem block_nodup (t : Table) (cuts : List (List Nat)) (v : Nat) :
    (blockFrom t cuts v).Nodup := (List.nodup_dedup _).filter _

theorem block_rectangle (t : Table) (cuts : List (List Nat)) (v : Nat)
    (valid : ∀ s ∈ cuts,Rectangle t s) : Rectangle t (blockFrom t cuts v) := by
  induction cuts with
  | nil => simpa [blockFrom] using rectangle_full t
  | cons s cuts ih =>
    have prev := ih (fun r hr => valid r (List.mem_cons_of_mem _ hr))
    have this := valid s List.mem_cons_self
    by_cases used : v ∈ s
    · refine rectangle_meet prev this ?_
      intro w hw
      simp [mem_blockFrom,hw,used,and_comm]
    · refine rectangle_meet prev (rectangle_compl this) ?_
      intro w hw
      simp [mem_blockFrom,hw,used,mem_right,and_comm]

def blocks (cap : Nat) (t : Table) : List (List Nat) :=
  ((columns t).map (blockFrom t (tests cap t))).dedup

theorem block_for {cap : Nat} {t : Table} {v : Nat} (used : v ∈ t.1) :
    blockFrom t (tests cap t) v ∈ blocks cap t ∧ v ∈ blockFrom t (tests cap t) v :=
  ⟨List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_dedup.mpr used)),
    mem_blockFrom.mpr ⟨used,fun _ _ => rfl⟩⟩

theorem blocks_overlap {cap : Nat} {t : Table} {l r : List Nat} {x : Nat}
    (hl : l ∈ blocks cap t) (hr : r ∈ blocks cap t) (inL : x ∈ l) (inR : x ∈ r) : l = r := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  apply List.filter_congr
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,beq_iff_eq]
  have same (s : List Nat) (hs : s ∈ tests cap t) : s.contains v = s.contains w :=
    ((mem_blockFrom.mp inL).2 s hs).symm.trans ((mem_blockFrom.mp inR).2 s hs)
  exact ⟨fun h s hs => (h s hs).trans (same s hs),fun h s hs => (h s hs).trans (same s hs).symm⟩

def factorize (cap : Nat) (t : Table) : Network :=
  project t [] :: (blocks cap t).map (project t)

private theorem assemble {t : Table} {groups : List (List Nat)} {a seed : Assignment}
    (initial : eval t seed = true)
    (shape : ∀ s ∈ groups,s ⊆ t.1 ∧ Rectangle t s)
    (fit : ∀ s ∈ groups,eval (project t s) a = true) :
    ∃ b,eval t b = true ∧ ∀ s ∈ groups,agrees s b a := by
  induction groups with
  | nil => exact ⟨seed,initial,by simp⟩
  | cons s tail ih =>
    obtain ⟨b,good,agreed⟩ := ih (fun r hr => shape r (List.mem_cons_of_mem _ hr))
      (fun r hr => fit r (List.mem_cons_of_mem _ hr))
    have ⟨subset,rect⟩ := shape s List.mem_cons_self
    obtain ⟨w,same,valid⟩ := (project_exact subset a).mp (fit s List.mem_cons_self)
    refine ⟨mix s w b,rect w b valid good,?_⟩
    intro r hr v hv
    by_cases belongs : v ∈ s
    · simpa [mix,belongs] using same v belongs
    · rcases List.mem_cons.mp hr with rfl | rest
      · exact (belongs hv).elim
      · simpa [mix,belongs] using agreed r rest v hv

theorem factorize_scope {cap : Nat} {t f : Table} (used : f ∈ factorize cap t) : f.1 ⊆ t.1 := by
  rcases List.mem_cons.mp used with rfl | inParts
  · exact List.nil_subset _
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inParts
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    exact fun _ h => (mem_blockFrom.mp h).1

theorem factorize_exact (cap : Nat) (t : Table) (a : Assignment) :
    Holds (factorize cap t) a ↔ eval t a = true := by
  constructor
  · intro valid
    have empty := valid _ List.mem_cons_self
    obtain ⟨seed,_,initial⟩ := (project_exact (ns := []) (List.nil_subset _) a).mp empty
    have shape (s : List Nat) (used : s ∈ blocks cap t) : s ⊆ t.1 ∧ Rectangle t s := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
      exact ⟨fun _ h => (mem_blockFrom.mp h).1,
        block_rectangle t (tests cap t) v (fun _ h => (mem_tests.mp h).2.2)⟩
    obtain ⟨model,on,agreesWith⟩ := assemble initial shape
      (fun s h => valid _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)))
    have same (v : Nat) (used : v ∈ t.1) : a v = model v := by
      have ⟨listed,center⟩ := block_for (cap := cap) used
      exact (agreesWith _ listed v center).symm
    exact (eval_congr same).trans on
  · intro valid f used
    rcases List.mem_cons.mp used with rfl | inParts
    · exact (project_exact (List.nil_subset _) a).mpr ⟨a,fun _ _ => rfl,valid⟩
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inParts
      have sub : s ⊆ t.1 := factorize_scope (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))
      exact (project_exact sub a).mpr ⟨a,fun _ _ => rfl,valid⟩

def LocalCover (cap : Nat) (t : Table) : Prop :=
  ∀ v ∈ t.1, ∃ s : List Nat,s ⊆ t.1 ∧ s.length ≤ cap ∧ v ∈ s ∧ Rectangle t s

theorem factorize_thin_iff (cap : Nat) (t : Table) :
    (∀ f ∈ factorize cap t,f.1.length ≤ cap) ↔ LocalCover cap t := by
  constructor
  · intro small v used
    let s := blockFrom t (tests cap t) v
    have ⟨listed,member⟩ := block_for (cap := cap) used
    have factor : project t s ∈ factorize cap t := List.mem_cons_of_mem _ (List.mem_map_of_mem listed)
    exact ⟨s,factorize_scope factor,small _ factor,member,
      block_rectangle t (tests cap t) v (fun _ h => (mem_tests.mp h).2.2)⟩
  · intro cover f used
    rcases List.mem_cons.mp used with rfl | inParts
    · exact Nat.zero_le _
    · obtain ⟨s,listed,rfl⟩ := List.mem_map.mp inParts
      obtain ⟨v,inColumn,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
      obtain ⟨r,sub,small,member,good⟩ := cover v (List.mem_dedup.mp inColumn)
      have newTest := mem_tests.mpr ⟨sub,small,good⟩
      have inside : blockFrom t (tests cap t) v ⊆ r := by
        intro w hs
        exact List.contains_iff_mem.mp (((mem_blockFrom.mp hs).2 r newTest).trans (List.contains_iff_mem.mpr member))
      exact ((block_nodup ..).length_le_of_subset inside).trans small

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection
