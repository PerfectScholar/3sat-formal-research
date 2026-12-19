import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPeel

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot

open SignedSharing (Form Triple Source rowHolds)

def rename (g : Nat → Nat) (r : Triple) : Triple := (g r.1,g r.2.1,g r.2.2)

private theorem rename_touches (g : Nat → Nat) {r : Triple} {p : Nat} (hit : mentions r p = true) :
    mentions (rename g r) (g p) = true := by
  apply (mentions_exact ..).mpr
  exact ((mentions_exact ..).mp hit).imp (congrArg g) (fun h => h.imp (congrArg g) (congrArg g))

theorem rename_conflict {g : Nat → Nat} (inject : Function.Injective g) {p : Nat} {r s : Triple}
    (bad : conflict p r s = true) : conflict (g p) (rename g r) (rename g s) = true := by
  obtain ⟨b,lo,hi⟩ := (conflict_exact ..).mp bad
  let held := b ∘ Function.invFun g
  have lift (v : Bool) (x : Nat) : setBit held (g p) v (g x) = setBit b p v x := by
    by_cases same : x = p
    · simp [same,setBit]
    · have apart : g x ≠ g p := fun eq => same (inject eq)
      simp [setBit,same,apart,held,Function.leftInverse_invFun inject x]
  apply (conflict_exact ..).mpr
  refine ⟨held, ?_, ?_⟩
  · simpa only [rowHolds,rename,Prod.fst,Prod.snd,lift] using lo
  · simpa only [rowHolds,rename,Prod.fst,Prod.snd,lift] using hi

def cycle : Form := [(0,6,1),(1,0,2),(2,1,3),(3,2,4),(4,3,5),(5,4,6),(6,5,0)]

theorem cycle_conflict (i : Fin 7) : ((incident cycle i.val).any fun r =>
    (incident cycle i.val).any fun s => conflict i.val r s) = true := by
  fin_cases i <;> decide +kernel

private theorem cycle_bounded {i : Nat} (member : i ∈ names cycle) : i < 7 := by
  have checked : ((names cycle).all fun i => i < 7) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked _ member)

def tag (v i : Nat) : Nat := 8*v+i

def block (v : Nat) : Form := cycle.map (rename (tag v))

def padRows (f : Form) : Form := f.map (rename (fun v => tag v 0)) ++ (names f).flatMap block

def pad (q : Query) : Query := (padRows q.1,tag q.2.1 0,tag q.2.2 0)

private theorem tag_read (v i : Nat) (small : i < 7) : tag v i / 8 = v := by
  unfold tag
  omega

private theorem mapped_name {r : Triple} {g : Nat → Nat} {p : Nat} (used : p ∈ rowNames (rename g r)) :
    ∃ v ∈ rowNames r,p = g v := by
  change p ∈ (rowNames r).map g at used
  obtain ⟨v,member,same⟩ := List.mem_map.mp used
  exact ⟨v,member,same.symm⟩

theorem pad_names {q : Query} {p : Nat} (used : p ∈ names (pad q).1) :
    ∃ v ∈ names q.1,∃ i : Fin 7,p = tag v i.val := by
  obtain ⟨r,hr,inRow⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp hr with original | attached
  · obtain ⟨r,found,rfl⟩ := List.mem_map.mp original
    obtain ⟨v,hv,same⟩ := mapped_name inRow
    exact ⟨v,List.mem_flatMap.mpr ⟨r,found,hv⟩,0,same⟩
  · obtain ⟨v,hv,inBlock⟩ := List.mem_flatMap.mp attached
    obtain ⟨r,found,rfl⟩ := List.mem_map.mp inBlock
    obtain ⟨i,hi,same⟩ := mapped_name inRow
    exact ⟨v,hv,⟨i,cycle_bounded (List.mem_flatMap.mpr ⟨r,found,hi⟩)⟩,same⟩

private theorem padded_row {f : Form} {v : Nat} (hv : v ∈ names f) {r : Triple} (hr : r ∈ cycle) :
    rename (tag v) r ∈ padRows f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩)

theorem pad_declines {q : Query} {p : Nat} (used : p ∈ names (pad q).1) :
    accepts (incident (pad q).1 p) p = false := by
  obtain ⟨v,hv,i,rfl⟩ := pad_names used
  obtain ⟨r,hr,bad⟩ := List.any_eq_true.mp (cycle_conflict i)
  obtain ⟨s,hs,test⟩ := List.any_eq_true.mp bad
  have inject : Function.Injective (tag v) := by intro a b h; unfold tag at h; omega
  have clash := rename_conflict inject test
  have live {r : Triple} (hr : r ∈ incident cycle i.val) :
      rename (tag v) r ∈ incident (pad q).1 (tag v i.val) := by
    obtain ⟨inside,touches⟩ := List.mem_filter.mp hr
    exact List.mem_filter.mpr ⟨padded_row hv inside,rename_touches _ touches⟩
  apply Bool.eq_false_iff.mpr
  intro all
  have okay := List.all_eq_true.mp (List.all_eq_true.mp all _ (live hr)) _ (live hs)
  simp [clash] at okay

theorem pad_closed (q : Query) : pick (pad q).1 (pad q).2 = none := by
  apply (pick_none ..).mpr
  intro p used
  simp [eligible,pad_declines used]

theorem pad_pinned (q : Query) : Pinned (pad q) ↔ Pinned q := by
  constructor
  · rintro ⟨b,good,lo,hi⟩
    refine ⟨fun v => b (tag v 0),fun r hr => ?_,lo,hi⟩
    exact good (rename (fun v => tag v 0) r) (List.mem_append_left _ (List.mem_map_of_mem hr))
  · rintro ⟨b,good,lo,hi⟩
    refine ⟨fun w => b (w/8),fun r hr => ?_,
      by simpa [pad,tag_read] using lo,by simpa [pad,tag_read] using hi⟩
    rcases List.mem_append.mp hr with original | attached
    · obtain ⟨r,live,rfl⟩ := List.mem_map.mp original
      simpa [rowHolds,rename,tag_read] using good r live
    · obtain ⟨v,_,inBlock⟩ := List.mem_flatMap.mp attached
      obtain ⟨r,inCycle,rfl⟩ := List.mem_map.mp inBlock
      have small (i : Nat) (listed : i ∈ rowNames r) : i < 7 :=
        cycle_bounded (List.mem_flatMap.mpr ⟨r,inCycle,listed⟩)
      have a := tag_read v r.1 (small _ (by simp [rowNames]))
      have b' := tag_read v r.2.1 (small _ (by simp [rowNames]))
      left
      change b (tag v r.1 / 8) = b (tag v r.2.1 / 8)
      rw [a,b']

theorem core_pad (q : Query) : core (pad q) = pad q := by
  have fixed : step (pad q).2 (pad q).1 = (pad q).1 := by simp [step,pad_closed]
  change (((step (pad q).2)^[(pad q).1.length]) (pad q).1,(pad q).2) = pad q
  rw [Function.iterate_fixed fixed]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot
