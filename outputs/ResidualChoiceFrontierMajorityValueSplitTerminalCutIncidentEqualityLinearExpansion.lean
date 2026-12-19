import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinear

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source rowHolds)

def master (x : Nat) : Nat := Nat.pair 0 x

def rowCode (r : Triple) : Nat := Nat.pair r.1 (Nat.pair r.2.1 r.2.2)

def column (r : Triple) : Nat → Nat
  | 0 => r.1
  | 1 => r.2.1
  | _ => r.2.2

def wireName (r : Triple) (j k : Nat) : Nat :=
  Nat.pair (if k = 0 then 0 else Nat.pair (6*j+k) (rowCode r)+1) (column r j)

@[simp] theorem wireName_zero (r : Triple) (j : Nat) : wireName r j 0 = master (column r j) := rfl

theorem rowCode_injective : Function.Injective rowCode := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ same
  simp only [rowCode,Nat.pair_eq_pair,Prod.mk.injEq] at same ⊢
  exact same

theorem master_injective : Function.Injective master := fun _ _ eq => (Nat.pair_eq_pair.mp eq).2

theorem private_ne_master (r : Triple) (j : Nat) {k : Nat} (active : k ≠ 0) (x : Nat) :
    wireName r j k ≠ master x := by
  intro same
  have head := (Nat.pair_eq_pair.mp same).1
  simp [active] at head

theorem private_same {r s : Triple} {j h k l : Nat} (active : k ≠ 0)
    (kb : k ≤ 6) (lb : l ≤ 6) (same : wireName r j k = wireName s h l) :
    l ≠ 0 ∧ r = s ∧ j = h ∧ k = l := by
  have lActive : l ≠ 0 := by
    rintro rfl
    exact private_ne_master r j active _ (same.trans (wireName_zero ..))
  have tag := (Nat.pair_eq_pair.mp same).1
  simp only [active,lActive,ite_false,Nat.add_right_cancel_iff,Nat.pair_eq_pair] at tag
  obtain ⟨index,code⟩ := tag
  exact ⟨lActive,rowCode_injective code,by omega,by omega⟩

theorem name_inj_on (r : Triple) (j : Nat) {k l : Nat} (kb : k ≤ 6) (lb : l ≤ 6)
    (same : wireName r j k = wireName r j l) : k = l := by
  by_cases active : k = 0
  · subst k
    by_contra lm
    exact private_ne_master r j (Ne.symm lm) _ (same.symm.trans (wireName_zero ..))
  · exact (private_same active kb lb same).2.2.2

def lifted (r : Triple) : Triple := (wireName r 0 1,wireName r 1 1,wireName r 2 1)

def copy (r : Triple) (j : Nat) : Form := gadgetRows.map (Pivot.rename (wireName r j))

def block (r : Triple) : Form := lifted r :: (copy r 0 ++ copy r 1 ++ copy r 2)

def expanded (f : Form) : Form := f.flatMap block

def transform (q : Query) : Query := (expanded q.1,master q.2.1,master q.2.2)

theorem mem_block {r t : Triple} : t ∈ block r ↔
    t = lifted r ∨ ∃ j < 3, ∃ localRow ∈ gadgetRows, Pivot.rename (wireName r j) localRow = t := by
  simp only [block,List.mem_cons,List.mem_append,copy,List.mem_map]
  apply or_congr_right
  constructor
  · intro used
    rcases used with (⟨a,ha,same⟩ | ⟨a,ha,same⟩) | ⟨a,ha,same⟩
    · exact ⟨0,by decide,a,ha,same⟩
    · exact ⟨1,by decide,a,ha,same⟩
    · exact ⟨2,by decide,a,ha,same⟩
  · rintro ⟨j,bound,a,ha,same⟩
    interval_cases j
    · exact Or.inl (Or.inl ⟨a,ha,same⟩)
    · exact Or.inl (Or.inr ⟨a,ha,same⟩)
    · exact Or.inr ⟨a,ha,same⟩

theorem lift_used {f : Form} {r : Triple} (used : r ∈ f) : lifted r ∈ expanded f :=
  List.mem_flatMap.mpr ⟨r,used,List.mem_cons_self⟩

theorem copy_used {f : Form} {r a : Triple} (used : r ∈ f) {j : Nat} (bound : j < 3)
    (localUsed : a ∈ gadgetRows) : Pivot.rename (wireName r j) a ∈ expanded f :=
  List.mem_flatMap.mpr ⟨r,used,mem_block.mpr (Or.inr ⟨j,bound,a,localUsed,rfl⟩)⟩

theorem copy_same_value {f : Form} {a : Nat → Bool} (model : Source (expanded f) a)
    {r : Triple} (used : r ∈ f) {j : Nat} (bound : j < 3) :
    a (wireName r j 1) = a (master (column r j)) := by
  have interpreted : Source gadgetRows (a ∘ wireName r j) :=
    fun t live => model _ (copy_used used bound live)
  exact (gadget_forces_ends interpreted).symm

theorem source_projects {f : Form} {a : Nat → Bool} (model : Source (expanded f) a) :
    Source f (a ∘ master) := by
  intro r used
  have one := copy_same_value model used (j := 0) (by decide)
  have two := copy_same_value model used (j := 1) (by decide)
  have three := copy_same_value model used (j := 2) (by decide)
  have liftedModel : a (wireName r 0 1) = a (wireName r 1 1) ∨
      a (wireName r 0 1) = a (wireName r 2 1) := model _ (lift_used used)
  rw [one,two,three] at liftedModel
  exact liftedModel

def extension (a : Nat → Bool) (x : Nat) : Bool := a x.unpair.2

@[simp] theorem extension_master (a : Nat → Bool) (x : Nat) : extension a (master x) = a x := by
  simp [extension,master,Nat.unpair_pair]

@[simp] theorem extension_name (a : Nat → Bool) (r : Triple) (j k : Nat) :
    extension a (wireName r j k) = a (column r j) := by
  simp [extension,wireName,Nat.unpair_pair]

theorem source_extends {f : Form} {a : Nat → Bool} (model : Source f a) :
    Source (expanded f) (extension a) := by
  intro t live
  obtain ⟨r,used,hit⟩ := List.mem_flatMap.mp live
  rcases mem_block.mp hit with rfl | ⟨j,_,⟨x,y,z⟩,_,rfl⟩
  · change extension a (wireName r 0 1) = extension a (wireName r 1 1) ∨
      extension a (wireName r 0 1) = extension a (wireName r 2 1)
    simpa only [extension_name,column] using (show a r.1 = a r.2.1 ∨ a r.1 = a r.2.2 from model r used)
  · change extension a (wireName r j x) = extension a (wireName r j y) ∨
      extension a (wireName r j x) = extension a (wireName r j z)
    exact Or.inl ((extension_name ..).trans (extension_name ..).symm)

theorem transform_exact (q : Query) : Pinned (transform q) ↔ Pinned q := by
  constructor
  · rintro ⟨a,model,lo,hi⟩
    exact ⟨a ∘ master,source_projects model,lo,hi⟩
  · rintro ⟨a,model,lo,hi⟩
    exact ⟨extension a,source_extends model,(extension_master ..).trans lo,(extension_master ..).trans hi⟩

theorem expanded_size (f : Form) : (expanded f).length = 19*f.length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change (block r ++ expanded f).length = 19*(f.length+1)
    rw [List.length_append,ih]
    have size : (block r).length = 19 := by simp [block,copy,gadgetRows]
    omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
