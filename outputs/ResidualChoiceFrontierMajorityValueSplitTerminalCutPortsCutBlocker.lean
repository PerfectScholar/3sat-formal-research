import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsChoiceChain

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Triple Source)

abbrev Cut := Names × Names

def Cross (c : Cut) (a : Nat → Bool) : Prop := ∃ x ∈ c.1, ∃ y ∈ c.2, a x = a y

def Within (bound : Nat) (c : Cut) : Prop :=
  c.1 ≠ [] ∧ c.2 ≠ [] ∧ ∀ x ∈ c.1 ++ c.2, x < bound

def nameBudget (c : Cut) : Nat := 1+c.1.length+c.2.length

def blocker (bound : Nat) (c : Cut) : Form :=
  choices bound (bound+1) c.1 ++ choices bound (bound+1+c.1.length) c.2

theorem source_cat {f g : Form} {a : Nat → Bool} :
    Source (f ++ g) a ↔ Source f a ∧ Source g a := by
  constructor
  · intro model
    exact ⟨fun r h => model r (List.mem_append_left _ h),fun r h => model r (List.mem_append_right _ h)⟩
  · rintro ⟨fModel,gModel⟩ r used
    exact (List.mem_append.mp used).elim (fModel r) (gModel r)

theorem blocker_names {bound : Nat} {c : Cut} (good : Within bound c) :
    ∀ r ∈ blocker bound c, ∀ x ∈ Pivot.rowNames r, x < bound+nameBudget c := by
  have left (x : Nat) (used : x ∈ c.1) : x < bound+1 := by
    have low := good.2.2 x (List.mem_append_left _ used)
    omega
  have right (x : Nat) (used : x ∈ c.2) : x < bound+1+c.1.length := by
    have low := good.2.2 x (List.mem_append_right _ used)
    omega
  intro r included x hx
  rcases List.mem_append.mp included with useLeft | useRight
  · have low := choices_names c.1 bound (bound+1) (by omega) left r useLeft x hx
    unfold nameBudget
    omega
  · have low := choices_names c.2 bound (bound+1+c.1.length) (by omega) right r useRight x hx
    unfold nameBudget
    omega

theorem blocker_count (bound : Nat) (c : Cut) :
    (blocker bound c).length ≤ c.1.length+c.2.length := by
  have each (root next : Nat) (ns : List Nat) : (choices root next ns).length ≤ ns.length := by
    cases ns <;> simp [choices_count]
  rw [blocker,List.length_append]
  exact Nat.add_le_add (each ..) (each ..)

theorem blocker_exact {bound : Nat} {c : Cut} (good : Within bound c) (a : Nat → Bool) :
    Extends (blocker bound c) bound a ↔ Cross c a := by
  let split := bound+1+c.1.length
  have leftOld (x : Nat) (used : x ∈ c.1) : x < bound := good.2.2 x (List.mem_append_left _ used)
  have rightOld (x : Nat) (used : x ∈ c.2) : x < bound := good.2.2 x (List.mem_append_right _ used)
  have leftBound (x : Nat) (used : x ∈ c.1) : x < bound+1 := by have prior := leftOld x used; omega
  have rightBound (x : Nat) (used : x ∈ c.2) : x < split := by
    have prior := rightOld x used
    dsimp [split]
    omega
  constructor
  · rintro ⟨b,model,keep⟩
    obtain ⟨left,right⟩ := source_cat.mp model
    obtain ⟨x,hx,hxb⟩ := (choices_exact c.1 bound (bound+1) b good.1 (by omega) leftBound).mp
      ⟨b,left,fun _ _ => rfl⟩
    obtain ⟨y,hy,hyb⟩ := (choices_exact c.2 bound split b good.2.1 (by dsimp [split]; omega) rightBound).mp
      ⟨b,right,fun _ _ => rfl⟩
    exact ⟨x,hx,y,hy,(keep x (leftOld x hx)).symm.trans (hxb.symm.trans (hyb.trans (keep y (rightOld y hy))))⟩
  · rintro ⟨x,hx,y,hy,same⟩
    let env (v : Nat) := if v = bound then a x else a v
    have prior (v : Nat) (h : v < bound) : env v = a v := by simp [env,Nat.ne_of_lt h]
    have root : env bound = a x := by simp [env]
    obtain ⟨b,left,bPrior⟩ := (choices_exact c.1 bound (bound+1) env good.1 (by omega) leftBound).mpr
      ⟨x,hx,root.trans (prior x (leftOld x hx)).symm⟩
    have bRoot : b bound = a x := (bPrior _ (by omega)).trans root
    have bY : b y = a y := (bPrior _ (by have low := rightOld y hy; omega)).trans (prior y (rightOld y hy))
    obtain ⟨d,right,dPrior⟩ := (choices_exact c.2 bound split b good.2.1 (by dsimp [split]; omega) rightBound).mpr
      ⟨y,hy,bRoot.trans (same.trans bY.symm)⟩
    refine ⟨d,source_cat.mpr ⟨?_,right⟩,?_⟩
    · intro r used
      apply (Ports.row_congr (a := d) (b := b) ?_).mpr (left r used)
      intro v hv
      exact dPrior v (choices_names c.1 bound (bound+1) (by omega) leftBound r used v hv)
    · intro v hv
      have early : v < split := by dsimp [split]; omega
      exact (dPrior v early).trans ((bPrior v (by omega)).trans (prior v hv))

def blocks (base : Nat) : List Cut → Form
  | [] => []
  | c :: tail => blocker base c ++ blocks (base+nameBudget c) tail

theorem blocks_count (base : Nat) (cuts : List Cut) :
    (blocks base cuts).length ≤ (cuts.map (fun c => c.1.length+c.2.length)).sum := by
  induction cuts generalizing base with
  | nil => rfl
  | cons c tail ih =>
    simp only [blocks,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (blocker_count ..) (ih _)

private theorem within_mono {base wider : Nat} {c : Cut} (good : Within base c) (le : base ≤ wider) : Within wider c :=
  ⟨good.1,good.2.1,fun x hx => (good.2.2 x hx).trans_le le⟩

theorem blocks_names (base : Nat) (cuts : List Cut) (good : ∀ c ∈ cuts, Within base c) :
    ∀ r ∈ blocks base cuts, ∀ x ∈ Pivot.rowNames r, x < base+(cuts.map nameBudget).sum := by
  induction cuts generalizing base with
  | nil => intro r hr; cases hr
  | cons c tail ih =>
    intro r used x live
    rcases List.mem_append.mp used with front | back
    · have early := blocker_names (good c List.mem_cons_self) r front x live
      simp only [List.map_cons,List.sum_cons]
      omega
    · have next (d : Cut) (hd : d ∈ tail) : Within (base+nameBudget c) d :=
        within_mono (good d (List.mem_cons_of_mem _ hd)) (Nat.le_add_right ..)
      have late := ih _ next r back x live
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using late

private theorem cross_congr {base : Nat} {c : Cut} {a b : Nat → Bool}
    (good : Within base c) (same : ∀ x < base, a x = b x) : Cross c a ↔ Cross c b := by
  have left {x : Nat} (hx : x ∈ c.1) := same x (good.2.2 x (List.mem_append_left _ hx))
  have right {x : Nat} (hx : x ∈ c.2) := same x (good.2.2 x (List.mem_append_right _ hx))
  constructor <;> rintro ⟨x,hx,y,hy,agree⟩
  · exact ⟨x,hx,y,hy,(left hx).symm.trans (agree.trans (right hy))⟩
  · exact ⟨x,hx,y,hy,(left hx).trans (agree.trans (right hy).symm)⟩

theorem blocks_exact (base : Nat) (cuts : List Cut) (a : Nat → Bool) (good : ∀ c ∈ cuts, Within base c) :
    Extends (blocks base cuts) base a ↔ ∀ c ∈ cuts, Cross c a := by
  induction cuts generalizing base a with
  | nil =>
    constructor
    · exact fun _ _ h => (List.not_mem_nil h).elim
    · exact fun _ => ⟨a,fun _ h => (List.not_mem_nil h).elim,fun _ _ => rfl⟩
  | cons c tail ih =>
    let next := base+nameBudget c
    have nextBig : base ≤ next := Nat.le_add_right ..
    have first := good c List.mem_cons_self
    have rest (d : Cut) (hd : d ∈ tail) : Within base d := good d (List.mem_cons_of_mem _ hd)
    have valid (d : Cut) (hd : d ∈ tail) : Within next d := within_mono (rest d hd) nextBig
    constructor
    · rintro ⟨b,works,keep⟩ d used
      obtain ⟨left,right⟩ := source_cat.mp works
      rcases List.mem_cons.mp used with same | further
      · subst d
        exact (cross_congr first keep).mp ((blocker_exact first b).mp ⟨b,left,fun _ _ => rfl⟩)
      · have localModel := (ih next b valid).mp ⟨b,right,fun _ _ => rfl⟩ d further
        exact (cross_congr (rest d further) keep).mp localModel
    · intro each
      obtain ⟨b,left,keep⟩ := (blocker_exact first a).mpr (each c List.mem_cons_self)
      have remain (d : Cut) (hd : d ∈ tail) : Cross d b :=
        (cross_congr (rest d hd) keep).mpr (each d (List.mem_cons_of_mem _ hd))
      obtain ⟨d,right,extend⟩ := (ih next b valid).mpr remain
      refine ⟨d,source_cat.mpr ⟨?_,right⟩,fun x hx => (extend x (hx.trans_le nextBig)).trans (keep x hx)⟩
      intro r hr
      exact (Ports.row_congr (fun x hx => extend x (blocker_names first r hr x hx))).mpr (left r hr)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
