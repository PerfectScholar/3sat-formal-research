import ResidualGuardedParityDelayedAffine

/-! Disjoint products of local unions of affine systems. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

abbrev Factor := List Nat × List Equations
abbrev Body := List Factor

def Local (f : Factor) (a : Assignment) : Prop := ∃ F ∈ f.2, F.Holds a

def Holds (fs : Body) (a : Assignment) : Prop := ∀ f ∈ fs, Local f a

def Scoped (f : Factor) : Prop := ∀ F ∈ f.2, Affine.scope f.1 F

def Apart (f g : Factor) : Prop := ∀ ⦃v⦄, v ∈ f.1 → v ∉ g.1

def Valid (fs : Body) : Prop := (∀ f ∈ fs, Scoped f) ∧ fs.Pairwise Apart

theorem valid_cons {f : Factor} {fs : Body} :
    Valid (f::fs) ↔ Scoped f ∧ (∀ g ∈ fs, Apart f g) ∧ Valid fs := by
  simp only [Valid,List.pairwise_cons,List.forall_mem_cons]
  tauto

theorem holds_cons (f : Factor) (fs : Body) (a : Assignment) :
    Holds (f::fs) a ↔ Local f a ∧ Holds fs a := by
  simp [Holds]

theorem holds_append (xs ys : Body) (a : Assignment) :
    Holds (xs++ys) a ↔ Holds xs a ∧ Holds ys a := by
  simp only [Holds,List.mem_append]
  constructor
  · exact fun h => ⟨fun f hf => h f (.inl hf),fun f hf => h f (.inr hf)⟩
  · exact fun ⟨hx,hy⟩ f hf => hf.elim (hx f) (hy f)

theorem local_congr {f : Factor} (wellScoped : Scoped f) {a b : Assignment}
    (same : ∀ v ∈ f.1, a v = b v) : Local f a ↔ Local f b := by
  apply exists_congr
  intro F
  apply and_congr_right
  intro hF
  unfold AffineSystem.Holds
  apply forall_congr'
  intro row
  apply forall_congr'
  intro hr
  unfold AffineEquation.Holds
  rw [List.map_congr_left (fun v hv => same v (wellScoped F hF row hr v hv))]

def pinned (f : Factor) (v : Nat) (b : Bool) : Factor :=
  (f.1,f.2.map (fun F => pin (v,b)::F))

def singleton (v : Nat) (b : Bool) : Factor := ([v],[[pin (v,b)]])

def pinBody (v : Nat) (b : Bool) : Body → Body
  | [] => [singleton v b]
  | f::fs => if f.1.contains v then pinned f v b :: fs else f :: pinBody v b fs

theorem pinned_exact (f : Factor) (v : Nat) (b : Bool) (a : Assignment) :
    Local (pinned f v b) a ↔ a v = b ∧ Local f a := by
  simp only [Local,pinned,List.mem_map]
  constructor
  · rintro ⟨_,⟨F,hF,rfl⟩,sat⟩
    obtain ⟨bit,rest⟩ := (AffineClauseVolume.cons_holds (v,b) a).mp sat
    exact ⟨bit,F,hF,rest⟩
  · rintro ⟨bit,F,hF,rest⟩
    exact ⟨_,⟨F,hF,rfl⟩,(AffineClauseVolume.cons_holds (v,b) a).mpr ⟨bit,rest⟩⟩

private theorem singleton_exact (v : Nat) (b : Bool) (a : Assignment) :
    Local (singleton v b) a ↔ a v = b := by
  simp only [Local,singleton,List.mem_singleton,exists_eq_left]
  rw [AffineClauseVolume.cons_holds]
  simp [AffineSystem.Holds]

theorem pinBody_exact (v : Nat) (b : Bool) (fs : Body) (a : Assignment) :
    Holds (pinBody v b fs) a ↔ a v = b ∧ Holds fs a := by
  induction fs with
  | nil => simp [pinBody,singleton_exact,Holds]
  | cons f fs ih =>
    by_cases h : v ∈ f.1
    · simp [pinBody,h,holds_cons,pinned_exact,and_assoc]
    · simp only [pinBody,List.contains_iff_mem,h,ite_false,holds_cons,ih]
      tauto

theorem support_pinBody {v w : Nat} {b : Bool} {fs : Body} {g : Factor}
    (hg : g ∈ pinBody v b fs) (hw : w ∈ g.1) : w = v ∨ ∃ f ∈ fs, w ∈ f.1 := by
  induction fs with
  | nil =>
    obtain rfl := List.mem_singleton.mp hg
    exact .inl (List.mem_singleton.mp hw)
  | cons f fs ih =>
    by_cases h : v ∈ f.1
    · rw [pinBody,ite_eq_left (List.contains_iff_mem.mpr h)] at hg
      rcases List.mem_cons.mp hg with rfl | old
      · exact .inr ⟨f,List.mem_cons_self,hw⟩
      · exact .inr ⟨g,List.mem_cons_of_mem _ old,hw⟩
    · rw [pinBody,ite_eq_right (fun found => h (List.contains_iff_mem.mp found))] at hg
      rcases List.mem_cons.mp hg with rfl | rest
      · exact .inr ⟨g,List.mem_cons_self,hw⟩
      · rcases ih rest with eq | ⟨old,hold,hw⟩
        · exact .inl eq
        · exact .inr ⟨old,List.mem_cons_of_mem _ hold,hw⟩

private theorem scoped_pin (f : Factor) (v : Nat) (b : Bool)
    (scope : Scoped f) (inScope : v ∈ f.1) : Scoped (pinned f v b) := by
  intro F hF row hr w hw
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hF
  rcases List.mem_cons.mp hr with rfl | h
  · exact (List.mem_singleton.mp hw).symm ▸ inScope
  · exact scope G hG row h w hw

theorem pinBody_valid (v : Nat) (b : Bool) (fs : Body) (valid : Valid fs) :
    Valid (pinBody v b fs) := by
  induction fs with
  | nil =>
    rw [pinBody,valid_cons]
    refine ⟨?_,by simp,by simp [Valid]⟩
    intro F hF row hr w hw
    obtain rfl := List.mem_singleton.mp hF
    obtain rfl := List.mem_singleton.mp hr
    exact hw
  | cons f fs ih =>
    obtain ⟨wellScoped,apart,rest⟩ := valid_cons.mp valid
    by_cases h : v ∈ f.1
    · rw [pinBody,ite_eq_left (List.contains_iff_mem.mpr h),valid_cons]
      exact ⟨scoped_pin f v b wellScoped h,apart,rest⟩
    · rw [pinBody,ite_eq_right (fun found => h (List.contains_iff_mem.mp found)),valid_cons]
      refine ⟨wellScoped,?_,ih rest⟩
      intro g hg w inHead inTail
      rcases support_pinBody hg inTail with rfl | ⟨old,hold,hw⟩
      · exact h inHead
      · exact apart old hold inHead hw

def projectFactor (hidden : List Nat) (f : Factor) : Factor :=
  if f.1.any (hidden.contains ·) then
    (f.1.filter (fun v => !hidden.contains v),f.2.map (fun F => AffineRows.project F hidden))
  else f

def projectBody (hidden : List Nat) (fs : Body) : Body := fs.map (projectFactor hidden)

theorem projectFactor_untouched (hidden : List Nat) (f : Factor)
    (apart : ∀ v ∈ f.1, v ∉ hidden) : projectFactor hidden f = f := by
  apply ite_eq_right
  intro yes
  obtain ⟨v,hv,inside⟩ := List.any_eq_true.mp yes
  exact apart v hv (List.contains_iff_mem.mp inside)

theorem projectFactor_names (hidden : List Nat) (f : Factor) (v : Nat) :
    v ∈ (projectFactor hidden f).1 ↔ v ∈ f.1 ∧ v ∉ hidden := by
  unfold projectFactor
  split
  · simp
  · rename_i none
    refine ⟨fun hv => ⟨hv,?_⟩,And.left⟩
    exact fun inside => none (List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inside⟩)

theorem projectFactor_exact (hidden : List Nat) (f : Factor) (wellScoped : Scoped f) (a : Assignment) :
    Local (projectFactor hidden f) a ↔ ∃ b, AgreesOutside hidden b a ∧ Local f b := by
  unfold projectFactor
  split
  · simp only [Local,List.mem_map]
    constructor
    · rintro ⟨_,⟨F,hF,rfl⟩,sat⟩
      obtain ⟨b,agree,h⟩ := (AffineRows.project_exact F hidden a).mp sat
      exact ⟨b,agree,F,hF,h⟩
    · rintro ⟨b,agree,F,hF,sat⟩
      exact ⟨_,⟨F,hF,rfl⟩,(AffineRows.project_exact F hidden a).mpr ⟨b,agree,sat⟩⟩
  · rename_i none
    constructor
    · exact fun sat => ⟨a,fun _ _ => rfl,sat⟩
    · rintro ⟨b,agree,sat⟩
      apply (local_congr wellScoped ?_).mp sat
      intro v hv
      exact agree v (fun inside => none (List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inside⟩))

theorem projectFactor_valid (hidden : List Nat) (f : Factor) (wellScoped : Scoped f) :
    Scoped (projectFactor hidden f) := by
  intro F hF e he v hv
  apply (projectFactor_names hidden f v).mpr
  by_cases changeNeeded : f.1.any (hidden.contains ·) = true
  · rw [projectFactor,ite_eq_left changeNeeded] at hF
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hF
    have used := (AffineRows.project_board G hidden e he).subset hv
    obtain ⟨row,hr,atV⟩ := XORSAT.mem_labels.mp used
    exact ⟨wellScoped G hG row hr v atV,fun h => AffineRows.project_omits G hidden h e he hv⟩
  · rw [projectFactor,ite_eq_right changeNeeded] at hF
    have used := wellScoped F hF e he v hv
    exact ⟨used,fun h => changeNeeded (List.any_eq_true.mpr ⟨v,used,List.contains_iff_mem.mpr h⟩)⟩

theorem projectBody_valid (hidden : List Nat) (fs : Body) (valid : Valid fs) :
    Valid (projectBody hidden fs) := by
  induction fs with
  | nil => exact valid
  | cons f fs ih =>
    obtain ⟨wellScoped,apart,rest⟩ := valid_cons.mp valid
    apply valid_cons.mpr
    refine ⟨projectFactor_valid hidden f wellScoped,?_,ih rest⟩
    intro g hg v hv hw
    obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hg
    exact apart old hold ((projectFactor_names hidden f v).mp hv).1
      ((projectFactor_names hidden old v).mp hw).1

def mix (ns : List Nat) (a b : Assignment) : Assignment :=
  fun v => if v ∈ ns then a v else b v

theorem projectBody_exact (hidden : List Nat) (fs : Body) (valid : Valid fs) (a : Assignment) :
    Holds (projectBody hidden fs) a ↔ ∃ b, AgreesOutside hidden b a ∧ Holds fs b := by
  induction fs with
  | nil =>
    exact ⟨fun _ => ⟨a,fun _ _ => rfl,by simp [Holds]⟩,fun _ => by simp [Holds,projectBody]⟩
  | cons f fs ih =>
    obtain ⟨wellScoped,apart,rest⟩ := valid_cons.mp valid
    change Holds (projectFactor hidden f :: projectBody hidden fs) a ↔ _
    rw [holds_cons,projectFactor_exact hidden f wellScoped,ih rest]
    constructor
    · rintro ⟨⟨x,hx,xSat⟩,⟨y,hy,ySat⟩⟩
      let z := mix f.1 x y
      refine ⟨z,?_,(holds_cons f fs z).mpr ⟨?_,?_⟩⟩
      · intro v hv
        by_cases h : v ∈ f.1
        · simp [z,mix,h,hx v hv]
        · simp [z,mix,h,hy v hv]
      · apply (local_congr wellScoped (a := x) (b := z) ?_).mp xSat
        intro v hv
        simp [z,mix,hv]
      · intro g hg
        apply (local_congr (rest.1 g hg) (a := y) (b := z) ?_).mp (ySat g hg)
        intro v hv
        have no : v ∉ f.1 := fun yes => apart g hg yes hv
        simp [z,mix,no]
    · rintro ⟨b,agree,sat⟩
      obtain ⟨left,right⟩ := (holds_cons f fs b).mp sat
      exact ⟨⟨b,agree,left⟩,⟨b,agree,right⟩⟩

def alive (fs : Body) : Bool := fs.all (fun f => f.2.any XORSAT.solve)

theorem alive_exact (fs : Body) (valid : Valid fs) : alive fs = true ↔ ∃ a, Holds fs a := by
  induction fs with
  | nil => exact ⟨fun _ => ⟨fun _ => false,by simp [Holds]⟩,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨wellScoped,apart,rest⟩ := valid_cons.mp valid
    have localExact : f.2.any XORSAT.solve = true ↔ ∃ a, Local f a := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨F,hF,sat⟩
        obtain ⟨a,valid⟩ := (XORSAT.solve_eq_true_iff F).mp sat
        exact ⟨a,F,hF,valid⟩
      · rintro ⟨a,F,hF,sat⟩
        exact ⟨F,hF,(XORSAT.solve_eq_true_iff F).mpr ⟨a,sat⟩⟩
    change (f.2.any XORSAT.solve && alive fs) = true ↔ _
    rw [Bool.and_eq_true,localExact,ih rest]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      let z := mix f.1 x y
      refine ⟨z,(holds_cons f fs z).mpr ⟨?_,?_⟩⟩
      · exact (local_congr wellScoped (a := x) (b := z) (fun v hv => by simp [z,mix,hv])).mp hx
      · intro g hg
        apply (local_congr (rest.1 g hg) (a := y) (b := z) ?_).mp (hy g hg)
        intro v hv
        have no : v ∉ f.1 := fun yes => apart g hg yes hv
        simp [z,mix,no]
    · rintro ⟨a,sat⟩
      obtain ⟨left,right⟩ := (holds_cons f fs a).mp sat
      exact ⟨⟨a,left⟩,⟨a,right⟩⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.pinBody_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.pinBody_valid
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.projectBody_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.projectBody_valid
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.alive_exact
