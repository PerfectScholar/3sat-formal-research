import ResidualSignedIncidence

/-! Infer polarities from cross-block rows, then verify the old certificates. -/
namespace CanonicalResidual.GuardAlignment

open Cslib.Logic.PL Cslib.Complexity AutarkyWidth
open SignedIncidence

def covered (f : CNF Nat) (v : Nat) : Bool := (crossRows f).vars.contains v

def observed (f : CNF Nat) (v : Nat) : Bool :=
  (crossRows f).any (CommonPivot.hasSign v true)

def missing (f : CNF Nat) : List Nat :=
  let seenNames := (crossRows f).vars
  f.distinctVars.filter (fun v => !seenNames.contains v)

theorem missing_eq_filter (f : CNF Nat) : missing f = f.distinctVars.filter (fun v => !covered f v) := rfl

def choices (f : CNF Nat) : List (List Nat) :=
  let left := (missing f).take 2
  [] :: (left.map fun v => [v]) ++ [left]

def inferred (f : CNF Nat) (extra : List Nat) (v : Nat) : Bool :=
  observed f v || extra.contains v

def certified (f : CNF Nat) : List Nat :=
  if GuardDiscovery.safe f then GuardDiscovery.marked f else []

def positiveNames (g : CNF Nat) : List Nat :=
  g.flatMap fun r => (r.filter Prod.snd).map Prod.fst

theorem positiveNames_observed (f : CNF Nat) (v : Nat) :
    (positiveNames (crossRows f)).contains v = observed f v := by
  apply Bool.eq_iff_iff.mpr
  simp only [positiveNames,observed,List.contains_iff_mem,List.mem_flatMap,List.mem_map,
    List.mem_filter,List.any_eq_true,CommonPivot.hasSign_iff]
  constructor
  · rintro ⟨r,hr,⟨⟨w,b⟩,⟨used,pos⟩,eq⟩⟩
    change b = true at pos
    change w = v at eq
    exact ⟨r,hr,by simpa only [eq,pos] using used⟩
  · rintro ⟨r,hr,hit⟩
    exact ⟨r,hr,(v,true),⟨hit,rfl⟩,rfl⟩

def trial (f : CNF Nat) (extra : List Nat) : List Nat :=
  let evidence := positiveNames (crossRows f)
  certified (PolarityChange.formula (fun v => evidence.contains v || extra.contains v) f)

theorem trial_eq (f : CNF Nat) (extra : List Nat) :
    trial f extra = certified (PolarityChange.formula (inferred f extra) f) := by
  have eq : (fun v => (positiveNames (crossRows f)).contains v || extra.contains v) = inferred f extra := by
    funext v
    simp only [inferred,positiveNames_observed]
  simp only [trial,eq]

def selected (f : CNF Nat) : List Nat := certified f ++ (choices f).flatMap (trial f)

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (selected f) f

private theorem certified_valid (f : CNF Nat) :
    Autarky f (certified f).toFinset (GuardDiscovery.value f) := by
  unfold certified
  split
  · exact (GuardDiscovery.safe_iff f).mp (by assumption)
  · simp [Autarky]

private theorem trial_valid (f : CNF Nat) (extra : List Nat) :
    Autarky f (trial f extra).toFinset
      (PolarityChange.assignment (inferred f extra)
        (GuardDiscovery.value (PolarityChange.formula (inferred f extra) f))) := by
  rw [trial_eq]
  exact PolarityChange.autarky_to_original (certified_valid _)

private theorem trials_sat (f g : CNF Nat) (sub : g ⊆ f) (extras : List (List Nat)) :
    (UniformAutarky.erase (extras.flatMap (trial f)) g).Satisfiable ↔ g.Satisfiable := by
  induction extras generalizing g with
  | nil =>
    have unchanged : UniformAutarky.erase [] g = g := by
      apply List.filter_eq_self.mpr
      intro r _
      simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
        List.toFinset_nil,Finset.notMem_empty,and_false,exists_false,not_false_eq_true]
    change (UniformAutarky.erase [] g).Satisfiable ↔ _
    rw [unchanged]
  | cons o rest ih =>
    rw [List.flatMap_cons,AutarkyProfile.erase_append]
    have sub' : UniformAutarky.erase (trial f o) g ⊆ f :=
      fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1
    exact (ih _ sub').trans (UniformAutarky.erase_prescribed_sat
      (fun r hr => trial_valid f o r (sub hr)))

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := UniformAutarky.erase_sublist _ _

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  unfold step selected
  rw [AutarkyProfile.erase_append]
  exact (trials_sat _ _ (UniformAutarky.erase_sublist _ _).subset _).trans
    (UniformAutarky.erase_prescribed_sat (certified_valid f))

theorem choices_bound (f : CNF Nat) : (choices f).length ≤ 4 := by
  simp only [choices,List.length_cons,List.length_append,List.length_map,List.length_nil]
  have h := List.length_take_le 2 (missing f)
  omega

theorem covered_changed (f : CNF Nat) (flip : Nat → Bool) (v : Nat) :
    covered (PolarityChange.formula flip f) v = covered f v := by
  rw [covered,crossRows_changed,PolarityChange.vars_formula]
  rfl

theorem missing_changed (f : CNF Nat) (flip : Nat → Bool) :
    missing (PolarityChange.formula flip f) = missing f := by
  have names : (PolarityChange.formula flip f).distinctVars = f.distinctVars := by
    simp only [CNF.distinctVars,PolarityChange.vars_formula]
  simp only [missing_eq_filter,names,covered_changed]

def tryAligned (f : CNF Nat) : Option Bool :=
  if BinaryLookahead.widthTest f then AutarkyProfile.tryUnique (step f) else some false

theorem step_threeSAT (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) : step f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (and_iff_right (fun r hr => width r ((step_sublist f).subset hr))).trans
    ((step_sat f).trans (and_iff_right width).symm)

theorem tryAligned_sound {f : CNF Nat} {b : Bool} (hit : tryAligned f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  unfold tryAligned at hit
  split at hit
  · exact (AutarkyProfile.tryUnique_sound hit).trans (step_threeSAT f (width.mp (by assumption)))
  · have bad : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h =>
      (by assumption : ¬BinaryLookahead.widthTest f = true) (width.mpr h)
    have b0 : false = b := Option.some.inj hit
    simp [← b0,ThreeSAT,bad]

def decideWithAlignment (k cap : Nat) (f : CNF Nat) : Bool :=
  if BinaryLookahead.widthTest f then AutarkyProfile.decideWithProfiles k cap (step f).dedup else false

theorem decideWithAlignment_correct (k cap : Nat) (f : CNF Nat) :
    decideWithAlignment k cap f = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  unfold decideWithAlignment
  split
  · exact (AutarkyProfile.decideWithProfiles_correct ..).trans
      ((AutarkyProfile.dedup_threeSAT _).trans (step_threeSAT f (width.mp (by assumption))))
  · have bad : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h =>
      (by assumption : ¬BinaryLookahead.widthTest f = true) (width.mpr h)
    simp [ThreeSAT,bad]

end CanonicalResidual.GuardAlignment

#print axioms CanonicalResidual.GuardAlignment.step_sat
#print axioms CanonicalResidual.GuardAlignment.decideWithAlignment_correct
