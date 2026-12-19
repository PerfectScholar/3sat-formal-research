import ResidualProbeSharedSeedSearchNative

/-! Restricting the whitelist turns a bounded decision procedure into a witness procedure. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def withAllowed (x : Instance) (allowed : List Nat) : Instance := (x.1,(allowed,x.2.2))

theorem whitelist_monotone (x : Instance) {small large : List Nat} (inside : small ⊆ large)
    (good : withAllowed x small ∈ SmallRefutation) : withAllowed x large ∈ SmallRefutation := by
  obtain ⟨s,hs,found⟩ := good
  exact ⟨s,fun _ h => inside (hs _ h),found⟩

def without (candidates : List Nat) (v : Nat) : List Nat := candidates.filter (fun x => decide (x ≠ v))

theorem without_iff {candidates : List Nat} {v x : Nat} : x ∈ without candidates v ↔ x ∈ candidates ∧ x ≠ v := by
  simp [without,List.mem_filter]

def testDrop (decideSeed : Instance → Bool) (x : Instance) (live : List Nat) (v : Nat) : List Nat :=
  let smaller := without live v
  if decideSeed (withAllowed x smaller) then smaller else live

theorem test_drop_sublist (decideSeed : Instance → Bool) (x : Instance) (live : List Nat) (v : Nat) :
    (testDrop decideSeed x live v).Sublist live := by
  dsimp only [testDrop]
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem test_drop_sound {decideSeed : Instance → Bool} (correct : ∀ y, decideSeed y = true ↔ y ∈ SmallRefutation)
    {x : Instance} {live : List Nat} (v : Nat) (good : withAllowed x live ∈ SmallRefutation) :
    withAllowed x (testDrop decideSeed x live v) ∈ SmallRefutation := by
  dsimp only [testDrop]
  split
  · rename_i yes
    exact (correct _).mp yes
  · exact good

theorem no_restore {x : Instance} {old live : List Nat} (included : live ⊆ old) (v : Nat)
    (failed : withAllowed x (without old v) ∉ SmallRefutation) :
    withAllowed x (without live v) ∉ SmallRefutation := by
  intro good
  apply failed
  refine whitelist_monotone x (fun u hu => without_iff.mpr ?_) good
  exact ⟨included (without_iff.mp hu).1,(without_iff.mp hu).2⟩

private theorem fold_drop {decideSeed : Instance → Bool} (correct : ∀ y, decideSeed y = true ↔ y ∈ SmallRefutation)
    (x : Instance) (pending live : List Nat) (good : withAllowed x live ∈ SmallRefutation)
    (kept : ∀ v ∈ live,v ∉ pending → withAllowed x (without live v) ∉ SmallRefutation) :
    let final := pending.foldl (testDrop decideSeed x) live
    final.Sublist live ∧ withAllowed x final ∈ SmallRefutation ∧
      ∀ v ∈ final,withAllowed x (without final v) ∉ SmallRefutation := by
  induction pending generalizing live with
  | nil => exact ⟨List.Sublist.refl _,good,fun v hv => kept v hv List.not_mem_nil⟩
  | cons trial tail ih =>
    let next := testDrop decideSeed x live trial
    have part : next.Sublist live := test_drop_sublist ..
    have feasible : withAllowed x next ∈ SmallRefutation := test_drop_sound correct trial good
    have rejected (v : Nat) (present : v ∈ next) (later : v ∉ tail) :
        withAllowed x (without next v) ∉ SmallRefutation := by
      by_cases h : v = trial
      · subst v
        by_cases yes : decideSeed (withAllowed x (without live trial)) = true
        · have remains : trial ∈ without live trial := by simpa only [next,testDrop,yes,ite_true] using present
          exact ((without_iff.mp remains).2 rfl).elim
        · have notFeasible : withAllowed x (without live trial) ∉ SmallRefutation := fun succeeds =>
            yes ((correct _).mpr succeeds)
          simpa only [next,testDrop,ite_eq_right yes] using notFeasible
      · have before : v ∉ trial :: tail := fun wrong => (List.mem_cons.mp wrong).elim h later
        exact no_restore part.subset v (kept v (part.subset present) before)
    obtain ⟨inside,yes,noDrop⟩ := ih next feasible rejected
    exact ⟨inside.trans part,yes,noDrop⟩

def shrink (decideSeed : Instance → Bool) (x : Instance) : List Nat :=
  let allowed := x.2.1.dedup
  allowed.foldl (testDrop decideSeed x) allowed

theorem shrink_spec {decideSeed : Instance → Bool} (correct : ∀ y, decideSeed y = true ↔ y ∈ SmallRefutation)
    (x : Instance) (yes : x ∈ SmallRefutation) :
    let final := shrink decideSeed x
    final.Nodup ∧ final ⊆ x.2.1 ∧ refutes x final.toFinset ∧
      ∀ v ∈ final,withAllowed x (without final v) ∉ SmallRefutation := by
  have good : withAllowed x x.2.1.dedup ∈ SmallRefutation := by
    obtain ⟨s,legal,proof⟩ := yes
    exact ⟨s,fun v used => List.mem_dedup.mpr (legal v used),proof⟩
  obtain ⟨sub,feasible,noDrop⟩ := fold_drop correct x x.2.1.dedup x.2.1.dedup good
    (fun _ used absent => (absent used).elim)
  let final := shrink decideSeed x
  change final.Sublist x.2.1.dedup at sub
  change withAllowed x final ∈ SmallRefutation at feasible
  change ∀ v ∈ final,withAllowed x (without final v) ∉ SmallRefutation at noDrop
  obtain ⟨s,used,proof⟩ := feasible
  have all : final.toFinset ⊆ s := by
    classical
    intro v hv
    by_contra missing
    apply noDrop v (List.mem_toFinset.mp hv)
    exact ⟨s,fun u hu => without_iff.mpr ⟨used u hu,fun same => missing (same ▸ hu)⟩,proof⟩
  have equal : s = final.toFinset := Finset.Subset.antisymm (fun v h => List.mem_toFinset.mpr (used v h)) all
  exact ⟨sub.nodup (List.nodup_dedup _),fun _ h => List.mem_dedup.mp (sub.subset h),equal ▸ proof,noDrop⟩

def findSeed (decideSeed : Instance → Bool) (x : Instance) : Option (List Nat) :=
  if decideSeed x then some (shrink decideSeed x) else none

theorem find_complete {decideSeed : Instance → Bool} (correct : ∀ y, decideSeed y = true ↔ y ∈ SmallRefutation)
    (x : Instance) : (∃ seeds,findSeed decideSeed x = some seeds) ↔ x ∈ SmallRefutation := by
  cases h : decideSeed x <;> simp [findSeed,h,← correct x]

theorem find_witness {decideSeed : Instance → Bool} (correct : ∀ y, decideSeed y = true ↔ y ∈ SmallRefutation)
    {x : Instance} {seeds : List Nat} (found : findSeed decideSeed x = some seeds) :
    seeds.Nodup ∧ seeds ⊆ x.2.1 ∧ checkWitness (x,seeds) = true ∧
      ∀ v ∈ seeds,withAllowed x (without seeds v) ∉ SmallRefutation := by
  unfold findSeed at found
  split at found
  · rename_i yes
    obtain rfl := Option.some.inj found
    obtain ⟨distinct,subset,proof,minimal⟩ := shrink_spec correct x ((correct _).mp yes)
    exact ⟨distinct,subset,(check_witness_exact x distinct).mpr proof,minimal⟩
  · contradiction

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev Budget := encPair Ns N

private theorem without_poly : ComputableInPolyTime (fun p : List Nat × Nat => without p.1 p.2) (encPair Ns N) Ns := by
  let q := encPair Ns N
  have different : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => decide (p.2 ≠ p.1.2)) (encPair q N) B :=
    (bool_not.comp (decide_eq' (snd q N) (fst q N).snd')).of_enc_eq (fun _ => by simp)
  exact filterWithInput (test := fun (p : List Nat × Nat) x => decide (x ≠ p.2)) (fst Ns N) different

private theorem test_drop_poly {decideSeed : Instance → Bool} (time : ComputableInPolyTime decideSeed encInstance B) :
    ComputableInPolyTime (fun p : (Instance × List Nat) × Nat => testDrop decideSeed p.1.1 p.1.2 p.2)
      (encPair (encPair encInstance Ns) N) Ns := by
  let ctx := fst (encPair encInstance Ns) N
  let trial := snd (encPair encInstance Ns) N
  have smaller := without_poly.comp (ctx.snd'.prod trial)
  have query := ctx.fst'.fst'.prod (smaller.prod ctx.fst'.snd'.snd')
  exact (time.comp query).ite smaller ctx.snd'

theorem shrink_poly {decideSeed : Instance → Bool} (time : ComputableInPolyTime decideSeed encInstance B) :
    ComputableInPolyTime (shrink decideSeed) encInstance Ns := by
  let allowed := (AutarkyProfile.dedup_poly N).comp (snd C Budget).fst'
  apply (foldlWith_spec (step := testDrop decideSeed) id' allowed allowed (test_drop_poly time)
    (fun x _ live => live.Sublist x.2.1.dedup) (fun _ => List.Sublist.refl _)
    (fun x _ live v _ inside => (test_drop_sublist decideSeed x live v).trans inside)
    allowed.polyBounded_length ?_).1
  exact fun _ _ _ _ inside => length_encList_sublist N inside

theorem find_poly {decideSeed : Instance → Bool} (time : ComputableInPolyTime decideSeed encInstance B) :
    ComputableInPolyTime (findSeed decideSeed) encInstance (encOption Ns) :=
  time.ite ((optionSome Ns).comp (shrink_poly time)) (const none)

theorem witness_search_iff :
    (∃ finder : Instance → Option (List Nat),ComputableInPolyTime finder encInstance (encOption Ns) ∧
      (∀ x,(finder x).isSome = true ↔ x ∈ SmallRefutation) ∧
      (∀ x seeds,finder x = some seeds → seeds.Nodup ∧ seeds ⊆ x.2.1 ∧ checkWitness (x,seeds) = true)) ↔
    SmallRefutation ∈ P encInstance := by
  constructor
  · rintro ⟨finder,time,correct,_⟩
    exact ⟨fun x => (finder x).isSome,time.optionIsSome,fun x => (correct x).symm⟩
  · rintro ⟨run,time,spec⟩
    have correct (x : Instance) := (spec x).symm
    refine ⟨findSeed run,find_poly time,?_,?_⟩
    · intro x
      exact Option.isSome_iff_exists.trans (find_complete correct x)
    · intro x seeds found
      obtain ⟨unique,allowed,checked,_⟩ := find_witness correct found
      exact ⟨unique,allowed,checked⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search
