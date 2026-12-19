import ResidualNAEQuadraticCliqueSymmetricPairJointCondition

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open RootDebit (symmetricBias defect_perm)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 1450000

/-- Reject with the packing lower bound, take a certified short removal set, or refine it. -/
def select (k : Nat) (es : List Coupling) (ps : List Key) : Option (List Key) :=
  let result := ExceptionSet.run es ps
  if k < result.2.length then none
  else
    let packed := result.2.flatten
    if packed.length ≤ k then some packed else bounded es k ps

theorem select_sound {k : Nat} {es : List Coupling} {ps pins : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (h : select k es ps = some pins) :
    pins.Nodup ∧ pins ⊆ ps ∧ pins.length ≤ k ∧ Stable es (remain ps pins) := by
  dsimp only [select] at h
  split at h
  next => cases h
  next =>
    split at h
    next enough =>
      obtain rfl := Option.some.inj h
      have inv := run_maintained es ps nd
      have nodups := List.nodup_append'.mp (inv.partition.nodup_iff.mpr nd)
      have restSym := symmetric_sub sym (fun _ mem => inv.partition.subset (List.mem_append_right _ mem))
      have stable := fits_stable restSym (run_rest_fits nd sym)
      exact ⟨nodups.1,fun _ mem => inv.partition.subset (List.mem_append_left _ mem),enough,
        stable_sub (run_choices es ps nd).subset stable⟩
    next => exact bounded_sound sym nd h

theorem select_complete {k : Nat} {es : List Coupling} {ps ds : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (size : ds.length ≤ k) (ok : Stable es (remain ps ds)) : ∃ out, select k es ps = some out := by
  have under := (obstruction_packing_lower nd ok).trans size
  dsimp only [select]
  rw [ite_eq_right (not_lt_of_ge under)]
  split
  next => exact ⟨_,rfl⟩
  next => exact bounded_complete sym nd size ok

def forPins (k : Nat) (es : List Coupling) (ps pins : List Key) (t : Int) : Bool :=
  let xs := remain ps pins
  let m := model es xs
  (configurations k pins.length).any (fun zs => conditioned es pins xs m zs t)

theorem for_pins_exact {k : Nat} {es : List Coupling} {ps pins : List Key}
    (sym : symmetricBias es ps = true) (nd : (endpoints ps).Nodup)
    (pinUnique : pins.Nodup) (sub : pins ⊆ ps) (cap : pins.length ≤ k)
    (good : Stable es (remain ps pins)) (t : Int) :
    forPins k es ps pins t = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  let xs := remain ps pins
  let m := model es xs
  have sourceNd := roster_nodup nd
  have part := block_partition sourceNd sub pinUnique
  have n : (endpoints (pins++xs)).Nodup :=
    ((part.flatMap_right fun (p : Key) => [p.1,p.2]).nodup_iff).mpr nd
  have tailSym : symmetricBias es xs = true := symmetric_sub sym List.filter_sublist.subset
  have tailNd : xs.Nodup := sourceNd.filter _
  have fit : fits es xs m = true := model_fits tailSym tailNd good
  have moved := defect_perm part.symm sym
  have runFor (zs : List TernaryProfile.Spin) (hz : zs ∈ representatives pins.length) :=
    conditioned_exact (representatives_fit hz) n (split_perm es xs) (split_disjoint es xs) fit t
  change (configurations k pins.length).any (fun zs => conditioned es pins xs m zs t) = true ↔ _
  rw [configurations_exact cap]
  constructor
  · intro h
    obtain ⟨zs,hz,yes⟩ := List.any_eq_true.mp h
    obtain ⟨a,_,value⟩ := (runFor zs hz).mp yes
    exact ⟨a,(moved a).trans_le value⟩
  · rintro ⟨a,ha⟩
    have cover := representatives_cover (pins.map (read a))
    rw [List.length_map] at cover
    rcases cover with positive | reflected
    · exact List.any_eq_true.mpr ⟨_,positive,(runFor _ positive).mpr
        ⟨a,rfl,(moved a).symm.trans_le ha⟩⟩
    · let b := fun x => !a x
      have matchCodes : pins.map (read b) = (pins.map (read a)).map TernaryProfile.flip := by
        rw [List.map_map]
        exact List.map_congr_left (fun p _ => read_flip a p)
      exact List.any_eq_true.mpr ⟨_,reflected,(runFor _ reflected).mpr
        ⟨b,matchCodes,(moved b).symm.trans_le ((defect_flip es ps a).trans_le ha)⟩⟩

def search (k : Nat) (es : List Coupling) (ps : List Key) (t : Int) : Option Bool :=
  if symmetricBias es ps then (select k es ps).map (fun pins => forPins k es ps pins t)
  else none

theorem search_exact {k : Nat} {es : List Coupling} {ps : List Key} {t : Int} {out : Bool}
    (nd : (endpoints ps).Nodup) (h : search k es ps t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold search at h
  split at h
  next sym =>
    cases chosen : select k es ps with
    | none => simp [chosen] at h
    | some pins =>
      rw [chosen,Option.map_some] at h
      rw [← Option.some.inj h]
      obtain ⟨clean,sub,cap,stable⟩ := select_sound sym (roster_nodup nd) chosen
      exact for_pins_exact sym nd clean sub cap stable t
  next => cases h

theorem search_resolves {k : Nat} {es : List Coupling} {ps ds : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (sz : ds.length ≤ k) (stable : Stable es (remain ps ds)) (t : Int) :
    ∃ answer, search k es ps t = some answer := by
  obtain ⟨pins,found⟩ := select_complete sym nd sz stable
  exact ⟨forPins k es ps pins t,by simp [search,sym,found]⟩

def jointCheck (k : Nat) (es : List Coupling) (ps : List Key) : Bool :=
  search k es ps (-1) == some false

def combinedJoint (k : Nat) (es : List Coupling) (ps : List Key) : Bool :=
  jointCheck k es ps || Pinned.combinedPin es ps

def recognizeWithJoint (k : Nat) := recognizeWith (combinedJoint k)

theorem recognize_with_joint_exact {k : Nat} {e q : Energy} (h : recognizeWithJoint k e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  rcases Bool.or_eq_true_iff.mp safe with joint | prior
  · have no := (search_exact nd (beq_iff_eq.mp joint)).mpr
    by_contra bad
    cases no ⟨a,by omega⟩
  · rcases Bool.or_eq_true_iff.mp prior with pin | old
    · have no := (Pinned.pivot_search_exact nd (beq_iff_eq.mp pin)).mpr
      by_contra bad
      cases no ⟨a,by omega⟩
    · rcases Bool.or_eq_true_iff.mp old with counts | basic
      · exact class_check_sound nd (net_check_eq es ps ▸ counts) a
      · rcases Bool.or_eq_true_iff.mp basic with debit | profile
        · exact RootDebit.Peel.iterated_check_sound es ps nd debit a
        · exact TernaryProfile.profile_check_sound nd profile a

#print axioms select_sound
#print axioms select_complete
#print axioms for_pins_exact
#print axioms search_exact
#print axioms search_resolves
#print axioms recognize_with_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
