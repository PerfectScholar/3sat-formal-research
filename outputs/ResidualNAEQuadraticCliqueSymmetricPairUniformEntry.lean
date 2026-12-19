import ResidualNAEQuadraticCliqueSymmetricPairUniformFrontier
import ResidualNAEQuadraticCliqueSymmetricPairUniformBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open RootDebit (symmetricBias)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 1030000

def capacity (ps : List Key) : Nat := (ps.length+1)^4

def choose (cap : Nat) (es : List Coupling) (ps : List Key) : Option (List Key) :=
  let greedy := ExceptionSet.run es ps
  if cap < 3^greedy.2.length then none
  else
    let pins := (explore cap es ps).1.getD greedy.2.flatten
    if 3^pins.length ≤ cap then some pins else none

theorem choose_sound {cap : Nat} {es : List Coupling} {ps ds : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (h : choose cap es ps = some ds) :
    ds.Nodup ∧ ds ⊆ ps ∧ Stable es (remain ps ds) := by
  dsimp only [choose] at h
  split at h
  next => cases h
  next =>
    split at h
    next =>
      obtain rfl := Option.some.inj h
      cases picked : (explore cap es ps).1 with
      | some ds => simpa only [picked,Option.getD_some] using resolve_sound sym nd picked
      | none =>
        have inv := run_maintained es ps nd
        have nodups := List.nodup_append'.mp (inv.partition.nodup_iff.mpr nd)
        have restSym := symmetric_sub sym (fun _ mem => inv.partition.subset (List.mem_append_right _ mem))
        have stable := fits_stable restSym (run_rest_fits nd sym)
        simpa only [picked,Option.getD_none] using
          (show (run es ps).2.flatten.Nodup ∧ (run es ps).2.flatten ⊆ ps ∧
              Stable es (remain ps (run es ps).2.flatten) from
            ⟨nodups.1,fun _ mem => inv.partition.subset (List.mem_append_left _ mem),
              stable_sub (run_choices es ps nd).subset stable⟩)
    next => cases h

theorem choose_complete {cap : Nat} {es : List Coupling} {ps target : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (targetNd : target.Nodup) (targetSub : target ⊆ ps)
    (stable : Stable es (remain ps target)) (enough : 6^target.length ≤ cap) :
    ∃ ds, choose cap es ps = some ds ∧ 3^ds.length ≤ cap := by
  have min := obstruction_packing_lower nd stable
  have cubes : 3^target.length ≤ cap :=
    (Nat.pow_le_pow_left (by decide : 3 ≤ 6) target.length).trans enough
  have lower : 3^(ExceptionSet.run es ps).2.length ≤ cap :=
    (Nat.pow_le_pow_right (by decide) min).trans cubes
  obtain ⟨ds,found,sz⟩ := explore_complete sym nd targetNd targetSub stable enough
  have enoughCodes : 3^ds.length ≤ cap := (Nat.pow_le_pow_right (by decide) sz).trans cubes
  exact ⟨ds,by simp [choose,not_lt_of_ge lower,found,enoughCodes],enoughCodes⟩

def runCodes (cap : Nat) (es : List Coupling) (ps ds : List Key) (t : Int) : Option Bool :=
  let xs := remain ps ds
  let m := model es xs
  (codes cap ds.length).map (fun zs => zs.any (fun z => conditioned es ds xs m z t))

theorem run_codes_exact {cap : Nat} {es : List Coupling} {ps ds : List Key} {t : Int} {out : Bool}
    (sym : symmetricBias es ps = true) (nd : (endpoints ps).Nodup)
    (du : ds.Nodup) (sub : ds ⊆ ps) (ok : Stable es (remain ps ds))
    (h : runCodes cap es ps ds t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold runCodes at h
  cases hs : codes cap ds.length with
  | none => simp [hs] at h
  | some ws =>
    obtain ⟨_,eq⟩ := codes_some hs
    have attr := for_pins_exact (k := ds.length) sym nd du sub le_rfl ok t
    unfold forPins at attr
    rw [configurations_exact le_rfl] at attr
    have got := Option.some.inj (by simpa only [hs,Option.map_some] using h :
      some (ws.any (fun z => conditioned es ds (remain ps ds) (model es (remain ps ds)) z t)) = some out)
    rw [eq] at got
    exact got ▸ attr

def solve (es : List Coupling) (ps : List Key) (t : Int) : Option Bool :=
  if symmetricBias es ps then (choose (capacity ps) es ps).bind (fun ds => runCodes (capacity ps) es ps ds t)
  else none

theorem solve_exact {es : List Coupling} {ps : List Key} {t : Int} {out : Bool}
    (nd : (endpoints ps).Nodup) (h : solve es ps t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold solve at h
  split at h
  next sym =>
    cases hds : choose (capacity ps) es ps with
    | none => simp [hds] at h
    | some ds =>
      rw [hds,Option.bind_some] at h
      obtain ⟨du,sub,ok⟩ := choose_sound sym (roster_nodup nd) hds
      exact run_codes_exact sym nd du sub ok h
  next => cases h

theorem solve_complete {es : List Coupling} {ps target : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (targetNd : target.Nodup) (targetSub : target ⊆ ps)
    (stable : Stable es (remain ps target)) (fitsBudget : 6^target.length ≤ capacity ps) (t : Int) :
    ∃ out, solve es ps t = some out := by
  obtain ⟨ds,hds,small⟩ := choose_complete sym nd targetNd targetSub stable fitsBudget
  let xs := remain ps ds
  exact ⟨(representatives ds.length).any (fun z => conditioned es ds xs (model es xs) z t),
    by simp [solve,sym,hds,runCodes,codes_exact,small,xs]⟩

def check (es : List Coupling) (ps : List Key) : Bool :=
  solve es ps (-1) == some false

def combined (es : List Coupling) (ps : List Key) : Bool :=
  check es ps || Pinned.combinedPin es ps

def recognizeUniform := recognizeWith combined

theorem recognize_uniform_exact {e q : Energy} (h : recognizeUniform e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  rcases Bool.or_eq_true_iff.mp safe with uniform | prior
  · have no := (solve_exact nd (beq_iff_eq.mp uniform)).mpr
    by_contra bad
    cases no ⟨a,by omega⟩
  · rcases Bool.or_eq_true_iff.mp prior with pin | old
    · have no := (Pinned.pivot_search_exact nd (beq_iff_eq.mp pin)).mpr
      by_contra bad
      cases no ⟨a,by omega⟩
    · rcases Bool.or_eq_true_iff.mp old with counts | basic
      · exact class_check_sound nd (net_check_eq es ps ▸ counts) a
      · rcases Bool.or_eq_true_iff.mp basic with debit | tabulated
        · exact RootDebit.Peel.iterated_check_sound es ps nd debit a
        · exact TernaryProfile.profile_check_sound nd tabulated a

#print axioms choose_sound
#print axioms choose_complete
#print axioms run_codes_exact
#print axioms solve_exact
#print axioms solve_complete
#print axioms recognize_uniform_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
