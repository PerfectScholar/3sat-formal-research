import ResidualSemanticSupportPrivateWitnessFactoredNative
import ResidualSemanticSupportPrivateWitnessLargeAttempt

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows)
open Large (CacheValid writeBack)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)
open WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
  (attemptFinish attempt_finish_exact attempt_finish_poly)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def regionQuery (k : Nat) (f : CNF Nat) (q : Region) : Option Profile :=
  if layout f.distinctVars.length f q.1 q.2 then make k (localRows f q.2,q) else none

def explore (k : Nat) (f : CNF Nat) : Option Profile :=
  (candidates f.distinctVars.length f).findSome? (regionQuery k f)

theorem explore_found {k : Nat} {f : CNF Nat} {p : Profile} (hit : explore k f = some p) :
    ∃ q ∈ candidates f.distinctVars.length f,
      layout f.distinctVars.length f q.1 q.2 = true ∧ CacheValid (localRows f q.2,q) p := by
  obtain ⟨before,q,after,eq,done,_⟩ := List.findSome?_eq_some_iff.mp hit
  have offered : q ∈ candidates f.distinctVars.length f := by rw [eq]; simp
  by_cases valid : layout f.distinctVars.length f q.1 q.2 = true
  · exact ⟨q,offered,valid,make_valid (by simpa [regionQuery,valid] using done)⟩
  · simp [regionQuery,valid] at done

theorem explore_total_on_candidate {k : Nat} {f : CNF Nat} {q : Region}
    (offered : q ∈ candidates f.distinctVars.length f)
    (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (each : ∀ g ∈ keys (localRows f q.2,q), (∃ block ∈ blocks g, solveBlock k block = some none) ∨
      (∀ block ∈ blocks g, (solveBlock k block).isSome = true)) : (explore k f).isSome = true := by
  cases found : explore k f with
  | none =>
    have failed : regionQuery k f q = none := List.findSome?_eq_none_iff.mp found q offered
    simp [regionQuery,valid] at failed
    have complete := make_total each
    simp [failed] at complete
  | some p => rfl

def reduce (k : Nat) (f : CNF Nat) : Option (CNF Nat × Profile) :=
  (explore k f).map (fun p => (writeBack f p,p))

theorem reduce_exact {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p)) :
    ∀ a : Nat → Bool,g.eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∉ p.1.2.2,w v = a v) ∧ f.eval w = true := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,cert⟩ := explore_found found
  intro a
  rw [cert.1]
  exact Large.exact_writeBack_of_cache (candidates_shape offered).1 valid cert a

theorem reduce_replays {k : Nat} {f g : CNF Nat} {p : Profile} {a : Names}
    (hit : reduce k f = some (g,p)) (model : g.eval a.contains = true) :
    ∃ w, lift p a = some w ∧ f.eval w.contains = true ∧
      ∀ v ∉ p.1.2.2,w.contains v = a.contains v := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,cert⟩ := explore_found found
  rw [cert.1]
  exact Large.replay_writeBack_of_cache (candidates_shape offered).1 valid cert model

theorem reduce_strict {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p)) :
    g.distinctVars.length < f.distinctVars.length := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,cert⟩ := explore_found found
  exact Large.write_back_strict_of_cache offered valid cert

theorem reduce_width {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p))
    (old : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,cert⟩ := explore_found found
  have equal : writeBack f p = replace f.distinctVars.length f q := by
    unfold writeBack replace
    rw [cert.1,Large.summary_of_cache cert (layout_exact.mp valid).2.1]
  rw [equal]
  exact replace_width (candidates_shape offered).1 old

theorem reduce_sat {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p)) :
    g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,full⟩ := (reduce_exact hit a).mp model
    exact ⟨w,full⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduce_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private abbrev C := encCNF
private abbrev B := encBool
private abbrev Ns := encList encNat
private abbrev Reg := encPair Ns Ns
private abbrev Q := encPair C Reg
private abbrev ProfileCode := encPair Q (encList (encPair C (encOption Ns)))

attribute [local irreducible] make layout in
theorem region_query_poly (k : Nat) : ComputableInPolyTime
    (fun q : TableInput => regionQuery k q.1 q.2) Q (encOption ProfileCode) := by
  let data := (fst C Reg).prod (snd C Reg).snd'
  let prepared := (TwoTerminal.localRows_poly.comp data).prod (snd C Reg)
  unfold regionQuery
  exact Large.full_layout_poly.ite ((make_poly k).comp prepared) (const none)

theorem explore_poly (k : Nat) : ComputableInPolyTime (explore k) C (encOption ProfileCode) :=
  findSome_poly Large.full_candidates_poly (region_query_poly k)

attribute [local irreducible] explore writeBack in
theorem reduce_poly (k : Nat) : ComputableInPolyTime (reduce k) C (encOption (encPair C ProfileCode)) := by
  unfold reduce
  exact optionMapWithInput (f := fun f p => (writeBack f p,p)) (explore_poly k)
    (Large.write_back_poly.prod (snd C ProfileCode))

def phaseTry (k : Nat) (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then (reduce k f).bind (fun p => attemptFinish p.1)
  else some false

theorem phase_try_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : phaseTry k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · rw [phaseTry,ite_eq_left narrow] at hit
    obtain ⟨⟨g,p⟩,found,done⟩ := Option.bind_eq_some_iff.mp hit
    have before := (width_iff _).mp narrow
    have after := reduce_width found before
    exact (attempt_finish_exact done).trans
      ((and_iff_right after).trans ((reduce_sat found).trans (and_iff_right before).symm))
  · rw [phaseTry,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun no => Bool.noConfusion no,fun yes => (narrow ((width_iff _).mpr yes.1)).elim⟩

attribute [local irreducible] reduce attemptFinish in
theorem phase_try_poly (k : Nat) : ComputableInPolyTime (phaseTry k) C (encOption B) := by
  let Answer := encPair C ProfileCode
  have finish := attempt_finish_poly.comp (snd C Answer).fst'
  have branch := optionElimWithInput
    (body := fun (_ : CNF Nat) (p : CNF Nat × Profile) => attemptFinish p.1)
    (reduce_poly k) (const none) finish
  apply (width_poly.ite branch (const (some false))).of_enc_eq
  intro f
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · rw [phaseTry,ite_eq_left narrow]
    cases reduce k f <;> simp [narrow]
  · simp [phaseTry,narrow]

def attempt (k : Nat) (f : CNF Nat) : Option Bool :=
  (Large.attempt k f).orElse (fun _ => phaseTry k f)

theorem attempt_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases prior : Large.attempt k f with
  | none => exact phase_try_exact (by simpa [attempt,prior] using hit)
  | some r => exact Large.attempt_exact (prior.trans (by simpa [attempt,prior] using hit))

theorem attempt_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : Large.attempt k f = some b) :
    attempt k f = some b := by simp [attempt,old]

attribute [local irreducible] Large.attempt phaseTry in
theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) C (encOption B) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    (Large.attempt_poly k) (phase_try_poly k) ((optionSome B).comp (snd C B))
  apply run.of_enc_eq
  intro f
  cases h : Large.attempt k f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored
