import ResidualNAEQuadraticCliqueSymmetricPairBounds

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open DensePairs.SoftLock (sameEnergyCheck same_energy_check_exact)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (expand)

set_option maxHeartbeats 2200000

private theorem row_off {w : Int} {p : Key} (h : p.1 ≠ p.2) :
    (uniformRow w p).1.1 ≠ (uniformRow w p).1.2 := by
  unfold uniformRow edge
  split
  · exact h
  · exact Ne.symm h

private theorem compressed_off {es : List Coupling} {ps : List Key}
    (clean : Fixed.Canonical es) (nd : (endpoints ps).Nodup) :
    ∀ r ∈ compressed es ps, r.1.1 ≠ r.1.2 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨pq,use,rfl⟩ := List.mem_map.mp h
      obtain ⟨p,q⟩ := pair_members use
      exact row_off (fun eq => pair_distinct (roster_nodup nd) use
        (List.inj_on_of_nodup_map (firsts_nodup nd) p q eq))
    · obtain ⟨pv,use,rfl⟩ := List.mem_map.mp h
      obtain ⟨p,hp,links⟩ := List.mem_flatMap.mp use
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp links
      have off : v ∉ endpoints ps := by simpa [singletons] using (List.mem_filter.mp hv).2
      apply row_off
      change p.1 ≠ v
      intro eq
      exact off (eq ▸ (endpoint_used hp).1)
  · exact (clean.2 r (List.mem_filter.mp h).1).1.ne

private theorem integer_feasible (t : Int) (es : List Coupling) :
    Feasible (t,es) ↔ ∃ a, Iteration.evalInteger es a ≤ t := by
  apply exists_congr
  intro a
  change energyCost a es ≤ (t : ℚ) ↔ _
  rw [← Iteration.evalInteger_exact]
  exact Int.cast_le

theorem template_exact_of_nonneg (es : List Coupling) {ps : List Key} (clean : Fixed.Canonical es)
    (nd : (endpoints ps).Nodup) (nonneg : ∀ a, 0 ≤ defectEnergy es ps a) (t : Int) :
    Feasible (t-constant es ps,compressed es ps) ↔ Feasible (t,template es ps) := by
  rw [integer_feasible,integer_feasible]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨expand (liftTable ps) a,?_⟩
    rw [lift_decomposition es nd]
    omega
  · rintro ⟨a,ha⟩
    rw [template_decomposition es nd] at ha
    have defect := nonneg a
    obtain ⟨b,hb⟩ := round_zero_spins _ (compressed_off clean nd) _
      (mean_ternary a ps)
    exact ⟨b,by omega⟩

theorem template_exact (es : List Coupling) {ps : List Key} (clean : Fixed.Canonical es)
    (nd : (endpoints ps).Nodup) (loads : loadCheck es ps = true) (t : Int) :
    Feasible (t-constant es ps,compressed es ps) ↔ Feasible (t,template es ps) :=
  template_exact_of_nonneg es clean nd (fun a => defect_nonneg es nd a loads) t

def matching (es : List Coupling) (w : Int) : List Key :=
  (es.filter (fun r => r.2 == w)).map Prod.fst

def rosterCheck (ps : List Key) : Bool :=
  let vs := endpoints ps
  !ps.isEmpty && (vs.eraseDups.length == vs.length)

theorem roster_valid {ps : List Key} (h : rosterCheck ps = true) :
    (endpoints ps).Nodup := by
  have length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  have eq := (List.eraseDups_sublist (endpoints ps)).eq_of_length length
  exact eq ▸ List.nodup_eraseDups _

def reconstructed (e : Energy) (ps : List Key) : Energy :=
  Budget.normalize (e.1,template e.2 ps)

def quotient (e : Energy) (ps : List Key) : Energy :=
  Budget.normalize (e.1-constant e.2 ps,compressed e.2 ps)

def validateWith (check : List Coupling → List Key → Bool) (e : Energy) (ps : List Key) : Option Energy :=
  if rosterCheck ps && check e.2 ps && sameEnergyCheck e (reconstructed e ps) then
    some (quotient e ps)
  else none

theorem validate_with_exact {check : List Coupling → List Key → Bool} {e : Energy} {ps : List Key}
    {q : Energy} (safe : (endpoints ps).Nodup → check e.2 ps = true → ∀ a, 0 ≤ defectEnergy e.2 ps a)
    (clean : Fixed.Canonical e.2) (hit : validateWith check e ps = some q) : Feasible q ↔ Feasible e := by
  unfold validateWith at hit
  split at hit
  next h =>
    have eq := Option.some.inj hit
    obtain ⟨both,matchRows⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape,loads⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨threshold,rows⟩ := (same_energy_check_exact clean).mp matchRows
    have same : Feasible (reconstructed e ps) ↔ Feasible e := by
      apply exists_congr
      intro a
      have equal : energyCost a e.2 = energyCost a (reconstructed e ps).2 := (rows.map _).sum_eq
      change energyCost a (reconstructed e ps).2 ≤ ((reconstructed e ps).1 : ℚ) ↔
        energyCost a e.2 ≤ (e.1 : ℚ)
      rw [threshold,equal]
    rw [← eq]
    have nd := roster_valid shape
    exact (Budget.normalize_feasible _).trans
      ((template_exact_of_nonneg e.2 clean nd (safe nd loads) e.1).trans
        ((Budget.normalize_feasible _).symm.trans same))
  next => cases hit

def validate := validateWith loadCheck

theorem validate_exact {e : Energy} {ps : List Key} {q : Energy}
    (clean : Fixed.Canonical e.2) (hit : validate e ps = some q) : Feasible q ↔ Feasible e :=
  validate_with_exact (fun nd loads a => defect_nonneg e.2 nd a loads) clean hit

def prices (es : List Coupling) : List Int := ((es.filter (fun r => decide (r.2 < 0))).map Prod.snd).eraseDups

def recognizeWith (check : List Coupling → List Key → Bool) (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  (prices c.2).findSome? (fun w => validateWith check c (matching c.2 w))

theorem recognize_with_exact {check : List Coupling → List Key → Bool}
    (safe : ∀ es ps, (endpoints ps).Nodup → check es ps = true → ∀ a, 0 ≤ defectEnergy es ps a)
    {e q : Energy} (hit : recognizeWith check e = some q) : Feasible q ↔ Feasible e := by
  obtain ⟨_,w,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact (validate_with_exact (safe _ (matching (Budget.normalize e).2 w)) (Fixed.normalize_canonical e)
    found).trans (Budget.normalize_feasible e)

def recognize := recognizeWith loadCheck

theorem recognize_exact {e q : Energy} (hit : recognize e = some q) : Feasible q ↔ Feasible e :=
  recognize_with_exact (fun es _ nd h a => defect_nonneg es nd a h) hit

def retract (e : Energy) : Energy := (recognize e).getD e

theorem retract_exact (e : Energy) : Feasible (retract e) ↔ Feasible e := by
  cases hit : recognize e with
  | none => simp only [retract,hit,Option.getD_none]
  | some q => simpa only [retract,hit,Option.getD_some] using recognize_exact hit

#print axioms template_exact
#print axioms validate_exact
#print axioms recognize_exact
#print axioms retract_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
