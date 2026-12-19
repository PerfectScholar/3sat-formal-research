import ResidualSeedAutarkyCompactPaired

namespace CanonicalResidual.SeedAutarky.Compact.Paired

open Cslib.Logic.PL
open AutarkyWidth (rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 2000000

/-- Enumerate the three mutex-consistent states of each supplied source name. -/
def pinSets : List Nat → List (Clause Nat)
  | [] => [[]]
  | v :: vs => states.flatMap fun s => (pinSets vs).map (fun rest => pins v s ++ rest)

def coverPins (vs : List Nat) : Clause Nat := vs.flatMap fun v => pins v (false,false)

def coverSlices (g : CNF Nat) (vs : List Nat) : List (CNF Nat) :=
  (pinSets vs).map (fun ps => GuardAnchorChain.condition (g,ps))

theorem pinSets_length (vs : List Nat) : (pinSets vs).length = 3^vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [pinSets,states,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    omega

theorem coverSlices_length (g : CNF Nat) (vs : List Nat) :
    (coverSlices g vs).length = 3^vs.length := by
  simp [coverSlices,pinSets_length]

private theorem names_of_pins {vs : List Nat} {ps : Clause Nat} (chosen : ps ∈ pinSets vs) :
    ps.map Prod.fst = (coverPins vs).map Prod.fst := by
  induction vs generalizing ps with
  | nil =>
    obtain rfl := List.mem_singleton.mp chosen
    rfl
  | cons v vs ih =>
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp chosen
    obtain ⟨rest,inTail,rfl⟩ := List.mem_map.mp hs
    simp only [coverPins,List.flatMap_cons,List.map_append]
    have eq := ih inTail
    unfold coverPins at eq
    rw [eq]
    rfl

private theorem fitted_set {g : CNF Nat} {vs : List Nat} {c : Nat → Bool}
    (allMutex : ∀ v ∈ vs, mutex v ∈ g) (model : g.eval c = true) :
    ∃ ps ∈ pinSets vs, GuardAnchorChain.Fits ps c := by
  induction vs with
  | nil => exact ⟨[],List.mem_cons_self,fun _ h => (List.not_mem_nil h).elim⟩
  | cons v vs ih =>
    have legal := (mutex_eval c v).mp ((CNF.eval_eq_true_iff ..).mp model _ (allMutex v List.mem_cons_self))
    let s : State := (c (rail (v,true)),c (rail (v,false)))
    have state : s ∈ states := by
      cases pos : c (rail (v,true)) <;> cases neg : c (rail (v,false))
      · simp [s,states,pos,neg]
      · simp [s,states,pos,neg]
      · simp [s,states,pos,neg]
      · exact (legal ⟨pos,neg⟩).elim
    have head : GuardAnchorChain.Fits (pins v s) c := by simp [GuardAnchorChain.Fits,pins,s,Literal.eval]
    obtain ⟨tail,used,fits⟩ := ih (fun u hu => allMutex u (List.mem_cons_of_mem _ hu))
    refine ⟨pins v s ++ tail,List.mem_flatMap.mpr ⟨s,state,List.mem_map_of_mem used⟩,?_⟩
    intro l hl
    exact (List.mem_append.mp hl).elim (head l) (fits l)

theorem coverSlices_exact {g : CNF Nat} {vs : List Nat} (allMutex : ∀ v ∈ vs, mutex v ∈ g)
    (covered : GuardAnchorChain.covers (g,coverPins vs) = true) :
    (∀ h ∈ coverSlices g vs, ClauseMinimum.narrow h = true) ∧
    ∀ c : Nat → Bool, g.eval c = true ↔ ∃ h ∈ coverSlices g vs, h.eval c = true := by
  have shape : ∀ r ∈ g, r.length ≤ 2 ∨
      r.length ≤ 3 ∧ ∃ l ∈ r, l.1 ∈ (coverPins vs).map Prod.fst := by
    simpa [GuardAnchorChain.covers,GuardAnchorChain.hit,GuardFactor.short,
      List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true] using covered
  constructor
  · intro h used
    obtain ⟨ps,placed,rfl⟩ := List.mem_map.mp used
    apply (ClauseMinimum.narrow_exact _).mpr
    intro r hr
    rcases List.mem_append.mp hr with unit | rest
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
      simp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
      rcases shape q (List.mem_filter.mp hq).1 with short | ⟨width,l,hl,owned⟩
      · exact (List.length_filter_le ..).trans short
      · have smaller : (q.filter (fun w => !(ps.map Prod.fst).contains w.1)).length < q.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨l,hl,by simp [names_of_pins placed,owned]⟩
        exact Nat.le_of_lt_succ (smaller.trans_le width)
  · intro c
    constructor
    · intro model
      obtain ⟨ps,used,fits⟩ := fitted_set allMutex model
      exact ⟨_,List.mem_map_of_mem used,(GuardAnchorChain.condition_exact ..).mpr ⟨fits,model⟩⟩
    · rintro ⟨h,used,model⟩
      obtain ⟨ps,_,rfl⟩ := List.mem_map.mp used
      exact ((GuardAnchorChain.condition_exact ..).mp model).2

#print axioms coverSlices_length
#print axioms coverSlices_exact

end CanonicalResidual.SeedAutarky.Compact.Paired
