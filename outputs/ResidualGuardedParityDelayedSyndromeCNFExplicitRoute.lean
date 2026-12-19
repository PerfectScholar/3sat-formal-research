import ResidualGuardedParityDelayedSyndromeCNFTableRoute
import ResidualGuardedParityDelayedSyndromeOptionSupport

/-! On the reachable NAE blocks the target rule keeps all options before explicit tables. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineCoordinateSpan (setBit)
open Cslib.Logic.PL

private theorem two_literals (c : Clause Nat) (width : c.length = 3) (distinct : (c.map Prod.fst).Nodup) :
    ∃ l ∈ c, ∃ r ∈ c, l.1 ≠ r.1 := by
  cases c with
  | nil => simp at width
  | cons l tail =>
    cases tail with
    | nil => simp at width
    | cons r rest =>
      have other := (List.nodup_cons.mp distinct).1
      exact ⟨l,by simp,r,by simp,fun eq => other (by simp [eq])⟩

private theorem clause_span (p : Clause Nat × Nat) (width : p.1.length = 3)
    (distinct : (p.1.map Prod.fst).Nodup) (a : Assignment) : LocalSpan (clauseFactor p) a := by
  obtain ⟨l,hl,r,hr,ne⟩ := two_literals p.1 width distinct
  let u := copy p.2 l.1
  let v := copy p.2 r.1
  have separate : u ≠ v := fun same => ne (SignatureImage.coordinate_inj same).2
  let left := setBit a u l.2
  let right := setBit a v r.2
  let both := setBit left v r.2
  have leftOK : Local (clauseFactor p) left := (clauseFactor_exact ..).mpr
    ⟨l,hl,by simp [left,u,setBit]⟩
  have rightOK : Local (clauseFactor p) right := (clauseFactor_exact ..).mpr
    ⟨r,hr,by simp [right,v,setBit]⟩
  have bothOK : Local (clauseFactor p) both := (clauseFactor_exact ..).mpr
    ⟨r,hr,by simp [both,v,setBit]⟩
  have restore : (fun x => left x + right x + both x) = a := by
    funext x
    by_cases lx : x = u
    · have notRight : x ≠ v := fun rx => separate (lx.symm.trans rx)
      simp only [left,right,both,setBit,ite_eq_left lx,ite_eq_right notRight]
      cases l.2 <;> cases a x <;> decide
    · by_cases rx : x = v
      · simp only [left,right,both,setBit,ite_eq_right lx,ite_eq_left rx]
        cases r.2 <;> cases a x <;> decide
      · simp only [left,right,both,setBit,ite_eq_right lx,ite_eq_right rx]
        cases a x <;> decide
  intro P closed model
  rw [← restore]
  exact closed _ _ _ (model _ leftOK) (model _ rightOK) (model _ bothOK)

theorem encode_optionsSupported (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3)
    (distinct : ∀ c ∈ f, (c.map Prod.fst).Nodup) :
    OptionsSupported (encode f).1 (encode f).2 := by
  let pack := encode f
  have spans (a : Assignment) : ∀ g ∈ pack.2, LocalSpan g a := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | clause
    · exact localSpan_of_local ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp clause
      have there := List.fst_mem_of_mem_zipIdx hq
      exact clause_span q (width q.1 there) (distinct q.1 there) a
  let a := lift (fun _ => false)
  have shared : pack.1.Holds a := lift_guard f _
  refine ⟨?_,⟨a,shared,spans a⟩,?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | clause
    · simp [baseFactor]
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp clause
      have length : (clauseFactor q).2.length = 3 := by
        simp [clauseFactor,width q.1 (List.fst_mem_of_mem_zipIdx hq)]
      intro zero
      rw [zero] at length
      cases length
  · intro g hg F hF
    rcases List.mem_cons.mp hg with rfl | clause
    · obtain rfl := List.mem_singleton.mp hF
      exact ⟨a,shared,by simp [AffineSystem.Holds],spans a⟩
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp clause
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hF
      let witness := lift (fun _ => l.2)
      refine ⟨witness,lift_guard f _,?_,spans witness⟩
      intro e he
      obtain rfl := List.mem_singleton.mp he
      exact (AffineClauseVolume.pin_holds ..).mpr (lift_copy ..)

theorem encoded_explicit_target (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3)
    (distinct : ∀ c ∈ f, (c.map Prod.fst).Nodup) (bad : ¬ f.Satisfiable) :
    let p := settle (encode f)
    Target.close p.1 p.2 = p.2 ∧ Target.probe p.1 p.2 = none ∧ checkWithTarget p.1 p.2 = acceptsRows p.1 p.2 := by
  let pack := encode f
  let p := settle pack
  have valid : Valid pack.2 := encode_valid f
  have impossible : ¬ ∃ a, Holds p.2 a ∧ p.1.Holds a := by
    intro model
    exact bad ((encode_exact f).mp ((settle_exact pack valid).mp model))
  exact supported_target_route p.1 p.2
    (settle_optionsSupported pack.1 pack.2 valid (encode_optionsSupported f width distinct)) impossible

theorem nae_signature_route {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (expand : NAE.LargeUnions edges 4) (bad : ¬ ∃ a, NAE.Coloring edges a) :
    let f := NAE.encode edges
    let p := settle (encode f)
    Target.close p.1 p.2 = p.2 ∧ Target.probe p.1 p.2 = none ∧ decideThree f = acceptsRows p.1 p.2 := by
  let f := NAE.encode edges
  have shape := NAE.uniform_encode edges uniform
  have badCNF : ¬ f.Satisfiable := by
    rintro ⟨a,model⟩
    exact bad ⟨a,NAE.eval_encode.mp model⟩
  obtain ⟨fixed,unknown,explicit⟩ := encoded_explicit_target f
    (fun c hc => (shape c hc).1) (fun c hc => (shape c hc).2.1) badCNF
  exact ⟨fixed,unknown,(nae_target_route uniform expand bad).trans explicit⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_signature_route
