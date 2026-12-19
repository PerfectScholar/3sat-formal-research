import ResidualPhaseProductAlphabetDecision

namespace CanonicalResidual.ProjectionWidth.ProductSeeds

open Cslib.Logic.PL
open ProductZone (Entry Counter formula)
open ProductPlan (Table Certified solveKeys)

abbrev Key := ProductAlphabet.Key

def componentKeys (e : Entry) : List Key := (formula e).map (fun r => (e,r))

def basis (qs : List Key) : List Key := (ProductAlphabet.entries qs).flatMap componentKeys

def mark (bs : List Key) : Table := bs.map (fun q => (q,some true))

def initial (qs bs : List Key) : Table := solveKeys qs ++ mark bs

def enrichWith (qs bs : List Key) : Table :=
  ProductResolution.addFacts (ProductAlphabet.extend (qs ++ bs)) (initial qs bs)

def enrich (qs : List Key) : Table := enrichWith qs (basis qs)

theorem mem_basis {qs : List Key} {q : Key} :
    q ∈ basis qs ↔ q.1 ∈ ProductAlphabet.entries qs ∧ q.2 ∈ formula q.1 := by
  rcases q with ⟨e,r⟩
  constructor
  · intro h
    obtain ⟨x,hx,inComponent⟩ := List.mem_flatMap.mp h
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (show (e,r) ∈ (formula x).map (fun r => (x,r)) from inComponent)
    have entry : x = e := congrArg Prod.fst eq
    have same : s = r := congrArg Prod.snd eq
    exact ⟨entry ▸ hx,by simpa only [entry,same] using hs⟩
  · rintro ⟨he,hr⟩
    exact List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem hr⟩

theorem basis_count (qs : List Key) :
    (basis qs).length = ((ProductAlphabet.entries qs).map (fun e => (formula e).length)).sum := by
  simp only [basis,List.length_flatMap,componentKeys,List.length_map]

theorem basis_fact {qs : List Key} {e : Entry} {r : Clause Nat}
    (active : e ∈ ProductAlphabet.entries qs) (hr : r ∈ formula e) :
    ((e,r),some true) ∈ initial qs (basis qs) := by
  apply List.mem_append_right
  show ((e,r),some true) ∈ (basis qs).map _
  exact List.mem_map_of_mem (mem_basis.mpr ⟨active,hr⟩)

theorem basis_certified (qs : List Key) : Certified (mark (basis qs)) := by
  intro q b found
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp (show (q,some b) ∈ (basis qs).map _ from found)
  have first : k = q := congrArg Prod.fst eq
  have bit : true = b := Option.some.inj (congrArg Prod.snd eq)
  subst k
  subst b
  refine ⟨fun _ ⟨a,good,bad⟩ => ?_,fun _ => rfl⟩
  exact Bool.false_ne_true (bad.symm.trans ((CNF.eval_eq_true_iff ..).mp good q.2 (mem_basis.mp hk).2))

theorem initial_certified {qs : List Key} (ok : Certified (solveKeys qs)) :
    Certified (initial qs (basis qs)) := by
  intro q b found
  exact (List.mem_append.mp found).elim (ok q b) (basis_certified qs q b)

theorem enrich_certified {qs : List Key} (ok : Certified (solveKeys qs)) : Certified (enrich qs) :=
  ProductResolution.addFacts_certified (initial_certified ok)

/-- The positive initial facts of an active component describe its full local
    model relation once its original rows are included. -/
theorem initial_models {qs : List Key} (ok : Certified (solveKeys qs)) {e : Entry}
    (active : e ∈ ProductAlphabet.entries qs) (a : Nat → Bool) :
    (∀ r : Clause Nat, ((e,r),some true) ∈ initial qs (basis qs) → r.eval a = true) ↔
      (formula e).eval a = true := by
  constructor
  · intro facts
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => facts r (basis_fact active hr))
  · intro model r present
    apply Bool.eq_true_of_not_eq_false
    intro bad
    exact ((initial_certified ok (e,r) true present).mp rfl) ⟨a,model,bad⟩

theorem extend_mono {qs rs : List Key} (sub : qs ⊆ rs) :
    ProductAlphabet.extend qs ⊆ ProductAlphabet.extend rs := by
  intro q hq
  rcases List.mem_append.mp (List.mem_dedup.mp hq) with wide | normal
  · have hit := List.mem_filter.mp wide
    exact List.mem_dedup.mpr (List.mem_append_left _ (List.mem_filter.mpr ⟨sub hit.1,hit.2⟩))
  · obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp normal
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (show q ∈ (ConsequenceClosure.shortWords (ProductAlphabet.alphabet qs e) 4).map _ from hit)
    obtain ⟨present,hp,eq⟩ := ProductAlphabet.mem_entries.mp he
    obtain ⟨width,scope⟩ := ConsequenceClosure.mem_shortWords.mp hr
    apply ProductAlphabet.in_extend (ProductAlphabet.mem_entries.mpr ⟨present,sub hp,eq⟩) width
    intro l hl
    obtain ⟨k,hk,same,test⟩ := ProductAlphabet.mem_alphabet.mp (scope hl)
    exact ProductAlphabet.mem_alphabet.mpr ⟨k,sub hk,same,test⟩

theorem closure_evidence_mono {u : List Key} {t s : Table} (sub : t ⊆ s) :
    ProductResolution.closure u t ⊆ ProductResolution.closure u s := by
  intro q used
  apply ProductAlphabet.closure_iff_derives.mpr
  have proof := ProductAlphabet.closure_iff_derives.mp used
  clear used
  induction proof with
  | initial h =>
    obtain ⟨live,passed⟩ := List.mem_filter.mp h
    obtain ⟨rec,fromTable,yes⟩ := List.any_eq_true.mp passed
    exact ProductAlphabet.Derives.initial
      (List.mem_filter.mpr ⟨live,List.any_eq_true.mpr ⟨rec,sub fromTable,yes⟩⟩)
  | weaken h rule _ ih => exact ProductAlphabet.Derives.weaken h rule ih
  | resolve live pivot first last _ _ ih₀ ih₁ => exact ProductAlphabet.Derives.resolve live pivot first last ih₀ ih₁

theorem keeps_old (qs : List Key) : ProductAlphabet.enrich qs ⊆ enrich qs := by
  intro rec found
  rcases List.mem_append.mp found with direct | learned
  · exact List.mem_append_left _ (List.mem_append_left _ direct)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp learned
    apply ProductResolution.new_fact
    exact closure_evidence_mono (fun _ h => List.mem_append_left _ h)
      (ProductAlphabet.closure_enlarge (extend_mono (fun _ h => List.mem_append_left _ h)) _ hq)

theorem basis_in_seed {qs : List Key} {q : Key} (h : q ∈ basis qs) :
    q ∈ ProductResolution.seed (ProductAlphabet.extend (qs ++ basis qs)) (initial qs (basis qs)) := by
  apply List.mem_filter.mpr
  constructor
  · exact ProductAlphabet.contains_old _ (ProductResolution.in_candidates (List.mem_append_right _ h))
  · rcases q with ⟨e,r⟩
    have use := mem_basis.mp h
    exact List.any_eq_true.mpr ⟨_,basis_fact use.1 use.2,by
      simp [ProductPlan.coversYes,(ProductPlan.subsetCheck_exact _ _).mpr (fun _ h => h)]⟩

theorem supplied_clause_learned {qs : List Key} {q : Key} (h : q ∈ basis qs) :
    q ∈ ProductResolution.closure (ProductAlphabet.extend (qs ++ basis qs)) (initial qs (basis qs)) :=
  ProductResolution.closure_contains_seed _ _ (basis_in_seed h)

end CanonicalResidual.ProjectionWidth.ProductSeeds

#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.basis_certified
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.initial_models
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.keeps_old
#print axioms CanonicalResidual.ProjectionWidth.ProductSeeds.supplied_clause_learned
