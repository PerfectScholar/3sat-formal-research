import ResidualProbeSharedSeedPairCoverEliminateTernaryStabilizer

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

def fixed (x : Nat) (b : Bool) : AffineEquation Nat := ⟨[x],b⟩

def request (eqs : XORSAT.System) (vs : List Nat) (p : Nat × Nat) : XORSAT.System :=
  eqs ++ ((vs.take p.2).map (fun x => fixed x false) ++ [fixed p.1 true])

def anchors (ts : Network) : List Nat :=
  let eqs := system ts
  let vs := names ts
  (vs.zipIdx.filter (fun p => XORSAT.solve (request eqs vs p))).map Prod.fst

def reduce (ts : Network) : Network :=
  let fixed := anchors ts
  ts.map (Polarity.foldTable (fixed,[]))

private def Good (ts : Network) (picked : List Nat) : Prop :=
  ∀ t ∈ ts,read picked t = 0

private theorem good_energy (ts : Network) (picked : List Nat) :
    Good ts picked ↔ energy ts picked ≤ 0 := by
  rw [Nat.le_zero]
  simp only [Good,energy,List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]

private theorem fixed_exact (x : Nat) (b : Bool) (a : Nat → Bool) :
    (fixed x b).Holds a ↔ a x = b := by
  simp [fixed,AffineEquation.Holds]

theorem request_exact {eqs : XORSAT.System} {vs : List Nat} {p : Nat × Nat} :
    XORSAT.solve (request eqs vs p) = true ↔
      ∃ m : Nat → Bool,eqs.Holds m ∧ (∀ x ∈ vs.take p.2,m x = false) ∧ m p.1 = true := by
  rw [XORSAT.solve_eq_true_iff]
  simp only [XORSAT.Satisfiable,request,AffineSystem.Holds,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_singleton,fixed_exact]

private theorem normalize_prefix {ts : Network} (small : Polarity.Bounded ts)
    (i : Nat) {a : Nat → Bool} (model : Good ts ((names ts).filter a)) :
    ∃ b : Nat → Bool,Good ts ((names ts).filter b) ∧
      ∀ j (hj : j < (names ts).length), j < i →
        XORSAT.solve (request (system ts) (names ts) ((names ts)[j],j)) = true →
        b (names ts)[j] = false := by
  induction i with
  | zero => exact ⟨a,model,fun _ _ no => False.elim (Nat.not_lt_zero _ no)⟩
  | succ i ih =>
    obtain ⟨b,live,earlier⟩ := ih
    by_cases candidate : ∃ hi : i < (names ts).length,
        XORSAT.solve (request (system ts) (names ts) ((names ts)[i],i)) = true ∧ b (names ts)[i] = true
    · obtain ⟨hi,ready,on⟩ := candidate
      obtain ⟨m,stabilizes,previous,switch⟩ := request_exact.mp ready
      refine ⟨translated m b,(translation_exact small stabilizes b).mp live,?_⟩
      intro j hj jle registered
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jle) with smaller | rfl
      · have included : (names ts)[j] ∈ (names ts).take i :=
          List.mem_take_iff_getElem.mpr ⟨j,Nat.lt_min.mpr ⟨smaller,hj⟩,rfl⟩
        simp [translated,previous _ included,earlier j hj smaller registered]
      · simp [translated,switch,on]
    · refine ⟨b,live,?_⟩
      intro j hj jle registered
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jle) with smaller | rfl
      · exact earlier j hj smaller registered
      · cases h : b (names ts)[j] with
        | false => rfl
        | true => exact (candidate ⟨hj,registered,h⟩).elim

private theorem normalized {ts : Network} (small : Polarity.Bounded ts)
    (asgn : List Nat) (sat : Good ts asgn) :
    ∃ b : Nat → Bool,Good ts ((names ts).filter b) ∧ ∀ v ∈ anchors ts,b v = false := by
  have copied : Good ts ((names ts).filter asgn.contains) := by
    intro t ht
    have same : project t.1 ((names ts).filter asgn.contains) = project t.1 asgn :=
      project_congr fun x hx => by simp [mem_names.mpr ⟨t,ht,hx⟩]
    simpa only [read,same] using sat t ht
  obtain ⟨b,live,all⟩ := normalize_prefix small (names ts).length copied
  refine ⟨b,live,?_⟩
  intro v hv
  obtain ⟨⟨x,i⟩,used,rfl⟩ := List.mem_map.mp hv
  obtain ⟨indexed,pivot⟩ := List.mem_filter.mp used
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp indexed)
  subst x
  exact all i hi hi pivot

private theorem folded (ts : Network) (small : Polarity.Bounded ts) (picked : List Nat) :
    Good (reduce ts) picked ↔ Good ts (Polarity.patch (anchors ts,[]) picked) := by
  have local_ (t : Table) (ht : t ∈ ts) :
      read picked (Polarity.foldTable (anchors ts,[]) t) =
        read (Polarity.patch (anchors ts,[]) picked) t := by
    have size : (Polarity.trim (anchors ts,[]) t.1).length ≤ t.1.length := List.length_filter_le ..
    rw [Polarity.foldTable,tableOf_read (size.trans (small t ht))]
    unfold read
    congr 1
    apply project_congr
    intro x hx
    simp [Polarity.patch,Polarity.trim,project,hx,and_left_comm]
  constructor
  · intro model t ht
    rw [← local_ t ht]
    exact model _ (List.mem_map_of_mem ht)
  · intro model t ht
    obtain ⟨orig,member,rfl⟩ := List.mem_map.mp ht
    rw [local_ orig member]
    exact model orig member

theorem reduce_exact {ts : Network} (small : Polarity.Bounded ts) :
    Within 0 (reduce ts) ↔ Within 0 ts := by
  constructor
  · rintro ⟨picked,model⟩
    exact ⟨_,(good_energy ..).mp ((folded ts small picked).mp ((good_energy ..).mpr model))⟩
  · rintro ⟨asgn,model⟩
    obtain ⟨b,live,off⟩ := normalized small asgn ((good_energy ..).mpr model)
    let picked := (names ts).filter b
    have same (t : Table) :
        project t.1 (Polarity.patch (anchors ts,[]) picked) = project t.1 picked := by
      apply project_congr
      intro x hx
      by_cases h : x ∈ anchors ts
      · simp [Polarity.patch,picked,h,off x h]
      · simp [Polarity.patch,h]
    refine ⟨picked,(good_energy ..).mp ((folded ts small picked).mpr ?_)⟩
    intro t ht
    simpa only [read,same] using live t ht

theorem reduce_bounded {ts : Network} (small : Polarity.Bounded ts) :
    Polarity.Bounded (reduce ts) := by
  intro t ht
  obtain ⟨orig,member,rfl⟩ := List.mem_map.mp ht
  exact (List.length_filter_le ..).trans (small orig member)

#print axioms request_exact
#print axioms reduce_exact
#print axioms reduce_bounded

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Stabilizer
