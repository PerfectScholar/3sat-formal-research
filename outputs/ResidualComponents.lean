import ResidualTailCoverage

/-! Exact splitting of CNF incidence components and local coverage budgets. -/
namespace CanonicalResidual.Components

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Separator
open scoped BigOperators

def blocks (f : Key) : Finset (Finset Nat) :=
  (vars f).image (component f ∅)

def part (f : Key) (names : Finset Nat) : Key := touched f names

theorem component_within {f : Key} {v : Nat} (live : v ∈ vars f) :
    component f ∅ v ⊆ vars f := by
  apply component_least (f := f) (fence := ∅) (inside := vars f) ?_ live
  intro x seen
  obtain ⟨row,uses,s,literal⟩ := mem_vars.mp seen
  exact Finset.mem_union_left _ (mem_vars.mpr ⟨row,(mem_touched.mp uses).1,s,literal⟩)

theorem closed_at {f : Key} {v : Nat} (live : v ∈ vars f) :
    IsBoundary f ∅ (component f ∅ v) :=
  component_closed (Finset.mem_sdiff.mpr ⟨live,by simp⟩)

private theorem closed_complement {f : Key} {S : Finset Nat} (closed : IsBoundary f ∅ S) :
    IsBoundary f ∅ (vars f \ S) := by
  intro v seen
  obtain ⟨r,used,s,lit⟩ := mem_vars.mp seen
  obtain ⟨original,p,hp,pOutside⟩ := mem_touched.mp used
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vars.mpr ⟨r,original,s,lit⟩,?_⟩)
  intro inside
  exact (Finset.mem_sdiff.mp pOutside).2
    (extend_inside closed original lit hp inside (by simp))

theorem component_eq {f : Key} {v w x : Nat} (vLive : v ∈ vars f) (wLive : w ∈ vars f)
    (xSeen : x ∈ component f ∅ v) (xOther : x ∈ component f ∅ w) :
    component f ∅ v = component f ∅ w := by
  have enter {a b y : Nat} (alive : a ∈ vars f) (blive : b ∈ vars f)
      (inA : y ∈ component f ∅ a) (inB : y ∈ component f ∅ b) : a ∈ component f ∅ b := by
    by_contra outside
    have complement := component_least (closed_complement (closed_at blive))
      (Finset.mem_sdiff.mpr ⟨alive,outside⟩)
    exact (Finset.mem_sdiff.mp (complement inA)).2 inB
  exact Finset.Subset.antisymm
    (component_least (closed_at wLive) (enter vLive wLive xSeen xOther))
    (component_least (closed_at vLive) (enter wLive vLive xOther xSeen))

theorem block_closed {f : Key} {S : Finset Nat} (listed : S ∈ blocks f) :
    IsBoundary f ∅ S := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp listed
  exact closed_at hv

theorem block_within {f : Key} {S : Finset Nat} (listed : S ∈ blocks f) : S ⊆ vars f := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp listed
  exact component_within hv

theorem block_nonempty {f : Key} {S : Finset Nat} (listed : S ∈ blocks f) : S.Nonempty := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp listed
  exact ⟨v,component_seed f ∅ v⟩

theorem vars_part {f : Key} {S : Finset Nat} (listed : S ∈ blocks f) :
    vars (part f S) = S := by
  apply Finset.Subset.antisymm
  · intro v hv
    simpa using block_closed listed hv
  · intro v hv
    obtain ⟨r,original,s,lit⟩ := mem_vars.mp (block_within listed hv)
    exact mem_vars.mpr ⟨r,mem_touched.mpr ⟨original,(v,s),lit,hv⟩,s,lit⟩

theorem blocks_disjoint (f : Key) : ((blocks f : Finset (Finset Nat)) : Set (Finset Nat)).PairwiseDisjoint id := by
  intro L left R right apart
  apply Finset.disjoint_left.mpr
  intro v inL inR
  obtain ⟨x,xLive,rfl⟩ := Finset.mem_image.mp left
  obtain ⟨y,yLive,rfl⟩ := Finset.mem_image.mp right
  exact apart (component_eq xLive yLive inL inR)

theorem blocks_union (f : Key) : (blocks f).biUnion id = vars f := by
  ext v
  constructor
  · intro hv
    obtain ⟨S,hs,named⟩ := Finset.mem_biUnion.mp hv
    exact block_within hs named
  · intro hv
    exact Finset.mem_biUnion.mpr ⟨component f ∅ v,
      Finset.mem_image.mpr ⟨v,hv,rfl⟩, component_seed f ∅ v⟩

theorem blocks_card (f : Key) : (∑ S ∈ blocks f, S.card) = (vars f).card := by
  calc
    _ = ((blocks f).biUnion id).card := by
      simpa only [id_eq] using (Finset.card_biUnion (blocks_disjoint f)).symm
    _ = _ := congrArg Finset.card (blocks_union f)

theorem sat_iff (f : Key) :
    Sat f ↔ (∅ : Row) ∉ f ∧ ∀ S ∈ blocks f, Sat (part f S) := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨?_,fun S _ => ⟨a,fun r hr => model r (mem_touched.mp hr).1⟩⟩
    intro bad
    obtain ⟨l,absurd,_⟩ := model _ bad
    exact Finset.notMem_empty l absurd
  · rintro ⟨nonempty,all⟩
    classical
    let witness (S : Finset Nat) : Nat → Bool :=
      if h : S ∈ blocks f then Classical.choose (all S h) else fun _ => false
    let combine (v : Nat) : Bool :=
      if v ∈ vars f then witness (component f ∅ v) v else false
    refine ⟨combine,?_⟩
    intro r hr
    have lits : r.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => nonempty (eq ▸ hr))
    obtain ⟨p,hp⟩ := lits
    have live := mem_vars.mpr ⟨r,hr,p.2,hp⟩
    have listed : component f ∅ p.1 ∈ blocks f := Finset.mem_image.mpr ⟨p.1,live,rfl⟩
    have partRow : r ∈ part f (component f ∅ p.1) :=
      mem_touched.mpr ⟨hr,p,hp,component_seed f ∅ p.1⟩
    obtain ⟨q,hq,value⟩ := (Classical.choose_spec (all _ listed)) r partRow
    have qLive := mem_vars.mpr ⟨r,hr,q.2,hq⟩
    have qInside := extend_inside (closed_at live) hr hp hq (component_seed f ∅ p.1) (by simp)
    have same := component_eq qLive live (component_seed f ∅ q.1) qInside
    refine ⟨q,hq,?_⟩
    rw [show combine q.1 = witness (component f ∅ p.1) q.1 by simp [combine,qLive,same]]
    simpa [witness,listed] using value

def solve (cap : Nat) (f : Key) : Bool :=
  decide ((∅ : Row) ∉ f ∧ ∀ S ∈ blocks f, TailCoverage.solveKey cap (part f S) = true)

theorem solve_correct (cap : Nat) (f : Key) : solve cap f = true ↔ Sat f := by
  simp only [solve,decide_eq_true_eq,TailCoverage.solveKey_correct]
  exact (sat_iff f).symm

def decideWithComponents (cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) && solve cap (encode (Obligation.preprocess rows))

theorem decideWithComponents_correct (cap : Nat) (rows : CNF Nat) :
    decideWithComponents cap rows = true ↔ rows ∈ ThreeSAT := by
  change (rows.all _ && _) = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,solve_correct,
    sat_encode,Obligation.preprocess_sat]

def scheduled (f : Key) : Nat :=
  ∑ p ∈ TailCoverage.pairs f,
    if (TailCoverage.missing f p).card ≤ TailCoverage.cap f
    then (TailCoverage.missing f p).powerset.card else 0

theorem schedule_by_block (f : Key) :
    (∑ S ∈ blocks f, scheduled (part f S)) ≤ ∑ S ∈ blocks f, S.card^2 * (S.card+1) := by
  apply Finset.sum_le_sum
  intro S listed
  exact (TailCoverage.schedule_budget (part f S)).trans (by rw [vars_part listed])

theorem schedule_width (f : Key) (width : Nat) (bounded : ∀ S ∈ blocks f, S.card ≤ width) :
    (∑ S ∈ blocks f, scheduled (part f S)) ≤ (vars f).card * (width * (width+1)) := by
  calc
    _ ≤ ∑ S ∈ blocks f, S.card^2 * (S.card+1) := schedule_by_block f
    _ ≤ ∑ S ∈ blocks f, S.card * (width * (width+1)) := by
      apply Finset.sum_le_sum
      intro S listed
      rw [pow_two,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (bounded S listed) (Nat.succ_le_succ (bounded S listed)))
    _ = _ := by rw [← Finset.sum_mul,blocks_card]

theorem schedule_global (f : Key) :
    (∑ S ∈ blocks f, scheduled (part f S)) ≤ (vars f).card^2 * ((vars f).card+1) := by
  simpa only [pow_two,Nat.mul_assoc] using schedule_width f (vars f).card
    (fun _ listed => Finset.card_le_card (block_within listed))

end CanonicalResidual.Components

#print axioms CanonicalResidual.Components.sat_iff
#print axioms CanonicalResidual.Components.decideWithComponents_correct
#print axioms CanonicalResidual.Components.schedule_width
