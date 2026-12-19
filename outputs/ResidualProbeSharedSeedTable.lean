import ResidualProbeSharedSeedConsequences
import Mathlib.Data.Nat.Choose.Bounds

/-! Compile one bounded support table for all signed queries, by union of their premise supports. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences

open Cslib.Logic.PL

abbrev Support := Finset Lit
abbrev Fact := Lit × Support
abbrev Table := Finset Fact
abbrev Rule := Lit × Clause Nat

def body (r : Clause Nat) (l : Lit) : Clause Nat := (r.filter (· ≠ l)).map opposite

def rules (f : CNF Nat) : Finset Rule := (f.flatMap fun r => r.map fun l => (l,body r l)).toFinset

theorem rules_iff {f : CNF Nat} {l : Lit} {bs : Clause Nat} :
    (l,bs) ∈ rules f ↔ ∃ r ∈ f,l ∈ r ∧ body r l = bs := by
  simp only [rules,List.mem_toFinset,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,hr,p,hp,rfl,rfl⟩
    exact ⟨r,hr,hp,rfl⟩
  · rintro ⟨r,hr,hl,rfl⟩
    exact ⟨r,hr,l,hl,rfl,rfl⟩

theorem body_iff {r : Clause Nat} {l q : Lit} :
    q ∈ body r l ↔ opposite q ∈ r ∧ opposite q ≠ l := by
  simp only [body,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨hx,different⟩,rfl⟩
    simpa using And.intro hx different
  · intro h
    exact ⟨opposite q,h,opposite_opposite q⟩

def bucket (facts : Table) (l : Lit) : Finset Support :=
  (facts.filter fun entry => entry.1 = l).image Prod.snd

theorem bucket_iff {facts : Table} {l : Lit} {s : Support} : s ∈ bucket facts l ↔ (l,s) ∈ facts := by
  constructor
  · intro h
    obtain ⟨⟨x,t⟩,found,equal⟩ := Finset.mem_image.mp h
    obtain ⟨used,same⟩ := Finset.mem_filter.mp found
    change x = l at same
    change t = s at equal
    subst x; subst t
    exact used
  · intro used
    exact Finset.mem_image.mpr ⟨(l,s),Finset.mem_filter.mpr ⟨used,rfl⟩,rfl⟩

def combine (cap : Nat) (facts : Table) : Clause Nat → Finset Support
  | [] => {∅}
  | l :: tail =>
    (((bucket facts l) ×ˢ (combine cap facts tail)).image fun p => p.1 ∪ p.2).filter (fun s => s.card ≤ cap)

theorem combine_sound {cap : Nat} {facts : Table} {bs : Clause Nat} {s : Support}
    (built : s ∈ combine cap facts bs) : ∀ l ∈ bs, ∃ t ⊆ s,(l,t) ∈ facts := by
  induction bs generalizing s with
  | nil => simp
  | cons l rest ih =>
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp built).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    intro q hq
    rcases List.mem_cons.mp hq with rfl | inTail
    · exact ⟨a,Finset.subset_union_left,bucket_iff.mp ha⟩
    · obtain ⟨s,hs,found⟩ := ih hb q inTail
      exact ⟨s,hs.trans Finset.subset_union_right,found⟩

theorem combine_complete {cap : Nat} {facts : Table} (bs : Clause Nat) {p : Support} (small : p.card ≤ cap)
    (ready : ∀ l ∈ bs, ∃ s ⊆ p,(l,s) ∈ facts) : ∃ s ∈ combine cap facts bs,s ⊆ p := by
  induction bs with
  | nil => exact ⟨∅,by simp [combine],Finset.empty_subset _⟩
  | cons l rest ih =>
    obtain ⟨a,ha,used⟩ := ready l (by simp)
    obtain ⟨b,hb,sub⟩ := ih (fun q hq => ready q (List.mem_cons_of_mem _ hq))
    have unionSub := Finset.union_subset ha sub
    have found : a ∪ b ∈ (((bucket facts l) ×ˢ (combine cap facts rest)).image fun p => p.1 ∪ p.2) :=
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨bucket_iff.mpr used,hb⟩,rfl⟩
    exact ⟨a ∪ b,Finset.mem_filter.mpr ⟨found,(Finset.card_le_card unionSub).trans small⟩,unionSub⟩

def domain (cap : Nat) (vocab : Support) : Table :=
  vocab ×ˢ (Finset.range (cap+1)).biUnion vocab.powersetCard

theorem domain_iff {cap : Nat} {vocab : Support} {l : Lit} {s : Support} :
    (l,s) ∈ domain cap vocab ↔ l ∈ vocab ∧ s ⊆ vocab ∧ s.card ≤ cap := by
  simp only [domain,Finset.mem_product,Finset.mem_biUnion,Finset.mem_range,Finset.mem_powersetCard]
  constructor
  · rintro ⟨hl,k,hk,sub,rfl⟩
    exact ⟨hl,sub,by omega⟩
  · rintro ⟨hl,sub,small⟩
    exact ⟨hl,s.card,by omega,sub,rfl⟩

def capLabels (cap n : Nat) : Nat := (cap+1)*(n+1)^cap

def capacity (cap n : Nat) : Nat := n * capLabels cap n

theorem label_capacity (cap : Nat) (vocab : Support) :
    ((Finset.range (cap+1)).biUnion vocab.powersetCard).card ≤ capLabels cap vocab.card := by
  unfold capLabels
  have bound (i : Nat) (hi : i ∈ Finset.range (cap+1)) :
      (vocab.powersetCard i).card ≤ (vocab.card+1)^cap := by
    rw [Finset.card_powersetCard]
    have exponent : i ≤ cap := by have := Finset.mem_range.mp hi; omega
    exact (Nat.choose_le_sub_pow _ _).trans
      ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (Nat.pow_le_pow_right (by omega) exponent))
  simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul _ _ _ bound

theorem domain_capacity (cap : Nat) (vocab : Support) : (domain cap vocab).card ≤ capacity cap vocab.card := by
  rw [domain,Finset.card_product]
  exact Nat.mul_le_mul_left _ (label_capacity cap vocab)

def fits (cap : Nat) (vocab : Support) (entry : Fact) : Prop :=
  entry.1 ∈ vocab ∧ entry.2 ⊆ vocab ∧ entry.2.card ≤ cap

instance (cap : Nat) (vocab : Support) : DecidablePred (fits cap vocab) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def start (cap : Nat) (vocab : Support) : Table := (vocab.image fun l => (l,{l})).filter (fits cap vocab)

def advance (cap : Nat) (vocab : Support) (pool : Finset Rule) (facts : Table) : Table :=
  facts ∪ (pool.biUnion fun rule => (combine cap facts rule.2).image fun s => (rule.1,s)).filter (fits cap vocab)

theorem start_inside (cap : Nat) (vocab : Support) : start cap vocab ⊆ domain cap vocab :=
  fun _ used => domain_iff.mpr (Finset.mem_filter.mp used).2

theorem advance_inside {cap : Nat} {vocab : Support} {pool : Finset Rule} {facts : Table}
    (bounded : facts ⊆ domain cap vocab) : advance cap vocab pool facts ⊆ domain cap vocab := by
  intro p hp
  rcases Finset.mem_union.mp hp with prior | next
  · exact bounded prior
  · exact domain_iff.mpr (Finset.mem_filter.mp next).2

private theorem iterate_inside {α : Type} (step : Finset α → Finset α) (domain : Finset α)
    (closed : ∀ s ⊆ domain, step s ⊆ domain) {s : Finset α} (inside : s ⊆ domain) (fuel : Nat) :
    step^[fuel] s ⊆ domain := by
  induction fuel with
  | zero => exact inside
  | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih

private theorem iterate_stable {α : Type} (step : Finset α → Finset α) (domain : Finset α)
    (closed : ∀ s ⊆ domain, step s ⊆ domain) (accum : ∀ s, s ⊆ step s) {s : Finset α} (inside : s ⊆ domain)
    (fuel : Nat) (enough : domain.card ≤ s.card+fuel) : step (step^[fuel] s) = step^[fuel] s := by
  induction fuel generalizing s with
  | zero =>
    have limit := Finset.card_le_card (closed s inside)
    exact (Finset.eq_of_subset_of_card_le (accum s) (by omega)).symm
  | succ k ih =>
    by_cases halted : step s = s
    · simpa only [Function.iterate_fixed halted] using halted
    · have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨accum s,Ne.symm halted⟩)
      rw [Function.iterate_succ_apply]
      exact ih (closed _ inside) (by omega)

def sweep (step : Table → Table) : Nat → Table → Table
  | 0,s => s
  | k+1,s => let next := step s; if next = s then s else sweep step k next

theorem sweep_iterate (step : Table → Table) (fuel : Nat) (facts : Table) :
    sweep step fuel facts = step^[fuel] facts := by
  induction fuel generalizing facts with
  | zero => rfl
  | succ k ih =>
    by_cases stopped : step facts = facts
    · simp [sweep,stopped,Function.iterate_fixed stopped]
    · rw [sweep,ite_eq_right stopped,ih,Function.iterate_succ_apply]

def compile (cap : Nat) (vocab : Support) (f : CNF Nat) : Table :=
  sweep (advance cap vocab (rules f)) (capacity cap vocab.card) (start cap vocab)

theorem compile_inside (cap : Nat) (vocab : Support) (f : CNF Nat) : compile cap vocab f ⊆ domain cap vocab := by
  rw [compile,sweep_iterate]
  exact iterate_inside _ _ (fun _ h => advance_inside h) (start_inside ..) _

theorem compile_fixed (cap : Nat) (vocab : Support) (f : CNF Nat) :
    advance cap vocab (rules f) (compile cap vocab f) = compile cap vocab f := by
  rw [compile,sweep_iterate]
  apply iterate_stable _ _ (fun _ h => advance_inside h) (fun s => Finset.subset_union_left) (start_inside ..)
  exact (domain_capacity ..).trans (Nat.le_add_left _ _)

theorem start_in_compile (cap : Nat) (vocab : Support) (f : CNF Nat) : start cap vocab ⊆ compile cap vocab f := by
  unfold compile
  rw [sweep_iterate]
  generalize capacity cap vocab.card = fuel
  induction fuel with
  | zero => exact Finset.Subset.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans Finset.subset_union_left

theorem Derives.mono {f : CNF Nat} {p q : Clause Nat} {l : Lit} (proof : Derives f p l) (sub : p ⊆ q) :
    Derives f q l := by
  induction proof with
  | pin used => exact .pin (sub used)
  | row hr hl _ ih => exact .row hr hl ih

private theorem start_sound {f : CNF Nat} {cap : Nat} {vocab : Support} {l : Lit} {s : Support}
    (used : (l,s) ∈ start cap vocab) : Derives f s.toList l := by
  obtain ⟨p,_,equal⟩ := Finset.mem_image.mp (Finset.mem_filter.mp used).1
  change ((p,{p}) : Fact) = (l,s) at equal
  cases equal
  exact .pin (by simp)

private theorem advance_sound {f : CNF Nat} {cap : Nat} {vocab : Support} {facts : Table}
    (known : ∀ l s,(l,s) ∈ facts → Derives f s.toList l) {l : Lit} {s : Support}
    (used : (l,s) ∈ advance cap vocab (rules f) facts) : Derives f s.toList l := by
  rcases Finset.mem_union.mp used with prior | added
  · exact known l s prior
  · obtain ⟨⟨out,bs⟩,rowRule,computed⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp added).1
    obtain ⟨t,ht,equal⟩ := Finset.mem_image.mp computed
    change (out,t) = (l,s) at equal
    cases equal
    obtain ⟨r,hr,hl,rfl⟩ := rules_iff.mp rowRule
    apply Derives.row hr hl
    intro q hq apart
    have premise : opposite q ∈ body r l := body_iff.mpr (by simpa using And.intro hq apart)
    obtain ⟨label,sub,prem⟩ := combine_sound ht _ premise
    exact (known _ _ prem).mono (fun _ h => Finset.mem_toList.mpr (sub (Finset.mem_toList.mp h)))

theorem compile_sound {f : CNF Nat} {cap : Nat} {vocab : Support} {l : Lit} {s : Support}
    (used : (l,s) ∈ compile cap vocab f) : Derives f s.toList l := by
  unfold compile at used
  rw [sweep_iterate] at used
  generalize capacity cap vocab.card = fuel at used
  induction fuel generalizing l s with
  | zero => exact start_sound used
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at used
    exact advance_sound (fun _ _ h => ih h) used

theorem compile_complete {f : CNF Nat} {pins : Clause Nat} {cap : Nat} {vocab : Support} {l : Lit}
    (source : ∀ r ∈ f,∀ x ∈ r,x ∈ vocab) (placed : pins.toFinset ⊆ vocab) (small : pins.toFinset.card ≤ cap)
    (derived : Derives f pins l) : ∃ s ⊆ pins.toFinset,(l,s) ∈ compile cap vocab f := by
  induction derived with
  | @pin x used =>
    have h := List.mem_toFinset.mpr used
    have sub : ({x} : Support) ⊆ pins.toFinset := Finset.singleton_subset_iff.mpr h
    refine ⟨{x},sub,start_in_compile cap vocab f (Finset.mem_filter.mpr ?_)⟩
    exact ⟨Finset.mem_image.mpr ⟨x,placed h,rfl⟩,
      placed h,sub.trans placed,(Finset.card_le_card sub).trans small⟩
  | @row r out hr hl _ ih =>
    have ready (q : Lit) (used : q ∈ body r out) : ∃ s ⊆ pins.toFinset,(q,s) ∈ compile cap vocab f := by
      obtain ⟨inRow,apart⟩ := body_iff.mp used
      simpa only [opposite_opposite] using ih _ inRow apart
    obtain ⟨s,found,sub⟩ := combine_complete (body r out) small ready
    have valid : (out,body r out) ∈ rules f := rules_iff.mpr ⟨r,hr,hl,rfl⟩
    refine ⟨s,sub,?_⟩
    rw [← compile_fixed cap vocab f]
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_,source r hr out hl,sub.trans placed,(Finset.card_le_card sub).trans small⟩)
    exact Finset.mem_biUnion.mpr ⟨(out,body r out),valid,Finset.mem_image.mpr ⟨s,found,rfl⟩⟩

def inspect (empty : Bool) (facts : Table) (pins : Clause Nat) : Bool :=
  empty || decide (∃ s ∈ facts,s.2 ⊆ pins.toFinset ∧ ∃ t ∈ facts,t.1 = opposite s.1 ∧ t.2 ⊆ pins.toFinset)

theorem inspect_exact {f : CNF Nat} {cap : Nat} {vocab : Support} {pins : Clause Nat}
    (unique : ∀ r ∈ f,r.Nodup) (distinct : (pins.map Prod.fst).Nodup)
    (source : ∀ r ∈ f,∀ x ∈ r,x ∈ vocab) (placed : pins.toFinset ⊆ vocab) (small : pins.toFinset.card ≤ cap) :
    inspect (Probe.emptyRow f) (compile cap vocab f) pins = Probe.scan 0 (f.restrictList pins) := by
  rw [Bool.eq_iff_iff,scan_iff_clash unique distinct]
  simp only [inspect,Bool.or_eq_true,Probe.emptyRow_iff,decide_eq_true_eq,Clash]
  apply or_congr_right
  constructor
  · rintro ⟨⟨l,s⟩,one,hs,⟨x,t⟩,two,rfl,ht⟩
    have weaken {x : Lit} {q : Support} (bound : q ⊆ pins.toFinset) (derived : Derives f q.toList x) :
        Derives f pins x := derived.mono (fun _ h => List.mem_toFinset.mp (bound (Finset.mem_toList.mp h)))
    exact ⟨l,weaken hs (compile_sound one),weaken ht (compile_sound two)⟩
  · rintro ⟨l,left,right⟩
    obtain ⟨s,hs,found⟩ := compile_complete source placed small left
    obtain ⟨t,ht,other⟩ := compile_complete source placed small right
    exact ⟨(l,s),found,hs,(opposite l,t),other,rfl,ht⟩

def conflicts (cap : Nat) (facts : Table) : Finset Support :=
  (facts.biUnion fun p => (bucket facts (opposite p.1)).image (p.2 ∪ ·)).filter (fun s => s.card ≤ cap)

theorem conflicts_iff {cap : Nat} {facts : Table} {s : Support} :
    s ∈ conflicts cap facts ↔ s.card ≤ cap ∧ ∃ l a b,(l,a) ∈ facts ∧ (opposite l,b) ∈ facts ∧ a ∪ b = s := by
  constructor
  · intro h
    obtain ⟨found,small⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨l,a⟩,active,joined⟩ := Finset.mem_biUnion.mp found
    obtain ⟨b,inBucket,same⟩ := Finset.mem_image.mp joined
    exact ⟨small,l,a,b,active,bucket_iff.mp inBucket,same⟩
  · rintro ⟨small,l,a,b,active,other,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨(l,a),active,Finset.mem_image.mpr ⟨b,bucket_iff.mpr other,rfl⟩⟩,small⟩

def decided (empty : Bool) (bad : Finset Support) (pins : Clause Nat) : Bool :=
  empty || decide (∃ s ∈ bad,s ⊆ pins.toFinset)

theorem decided_eq_inspect {cap : Nat} {empty : Bool} {facts : Table} {pins : Clause Nat}
    (small : pins.toFinset.card ≤ cap) :
    decided empty (conflicts cap facts) pins = inspect empty facts pins := by
  rw [Bool.eq_iff_iff]
  simp only [decided,inspect,Bool.or_eq_true,decide_eq_true_eq]
  apply or_congr_right
  constructor
  · rintro ⟨s,bad,sub⟩
    obtain ⟨_,l,a,b,one,two,rfl⟩ := conflicts_iff.mp bad
    exact ⟨(l,a),one,Finset.subset_union_left.trans sub,(opposite l,b),two,rfl,Finset.subset_union_right.trans sub⟩
  · rintro ⟨⟨l,a⟩,one,ha,⟨other,b⟩,two,equal,hb⟩
    change other = opposite l at equal
    subst other
    have sub := Finset.union_subset ha hb
    exact ⟨a ∪ b,conflicts_iff.mpr ⟨(Finset.card_le_card sub).trans small,l,a,b,one,two,rfl⟩,sub⟩

def vocabulary (f paths : CNF Nat) : Support := (f.flatten ++ paths.flatten).toFinset

theorem vocabulary_source (f paths : CNF Nat) {r : Clause Nat} (hr : r ∈ f) {l : Lit} (hl : l ∈ r) :
    l ∈ vocabulary f paths := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨r,hr,hl⟩))

theorem vocabulary_path (f : CNF Nat) {paths : CNF Nat} {p : Clause Nat} (hp : p ∈ paths) :
    p.toFinset ⊆ vocabulary f paths := fun _ hl => List.mem_toFinset.mpr (List.mem_append_right _
      (List.mem_flatten.mpr ⟨p,hp,List.mem_toFinset.mp hl⟩))

def batch (cap : Nat) (f paths : CNF Nat) : List Bool :=
  let empty := Probe.emptyRow f
  let bad := conflicts cap (compile cap (vocabulary f paths) f)
  paths.map (decided empty bad)

theorem batch_exact {cap : Nat} {f paths : CNF Nat} (unique : ∀ r ∈ f,r.Nodup)
    (eligible : ∀ p ∈ paths,(p.map Prod.fst).Nodup ∧ p.toFinset.card ≤ cap) :
    batch cap f paths = paths.map (fun p => Probe.scan 0 (f.restrictList p)) := by
  apply List.map_congr_left
  intro p used
  obtain ⟨distinct,small⟩ := eligible p used
  rw [decided_eq_inspect small]
  exact inspect_exact unique distinct (fun _ hr _ hl => vocabulary_source f paths hr hl)
    (vocabulary_path f used) small

end CanonicalResidual.Probe.SharedSeedConsequences
