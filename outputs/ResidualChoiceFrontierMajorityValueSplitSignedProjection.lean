import ResidualChoiceFrontierMajorityValueSplitSignedBarrier
import BinaryCoreSummary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier

open Cslib.Logic.PL

def decodePin (l : Literal Nat) : Table :=
  if l.2 then ([l.1],[[escape]]) else falsePin l.1

theorem decodePin_exact (l : Literal Nat) (a : Assignment) :
    eval (decodePin l) a = true ↔ decode (a l.1) = l.2 := by
  rcases l with ⟨v,bit⟩
  cases bit
  · exact falsePin_exact v a
  · simp [decodePin,decode_true,eval]

theorem decodePin_closed (op : Operations) (l : Literal Nat) : TableClosedBy op (decodePin l) := by
  apply Ties.mono_scope_closed l.1
  · rcases l with ⟨v,bit⟩
    cases bit <;> simp [decodePin,falsePin]
  · intro a b c
    exact Ordered.majority_conservative op l.1 (a l.1,b l.1,c l.1)

def canRead (ts : Network) (pins : Clause Nat) : Bool :=
  Wide.satisfiableBySweep (ts ++ pins.map decodePin)

theorem canRead_exact {op : Operations} {ts : Network}
    (closed : ∀ t ∈ ts,TableClosedBy op t) (pins : Clause Nat) :
    canRead ts pins = true ↔ ∃ a,Holds ts a ∧ BoundaryStates.Fits (fun x => decode (a x)) pins := by
  have augmented : ∀ t ∈ ts ++ pins.map decodePin,TableClosedBy op t := by
    intro t used
    rcases List.mem_append.mp used with old | added
    · exact closed t old
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp added
      exact decodePin_closed op l
  have correct : canRead ts pins = true ↔ Sat (ts ++ pins.map decodePin) := finish_exact_by augmented
  rw [correct]
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a,fun t h => model t (List.mem_append_left _ h),fun l h =>
      (decodePin_exact l a).mp (model _ (List.mem_append_right _ (List.mem_map.mpr ⟨l,h,rfl⟩)))⟩
  · rintro ⟨a,model,pinned⟩
    refine ⟨a,fun t h => ?_⟩
    rcases List.mem_append.mp h with old | added
    · exact model t old
    · obtain ⟨l,seen,rfl⟩ := List.mem_map.mp added
      exact (decodePin_exact l a).mpr (pinned l seen)

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

private theorem map_flip_flip (xs : Clause Nat) : (xs.map flip).map flip = xs := by
  induction xs with
  | nil => rfl
  | cons l rest ih => simp [flip,ih]

private theorem flipped_false (q : Clause Nat) (b : Nat → Bool) :
    Clause.eval b (q.map flip) = false ↔ BoundaryStates.Fits b q := by
  simp [Clause.eval,List.any_map,Function.comp_def,Literal.eval,List.any_eq_false,BoundaryStates.Fits,flip]

def compile (ts : Network) (scope : List Nat) : CNF Nat :=
  (BinaryCoreSummary.catalog scope).filter fun deny => !(canRead ts (deny.map flip))

theorem compile_width (ts : Network) (scope : List Nat) (c : Clause Nat) (used : c ∈ compile ts scope) :
    c.length ≤ 2 := ((BinaryCoreSummary.catalog_spec scope c).mp (List.mem_filter.mp used).1).1

theorem compile_query_count (scope : List Nat) :
    (BinaryCoreSummary.catalog (V := Nat) scope).length = 1 + 2 * scope.length + 4 * scope.length ^ 2 :=
  BinaryCoreSummary.catalog_length scope

theorem compile_exact {op : Operations} {ts : Network} {scope : List Nat} {neg : Nat → Nat}
    (closed : ∀ t ∈ ts,TableClosedBy op t) (opposite : ∀ x ∈ scope,ComplementAt (Holds ts) x (neg x))
    (b : Nat → Bool) : (compile ts scope).eval b = true ↔ Projected (Holds ts) id scope b := by
  rw [projected_pair_tests (holds_closed_by closed) (pos := id) opposite]
  constructor
  · intro good q width inside
    let deny : Clause Nat := q.map flip
    have source (l : Literal Nat) (used : l ∈ q) : l.1 ∈ scope ∧ b l.1 = l.2 := by
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp (inside l used)
      exact eq ▸ ⟨hv,rfl⟩
    have inCat : deny ∈ BinaryCoreSummary.catalog scope := by
      apply (BinaryCoreSummary.catalog_spec scope deny).mpr
      refine ⟨by simpa [deny] using width,fun l used => ?_⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
      exact (source x hx).1
    have reads : canRead ts q = true := by
      cases h : canRead ts q
      · have keep : deny ∈ compile ts scope := List.mem_filter.mpr ⟨inCat,by
          change (!(canRead ts ((q.map flip).map flip))) = true
          rw [map_flip_flip,h]
          rfl⟩
        have yes := (CNF.eval_eq_true_iff ..).mp good deny keep
        have no : deny.eval b = false := (flipped_false q b).mpr (fun l hl => (source l hl).2)
        rw [no] at yes
        contradiction
      · rfl
    obtain ⟨a,model,seen⟩ := (canRead_exact closed q).mp reads
    exact ⟨fun x => decode (a x),⟨a,model,fun _ _ => rfl⟩,seen⟩
  · intro pairTests
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨base,no⟩ := List.mem_filter.mp used
    by_contra failure
    have misses : c.eval b = false := Bool.eq_false_iff.mpr failure
    have matchesBits : BoundaryStates.Fits b (c.map flip) :=
      (flipped_false (c.map flip) b).mp (by rwa [map_flip_flip])
    obtain ⟨width,scopeOf⟩ := (BinaryCoreSummary.catalog_spec scope c).mp base
    have inside : ∀ l ∈ c.map flip,l ∈ scope.map (fun x => (x,b x)) := by
      intro l used
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
      have same := matchesBits (flip x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
      exact List.mem_map.mpr ⟨x.1,scopeOf x hx,Prod.ext rfl same⟩
    obtain ⟨d,⟨a,model,read⟩,fits⟩ := pairTests (c.map flip) (by simpa using width) inside
    have yes := (canRead_exact closed (c.map flip)).mpr ⟨a,model,fun l hl =>
      (read l.1 (by
        obtain ⟨x,used,rfl⟩ := List.mem_map.mp hl
        exact scopeOf x used)).trans (fits l hl)⟩
    change (!(canRead ts (c.map flip))) = true at no
    simp [yes] at no

abbrev Ports := List (Nat × Nat)

def complementary (ts : Network) (p : Nat × Nat) : Bool :=
  !(canRead ts [(p.1,false),(p.2,false)]) && !(canRead ts [(p.1,true),(p.2,true)])

theorem complementary_exact {op : Operations} {ts : Network}
    (closed : ∀ t ∈ ts,TableClosedBy op t) (p : Nat × Nat) :
    complementary ts p = true ↔ ComplementAt (Holds ts) p.1 p.2 := by
  have not_true (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  have failed (bit : Bool) : (!(canRead ts [(p.1,bit),(p.2,bit)])) = true ↔
      ¬ ∃ a,Holds ts a ∧ decode (a p.1) = bit ∧ decode (a p.2) = bit := by
    rw [not_true]
    simp only [canRead_exact closed,BoundaryStates.Fits,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
  simp only [complementary,Bool.and_eq_true,failed]
  constructor
  · rintro ⟨noOff,noOn⟩ a model
    cases h : decode (a p.1) <;> cases k : decode (a p.2) <;> try rfl
    · exact (noOff ⟨a,model,h,k⟩).elim
    · exact (noOn ⟨a,model,h,k⟩).elim
  · intro opposite
    constructor <;> rintro ⟨a,model,h,k⟩ <;> simp [opposite a model,h] at k

def compileChecked (ts : Network) (ports : Ports) : Option (CNF Nat) :=
  if Wide.recognizes ts && ports.all (complementary ts) then
    some (compile ts (ports.map Prod.fst))
  else none

theorem compileChecked_total (ts : Network) (ports : Ports) :
    (∃ g,compileChecked ts ports = some g) ↔
      (∃ op : Operations,∀ t ∈ ts,TableClosedBy op t) ∧
      ∀ p ∈ ports,ComplementAt (Holds ts) p.1 p.2 := by
  have guard : (Wide.recognizes ts && ports.all (complementary ts)) = true ↔
      (∃ op : Operations,∀ t ∈ ts,TableClosedBy op t) ∧
      ∀ p ∈ ports,ComplementAt (Holds ts) p.1 p.2 := by
    simp only [Bool.and_eq_true,Wide.recognizes_exact,List.all_eq_true]
    constructor
    · rintro ⟨⟨op,closed⟩,read⟩
      exact ⟨⟨op,closed⟩,fun p used => (complementary_exact closed p).mp (read p used)⟩
    · rintro ⟨⟨op,closed⟩,opposite⟩
      exact ⟨⟨op,closed⟩,fun p used => (complementary_exact closed p).mpr (opposite p used)⟩
  rw [← guard]
  cases h : Wide.recognizes ts && ports.all (complementary ts) <;> simp [compileChecked,h]

theorem compileChecked_sound {ts : Network} {ports : Ports} {g : CNF Nat}
    (hit : compileChecked ts ports = some g) :
    (∀ c ∈ g,c.length ≤ 2) ∧ ∀ b,g.eval b = true ↔ Projected (Holds ts) id (ports.map Prod.fst) b := by
  obtain ⟨⟨op,closed⟩,opposite⟩ := (compileChecked_total ts ports).mp ⟨g,hit⟩
  have guard : (Wide.recognizes ts && ports.all (complementary ts)) = true := by
    rw [Bool.and_eq_true]
    exact ⟨(Wide.recognizes_exact ts).mpr ⟨op,closed⟩,
      List.all_eq_true.mpr (fun p hp => (complementary_exact closed p).mpr (opposite p hp))⟩
  have same : compile ts (ports.map Prod.fst) = g := by simpa [compileChecked,guard] using hit
  subst g
  classical
  let neg (p : Nat) : Nat := ((ports.find? (fun q => q.1 == p)).getD (p,p)).2
  have selected (p : Nat) (live : p ∈ ports.map Prod.fst) : (p,neg p) ∈ ports := by
    obtain ⟨q,hq,hp⟩ := List.mem_map.mp live
    cases got : ports.find? (fun q => q.1 == p) with
    | none => exact (by simpa [hp] using (List.find?_eq_none.mp got q hq) : False).elim
    | some entry =>
      have pair := List.mem_of_find?_eq_some got
      have key : entry.1 = p := beq_iff_eq.mp (List.find?_some (p := fun (q : Nat × Nat) => q.1 == p) got)
      have last : neg p = entry.2 := by simp [neg,got]
      rw [last,← key]
      exact pair
  exact ⟨compile_width ts _,fun b => compile_exact closed (neg := neg)
    (fun p hp => opposite (p,neg p) (selected p hp)) b⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier
