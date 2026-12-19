import ResidualChoiceCoveragePropagation

/-! Condition on one option and test all newly mandatory rows in one padded matching. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.ConditionalMatching

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair
open Propagation (Board Entry Compatible Full table coexist coexist_exact mandatory)
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)
open Finset

def conditioned (bs : Board) (a : Entry) : Board := bs.filter (fun b => coexist a.1 b.1)

def forced (n : Nat) (bs : Board) (a : Entry) : List Nat := a.1.1 :: mandatory n (conditioned bs a)

def real (bs : Board) (r : Nat) : List Choice :=
  (bs.filter (fun e => e.1.1 == r)).map (fun e => code e.1.2.2)

def paddedRow (d : Nat) (bs : Board) (required : List Nat) (r : Nat) : List Choice :=
  real bs r ++ if required.contains r then [] else credits d

def matrix (n d : Nat) (bs : Board) (required : List Nat) : Lists :=
  (List.range n).map (paddedRow d bs required)

def probe (n d : Nat) (bs : Board) (a : Entry) : Bool :=
  decideMatch (matrix n d (conditioned bs a) (forced n bs a))

def step (n d : Nat) (bs : Board) : Board := bs.filter (probe n d bs)

def reduce (n d : Nat) (bs : Board) : Board := (step n d)^[bs.length] bs

def deficit (q : Input) : Nat := (measure q q.1.1.length).getD q.1.1.length

def live (q : Input) : Board := reduce q.1.1.length (deficit q) (Propagation.live q)

def admissible (q : Input) (ts : Targets OptionLabel) : Bool :=
  verifyMaximum q ts && Propagation.restricted q.1.1.length (live q) ts

def reducedCertificate (q : Input) (ts : Targets OptionLabel) : Bool :=
  admissible q ts && (coverage q ts == q.1.1.length)

private theorem real_exact {bs : Board} {r : Nat} {y : Choice} :
    y ∈ real bs r ↔ ∃ e ∈ bs, e.1.1 = r ∧ y = code e.1.2.2 := by
  simp only [real,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨e,⟨seen,row⟩,tag⟩
    exact ⟨e,seen,row,tag.symm⟩
  · rintro ⟨e,seen,row,tag⟩
    exact ⟨e,⟨seen,row⟩,tag.symm⟩

private theorem paddedRow_exact {d r : Nat} {bs : Board} {required : List Nat} {y : Choice} :
    y ∈ paddedRow d bs required r ↔
      (∃ e ∈ bs, e.1.1 = r ∧ y = code e.1.2.2) ∨
        (r ∉ required ∧ ∃ j < d, y = ticket j) := by
  have dummy : y ∈ credits d ↔ ∃ j < d, y = ticket j := by
    simp only [credits,List.mem_map,List.mem_range]
    exact exists_congr (fun j => and_congr_right (fun _ => eq_comm))
  by_cases used : r ∈ required
  · simp [paddedRow,used,real_exact]
  · simp [paddedRow,used,real_exact,dummy]

private theorem matrix_length (n d : Nat) (bs : Board) (required : List Nat) :
    (matrix n d bs required).length = n := by simp [matrix]

private theorem matrix_at (n d : Nat) (bs : Board) (required : List Nat) (i : Fin n) :
    (matrix n d bs required)[i.val]'((matrix_length n d bs required).symm ▸ i.isLt) =
      paddedRow d bs required i.val := by simp [matrix]

theorem matrix_matches {n d : Nat} {bs : Board} {required : List Nat} :
    Matchable (matrix n d bs required) ↔
      ∃ sel : Fin n → Choice, Function.Injective sel ∧
        ∀ i, sel i ∈ paddedRow d bs required i.val := by
  let there := Fin.cast (matrix_length n d bs required)
  let back := Fin.cast (matrix_length n d bs required).symm
  constructor
  · rintro ⟨sel,inj,listed⟩
    refine ⟨sel ∘ back,fun _ _ h => Fin.ext (congrArg (fun i : Fin (matrix n d bs required).length => i.val)
      (inj h)),?_⟩
    intro i
    have hit := listed (back i)
    exact matrix_at n d bs required i ▸ hit
  · rintro ⟨sel,inj,listed⟩
    refine ⟨sel ∘ there,fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) (inj h)),?_⟩
    intro i
    exact (matrix_at n d bs required (there i)).symm ▸ listed (there i)

def Missing {n : Nat} (pick : Fin n → Option Color) : Finset (Fin n) :=
  Finset.univ.filter (fun i => pick i = none)

def Allocation (n d : Nat) (bs : Board) (required : List Nat) : Prop :=
  ∃ pick : Fin n → Option Color,
    (∀ i j c, pick i = some c → pick j = some c → i = j) ∧
    (∀ i, match pick i with
      | none => i.val ∉ required
      | some c => ∃ e ∈ bs, e.1.1 = i.val ∧ e.1.2.2 = c) ∧
    (Missing pick).card ≤ d

private theorem allocation_of_match {n d : Nat} {bs : Board} {required : List Nat}
    (fit : Matchable (matrix n d bs required)) : Allocation n d bs required := by
  classical
  obtain ⟨sel,inj,offered⟩ := matrix_matches.mp fit
  let hasCode (i : Fin n) := ∃ c, sel i = code c
  let pick (i : Fin n) : Option Color := if h : hasCode i then some (Classical.choose h) else none
  have readSome (i : Fin n) (c : Color) (h : pick i = some c) : sel i = code c := by
    by_cases found : hasCode i
    · have same : Classical.choose found = c := by simpa [pick,found] using h
      exact same ▸ Classical.choose_spec found
    · simp [pick,found] at h
  have readNone (i : Fin n) (h : pick i = none) : ¬ hasCode i := by
    intro found
    simp [pick,found] at h
  have seen (i : Fin n) := paddedRow_exact.mp (offered i)
  refine ⟨pick,fun i j c hi hj => inj ((readSome i c hi).trans (readSome j c hj).symm),?_,?_⟩
  · intro i
    cases h : pick i with
    | none => exact ((seen i).resolve_left (fun ⟨e,_,_,fit⟩ => readNone i h ⟨e.1.2.2,fit⟩)).1
    | some c =>
      have eq := readSome i c h
      have witness := (seen i).resolve_right (fun ⟨_,j,_,tag⟩ =>
        code_ne_ticket c j (eq.symm.trans tag))
      obtain ⟨e,inBoard,atRow,tag⟩ := witness
      exact ⟨e,inBoard,atRow,code_injective (tag.symm.trans eq)⟩
  · have subset : (Missing pick).image sel ⊆ (credits d).toFinset := by
      intro y listed
      obtain ⟨i,inMissing,rfl⟩ := Finset.mem_image.mp listed
      have none := (Finset.mem_filter.mp inMissing).2
      obtain ⟨_,j,small,tag⟩ := (seen i).resolve_left (fun ⟨e,_,_,fits⟩ => readNone i none ⟨e.1.2.2,fits⟩)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr small,tag.symm⟩)
    have count := (Finset.card_le_card subset).trans (List.toFinset_card_le (credits d))
    simpa [Finset.card_image_of_injective _ inj,credits] using count

private theorem match_of_allocation {n d : Nat} {bs : Board} {required : List Nat}
    (fit : Allocation n d bs required) : Matchable (matrix n d bs required) := by
  classical
  obtain ⟨pick,inj,offered,small⟩ := fit
  let order := Fintype.equivFin {i // i ∈ Missing pick}
  have rangeBound : Fintype.card {i // i ∈ Missing pick} ≤ d := by simpa only [Fintype.card_coe] using small
  let sel (i : Fin n) : Choice := if h : pick i = none then
    ticket (order ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩).val
    else code ((pick i).getD (Sum.inl 0))
  have tokenNone (i : Fin n) (h : pick i = none) :
      sel i = ticket (order ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩).val := dite_eq_left h
  have tokenSome (i : Fin n) (c : Color) (h : pick i = some c) : sel i = code c := by simp [sel,h]
  apply matrix_matches.mpr
  refine ⟨sel,?_,?_⟩
  · intro i j eq
    cases hi : pick i <;> cases hj : pick j
    · rw [tokenNone i hi,tokenNone j hj] at eq
      exact congrArg Subtype.val (order.injective (Fin.ext (ticket_injective eq)))
    · rw [tokenNone i hi,tokenSome j _ hj] at eq
      exact (ticket_ne_code _ _ eq).elim
    · rw [tokenSome i _ hi,tokenNone j hj] at eq
      exact (code_ne_ticket _ _ eq).elim
    · rw [tokenSome i _ hi,tokenSome j _ hj] at eq
      exact inj i j _ hi ((code_injective eq).symm ▸ hj)
  · intro i
    apply paddedRow_exact.mpr
    have available := offered i
    cases hi : pick i with
    | none =>
      rw [hi] at available
      refine Or.inr ⟨available,_,(order ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩).isLt.trans_le
        rangeBound,tokenNone i hi⟩
    | some c =>
      rw [hi] at available
      obtain ⟨e,seen,atRow,tag⟩ := available
      exact Or.inl ⟨e,seen,atRow,(tokenSome i c hi).trans (congrArg code tag.symm)⟩

theorem probe_exact (n d : Nat) (bs : Board) (a : Entry) :
    probe n d bs a = true ↔ Allocation n d (conditioned bs a) (forced n bs a) := by
  rw [probe,decideMatch_exact]
  exact ⟨allocation_of_match,match_of_allocation⟩


theorem probe_implies_survives {n d : Nat} {bs : Board} {a : Entry}
    (honest : ∀ e ∈ bs, e.1.1 ∈ e.2) (yes : probe n d bs a = true) :
    Propagation.survives n bs a = true := by
  obtain ⟨pick,_,fits,_⟩ := (probe_exact n d bs a).mp yes
  apply List.all_eq_true.mpr
  intro r hr
  let i : Fin n := ⟨r,List.mem_range.mp hr⟩
  have found := fits i
  have existsCover : ∃ e ∈ conditioned bs a, r ∈ e.2 := by
    cases atI : pick i with
    | none =>
      rw [atI] at found
      have off : r ∉ mandatory n (conditioned bs a) :=
        fun needed => found (List.mem_cons_of_mem _ needed)
      have present : (conditioned bs a).any (fun e => (e.1.1 != r) && e.2.contains r) = true := by
        cases test : (conditioned bs a).any (fun e => (e.1.1 != r) && e.2.contains r) with
        | false => exact (off (List.mem_filter.mpr ⟨hr,congrArg Bool.not test⟩)).elim
        | true => rfl
      obtain ⟨e,used,check⟩ := List.any_eq_true.mp present
      have valid : e.1.1 ≠ r ∧ r ∈ e.2 := by
        simpa only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] using check
      exact ⟨e,used,valid.2⟩
    | some c =>
      rw [atI] at found
      obtain ⟨e,used,atRow,_⟩ := found
      change e.1.1 = r at atRow
      exact ⟨e,used,atRow ▸ honest e (List.mem_filter.mp used).1⟩
  obtain ⟨e,used,hit⟩ := existsCover
  obtain ⟨inBoard,coherent⟩ := List.mem_filter.mp used
  apply List.any_eq_true.mpr
  refine ⟨e,inBoard,?_⟩
  simpa only [Bool.and_eq_true] using And.intro (List.contains_iff_mem.mpr hit) coherent

theorem step_mono (n d : Nat) {small big : Board} (sub : small ⊆ big) : step n d small ⊆ step n d big := by
  intro a seen
  obtain ⟨there,passes⟩ := List.mem_filter.mp seen
  have extend : conditioned small a ⊆ conditioned big a := by
    intro e listed
    obtain ⟨active,ok⟩ := List.mem_filter.mp listed
    exact List.mem_filter.mpr ⟨sub active,ok⟩
  have fewer : forced n big a ⊆ forced n small a := by
    intro r listed
    rcases List.mem_cons.mp listed with same | required
    · exact List.mem_cons.mpr (Or.inl same)
    · apply List.mem_cons.mpr
      right
      obtain ⟨inside,h⟩ := List.mem_filter.mp required
      have absent : (conditioned big a).any (fun e => (e.1.1 != r) && e.2.contains r) = false := by
        simpa only [Bool.not_eq_true'] using h
      apply List.mem_filter.mpr
      refine ⟨inside,?_⟩
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨e,here,hit⟩ := List.any_eq_true.mp yes
      exact Bool.false_ne_true (absent.symm.trans (List.any_eq_true.mpr ⟨e,extend here,hit⟩))
  apply List.mem_filter.mpr
  refine ⟨sub there,(probe_exact n d big a).mpr ?_⟩
  obtain ⟨pick,inj,opts,small⟩ := (probe_exact n d small a).mp passes
  refine ⟨pick,inj,fun i => ?_,small⟩
  have good := opts i
  cases h : pick i with
  | none => rw [h] at good; exact fun used => good (fewer used)
  | some c =>
    rw [h] at good
    obtain ⟨e,hit,row,tag⟩ := good
    exact ⟨e,extend hit,row,tag⟩

theorem iterate_sublist (n d : Nat) (bs : Board) (k : Nat) : List.Sublist ((step n d)^[k] bs) bs := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist.trans ih

theorem reduce_fixed (n d : Nat) (bs : Board) : step n d (reduce n d bs) = reduce n d bs := by
  have close (fuel : Nat) (board : Board) (enough : board.length ≤ fuel) :
      step n d ((step n d)^[fuel] board) = (step n d)^[fuel] board := by
    induction fuel generalizing board with
    | zero =>
      have empty : board = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,step]
    | succ fuel ih =>
      by_cases fixed : step n d board = board
      · simpa [Function.iterate_fixed fixed] using fixed
      · have drop : (step n d board).length < board.length :=
          Nat.lt_of_not_ge (fun h => fixed (List.filter_sublist.eq_of_length_le h))
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact close bs.length bs le_rfl


theorem reduce_greatest (n d : Nat) {stable bs : Board} (inside : stable ⊆ bs)
    (fixed : step n d stable = stable) : stable ⊆ reduce n d bs := by
  have stays (j : Nat) : stable ⊆ (step n d)^[j] bs := by
    induction j with
    | zero => exact inside
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact fixed ▸ step_mono n d ih
  exact stays bs.length

private theorem allocation_from_selection {n d : Nat} {solution bs : Board} {required : List Nat}
    (coherent : Compatible solution) (inside : solution ⊆ bs)
    (range : ∀ e ∈ solution, e.1.1 < n)
    (covered : required ⊆ solution.map (fun e => e.1.1))
    (enough : n - (solution.map (fun e => e.1.1)).toFinset.card ≤ d) :
    Allocation n d bs required := by
  classical
  let HasEntry (i : Fin n) := ∃ e ∈ solution, e.1.1 = i.val
  let selected (i : Fin n) (h : HasEntry i) := Classical.choose h
  have spec (i : Fin n) (h : HasEntry i) : selected i h ∈ solution ∧ (selected i h).1.1 = i.val :=
    Classical.choose_spec h
  let pick (i : Fin n) := if h : HasEntry i then some (selected i h).1.2.2 else none
  have casesSome {i : Fin n} {c : Color} (h : pick i = some c) :
      ∃ e ∈ solution, e.1.1 = i.val ∧ e.1.2.2 = c := by
    by_cases hit : HasEntry i
    · have tag : (selected i hit).1.2.2 = c := by simpa [pick,hit] using h
      exact ⟨selected i hit,(spec i hit).1,(spec i hit).2,tag⟩
    · simp [pick,hit] at h
  have none_exact (i : Fin n) : pick i = none ↔ ¬ HasEntry i := by
    by_cases hit : HasEntry i <;> simp [pick,hit]
  refine ⟨pick,?_,?_,?_⟩
  · intro i j c atI atJ
    obtain ⟨a,seenA,rowA,keyA⟩ := casesSome atI
    obtain ⟨b,seenB,rowB,keyB⟩ := casesSome atJ
    rcases (coexist_exact a.1 b.1).mp (coherent a seenA b seenB) with same | separate
    · exact Fin.ext (rowA.symm.trans ((congrArg Prod.fst same).trans rowB))
    · exact (separate.2 (keyA.trans keyB.symm)).elim
  · intro i
    cases eq : pick i with
    | none =>
      intro forcedHere
      obtain ⟨e,used,row⟩ := List.mem_map.mp (covered forcedHere)
      exact (none_exact i).mp eq ⟨e,used,row⟩
    | some c =>
      obtain ⟨e,used,row,key⟩ := casesSome eq
      exact ⟨e,inside used,row,key⟩
  · let filled : Finset (Fin n) := Finset.univ.filter HasEntry
    have miss : Missing pick = Finset.univ \ filled := by
      ext i
      simp [Missing,filled,none_exact]
    have roots : filled.image Fin.val = (solution.map (fun e => e.1.1)).toFinset := by
      ext r
      constructor
      · intro used
        obtain ⟨i,filledI,rfl⟩ := Finset.mem_image.mp used
        obtain ⟨e,chosen,atRow⟩ := (Finset.mem_filter.mp filledI).2
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,chosen,atRow⟩)
      · intro used
        obtain ⟨e,seen,atRow⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
        let i : Fin n := ⟨r,atRow ▸ range e seen⟩
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,seen,atRow⟩,rfl⟩
    have size : filled.card = (solution.map (fun e => e.1.1)).toFinset.card := by
      rw [← roots,Finset.card_image_of_injective _ (fun _ _ eq => Fin.ext eq)]
    rw [miss,Finset.card_sdiff_of_subset (Finset.subset_univ _),size]
    simpa using enough

theorem full_selection_is_fixed {n d : Nat} {solution : Board} (cover : Full n solution)
    (coherent : Compatible solution) (range : ∀ e ∈ solution, e.1.1 < n)
    (enough : n - (solution.map (fun e => e.1.1)).toFinset.card ≤ d) :
    step n d solution = solution := by
  apply List.filter_eq_self.mpr
  intro a here
  have compat : solution ⊆ conditioned solution a := by
    intro b there
    exact List.mem_filter.mpr ⟨there,coherent a here b there⟩
  have mandatory := Propagation.mandatory_is_matched cover compat
  have force : forced n solution a ⊆ solution.map (fun e => e.1.1) := by
    intro i listed
    rcases List.mem_cons.mp listed with rfl | elsewhere
    · exact List.mem_map_of_mem here
    · exact mandatory elsewhere
  exact (probe_exact n d solution a).mpr
    (allocation_from_selection coherent compat range force enough)

private theorem certificate_kept {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (yes : Coverage.certifies q ts = true) : Propagation.restricted q.1.1.length (live q) ts = true := by
  have full : verifyMaximum q ts = true ∧ coverage q ts = q.1.1.length := by
    simpa only [Coverage.certifies,Bool.and_eq_true,beq_iff_eq] using yes
  have valid := verified_targets full.1
  have measured : (measure q q.1.1.length == some (q.1.1.length - ts.length)) = true := by
    have check : verifyTargets q ts = true ∧
        (measure q q.1.1.length == some (q.1.1.length - ts.length)) = true := by
      simpa only [verifyMaximum,Bool.and_eq_true] using full.1
    exact check.2
  have d : deficit q = q.1.1.length - ts.length := by simp [deficit,beq_iff_eq.mp measured]
  let solution := table q ts
  have cover : Full q.1.1.length solution :=
    Propagation.table_full ((localCheck_iff_range_subset q ts).mp ((coverage_exact shape valid).mpr full.2))
  have coherent : Compatible solution := Propagation.table_compatible valid
  have roots : solution.map (fun e => e.1.1) = ts.map Prod.fst := by
    simp [solution,table,Function.comp_def]
  have size : (solution.map (fun e => e.1.1)).toFinset.card = ts.length := by
    rw [roots,List.toFinset_card_of_nodup (verifyTargets_exact.mp valid).1,List.length_map]
  have entries : ∀ e ∈ solution, e.1.1 < q.1.1.length := by
    intro e used
    obtain ⟨t,there,rfl⟩ := List.mem_map.mp used
    exact ((marked_exact shape t).mp ((verifyTargets_exact.mp valid).2.2 t there)).choose
  have closed := full_selection_is_fixed (d := deficit q) cover coherent entries (by rw [size,d])
  have inside : solution ⊆ live q := reduce_greatest _ _ (Propagation.table_kept shape yes) closed
  have marks : ts ⊆ (live q).map Prod.fst := by
    intro t used
    exact List.mem_map.mpr ⟨(t,support q t),inside (List.mem_map_of_mem used),rfl⟩
  have must : mandatory q.1.1.length (live q) ⊆ ts.map Prod.fst :=
    roots ▸ Propagation.mandatory_is_matched cover inside
  simp only [Propagation.restricted,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun _ h => marks h,fun _ h => must h⟩

theorem reducedCertificate_same {q : Input} (shape : Shape q) (ts : Targets OptionLabel) :
    reducedCertificate q ts = Coverage.certifies q ts := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · simp only [reducedCertificate,admissible,Coverage.certifies,Bool.and_eq_true]
    exact fun h => ⟨h.1.1,h.2⟩
  · intro yes
    have keeps := certificate_kept shape yes
    simp only [reducedCertificate,admissible,Coverage.certifies,Bool.and_eq_true] at yes ⊢
    exact ⟨⟨yes.1,keeps⟩,yes.2⟩

theorem reducedCertificate_iff_exists {q : Input} (shape : Shape q) :
    HasTransversal q.1 ↔ ∃ ts, reducedCertificate q ts = true := by
  simpa only [reducedCertificate_same shape] using (Coverage.certifies_iff_exists shape)
end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.ConditionalMatching
