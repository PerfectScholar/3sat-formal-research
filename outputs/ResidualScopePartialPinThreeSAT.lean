import ResidualScopePartialPinRank

/-! A shared choice variable encodes the negative slice, with one optional positive row. -/
namespace CanonicalResidual.PinSummary.Partial

open Cslib.Logic.PL Cslib.Complexity

def negativeClause {n : Nat} (s : Finset (Fin n)) : Clause Nat :=
  ((List.finRange n).filter (fun i => i ∈ s)).map (fun i => (i.val,false))

def outsideClauses {n : Nat} (s : Finset (Fin n)) : CNF Nat :=
  ((List.finRange n).filter (fun i => i ∉ s)).map (fun i => [(n+1,false),(i.val,false)])

def querySource {n : Nat} (s : Finset (Fin n)) (allow : Bool) : CNF Nat :=
  [(n,allow)] :: [(n,true),(n+1,false)] :: ((n+1,true) :: negativeClause s) :: outsideClauses s

def queryEncoding {n : Nat} (s : Finset (Fin n)) (allow : Bool) : CNF Nat :=
  toThreeSAT (querySource s allow)

theorem negativeClause_exact {n : Nat} (s : Finset (Fin n)) (a : Nat → Bool) :
    (negativeClause s).eval a = true ↔ (fun i : Fin n => a i.val) ∉ positive s := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,hit⟩ yes
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    have covered : i ∈ s := of_decide_eq_true (List.mem_filter.mp hi).2
    have true_ : a i.val = true := yes i covered
    change a i.val = false at hit
    rw [true_] at hit
    contradiction
  · intro no
    change ¬ ∀ i ∈ s, a i.val = true at no
    push Not at no
    obtain ⟨i,hi,away⟩ := no
    refine ⟨(i.val,false),List.mem_map.mpr ⟨i,by simp [hi],rfl⟩,?_⟩
    exact Bool.eq_false_of_not_eq_true away

private theorem outsideClauses_exact {n : Nat} (s : Finset (Fin n)) (a : Nat → Bool) :
    (outsideClauses s).eval a = true ↔
      ∀ i : Fin n, i ∉ s → a (n+1) = false ∨ a i.val = false := by
  rw [outsideClauses,CNF.eval_map_eq_true_iff]
  simp [Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

theorem source_exact {n : Nat} (s : Finset (Fin n)) (allow : Bool) (a : Nat → Bool) :
    (querySource s allow).eval a = true ↔
      a n = allow ∧ (allow = true ∨ a (n+1) = false) ∧
      (a (n+1) = true ∨ (fun i : Fin n => a i.val) ∉ positive s) ∧
      (∀ i : Fin n, i ∉ s → a (n+1) = false ∨ a i.val = false) := by
  simp only [querySource,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Bool.or_eq_true,Literal.eval_eq_true_iff,negativeClause_exact,outsideClauses_exact]
  exact and_congr_right (fun fixed => by simp [fixed])

theorem query_visible_iff {n : Nat} (s : Finset (Fin n)) (allow : Bool) (a : Row n) :
    a ∈ visible (queryEncoding s allow) ↔ a ∉ positive s ∨ (allow = true ∧ a = supportRow s) := by
  rw [queryEncoding,visible_toThreeSAT_iff]
  constructor
  · rintro ⟨u,holds,agree⟩
    obtain ⟨_,choice,within,zeros⟩ := (source_exact s allow u).mp holds
    have same : (fun i : Fin n => u i.val) = a := funext agree
    by_cases yes : a ∈ positive s
    · have on : u (n+1) = true := within.resolve_right (fun miss => miss (same.symm ▸ yes))
      refine Or.inr ⟨choice.resolve_right (by simp [on]),funext fun i => ?_⟩
      by_cases used : i ∈ s
      · simpa [supportRow,used] using yes i used
      · have value := (zeros i used).resolve_left (by simp [on])
        simpa [supportRow,used] using (agree i).symm.trans value
    · exact Or.inl yes
  · intro side
    have extend (takeRow : Bool) (choose : allow = true ∨ takeRow = false)
        (within : takeRow = true ∨ a ∉ positive s)
        (zeros : ∀ i : Fin n, i ∉ s → takeRow = false ∨ a i = false) :
        ∃ u : Nat → Bool, (querySource s allow).eval u = true ∧ ∀ i : Fin n, u i.val = a i := by
      let u : Nat → Bool := fun i => if h : i < n then a ⟨i,h⟩ else if i = n then allow else takeRow
      have agree (i : Fin n) : u i.val = a i := by simp [u,i.isLt]
      refine ⟨u,(source_exact s allow u).mpr ?_,agree⟩
      have switch : u (n+1) = takeRow := by simp [u]
      refine ⟨by simp [u],by simpa only [switch] using choose,?_,?_⟩
      · simpa only [switch,show (fun i : Fin n => u i.val) = a from funext agree] using within
      · intro i hi
        simpa only [switch,agree] using zeros i hi
    rcases side with no | ⟨on,rfl⟩
    · exact extend false (Or.inr rfl) (Or.inr no) (fun _ _ => Or.inl rfl)
    · exact extend true (Or.inl on) (Or.inl rfl) (fun i hi => Or.inr (by simp [supportRow,hi]))

theorem query_visible_closed {n : Nat} (s : Finset (Fin n)) :
    visible (n := n) (queryEncoding s false) = (positive s)ᶜ := by
  ext a
  simp [query_visible_iff]

theorem query_visible_open {n : Nat} (s : Finset (Fin n)) :
    visible (queryEncoding s true) = insert (supportRow s) (positive s)ᶜ := by
  ext a
  simp [query_visible_iff,Set.mem_insert_iff,or_comm]

theorem query_width {n : Nat} (s : Finset (Fin n)) (allow : Bool) :
    ∀ c ∈ queryEncoding s allow, c.length ≤ 3 := by
  intro c used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
  simpa using CNF.length_le_three_of_mem_to3CNF hd

theorem query_one_sign {n : Nat} (s : Finset (Fin n)) :
    ∃ body : CNF Nat, queryEncoding s true = [(2*n,true)] :: body ∧
      queryEncoding s false = [(2*n,false)] :: body := by
  exact ⟨(queryEncoding s true).tail,rfl,rfl⟩

private theorem finRange_filter_length (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter p).length = (Finset.univ.filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

theorem query_count {n : Nat} (s : Finset (Fin n)) (allow : Bool) :
    (queryEncoding s allow).length = 2 + max 1 (s.card - 1) + (n - s.card) := by
  have inside : (Finset.univ.filter (fun i => i ∈ s)) = s := by ext i; simp
  have outside : (Finset.univ.filter (fun i => i ∉ s)) = sᶜ := by ext i; simp
  have otherCount : ((List.finRange n).filter (fun i => !decide (i ∈ s))).length = n - s.card := by
    have count := finRange_filter_length n (fun i => i ∉ s)
    rw [outside,Finset.card_compl,Fintype.card_fin] at count
    simpa only [decide_not] using count
  change ((querySource s allow).to3CNF.map (Clause.relabel splitVarToNat)).length = _
  rw [List.length_map,CNF.length_to3CNF]
  simp [querySource,negativeClause,outsideClauses,List.map_map,Function.comp_def,
    finRange_filter_length,inside,otherCount,Nat.add_assoc]
  omega

theorem query_real_collision {n k : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (small : Fintype.card B < Fintype.card (Monomial n k)) :
    ∃ s : SmallSupport n k,
      summary f (visible (queryEncoding s.val true)) = summary f (visible (queryEncoding s.val false)) ∧
      HasHit (visible (queryEncoding s.val true)) (positive s.val) ∧
      ¬ HasHit (visible (queryEncoding s.val false)) (positive s.val) := by
  obtain ⟨s,eq⟩ := partial_collision f small
  refine ⟨s,?_,?_,?_⟩
  · simpa only [query_visible_open,query_visible_closed] using eq
  · rw [query_visible_open]
    exact ⟨supportRow s.val,Set.mem_insert _ _,supportRow_positive_iff.mpr (fun _ h => h)⟩
  · rw [query_visible_closed]
    rintro ⟨a,no,yes⟩
    exact no yes

theorem partial_projected_decoder_lower {n k : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (read : AffineSubspace Field (B → Field) → Finset (Fin n) → Prop)
    (correct : ∀ g : CNF Nat, (∀ c ∈ g, c.length ≤ 3) →
      ∀ s : SmallSupport n k, read (summary f (visible g)) s.val ↔ HasHit (visible g) (positive s.val)) :
    Fintype.card (Monomial n k) ≤ Fintype.card B := by
  by_contra below
  obtain ⟨s,eq,yes,no⟩ := query_real_collision f (lt_of_not_ge below)
  have hit := (correct (queryEncoding s.val true) (query_width s.val true) s).mpr yes
  rw [eq] at hit
  exact no ((correct (queryEncoding s.val false) (query_width s.val false) s).mp hit)

theorem signed_projected_decoder_lower {n k : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (read : AffineSubspace Field (B → Field) → Finset (Fin n) → Row n → Prop)
    (correct : ∀ g : CNF Nat, (∀ c ∈ g, c.length ≤ 3) →
      ∀ (s : SmallSupport n k) b, read (summary f (visible g)) s.val b ↔ HasHit (visible g) (signed s.val b)) :
    Fintype.card (Monomial n k) ≤ Fintype.card B :=
  partial_projected_decoder_lower f (fun h s => read h s (fun _ => true))
    (fun g width s => correct g width s (fun _ => true))

end CanonicalResidual.PinSummary.Partial
