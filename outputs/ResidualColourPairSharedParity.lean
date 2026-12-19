import ResidualColourPairLearnedSignNative

/-! One signed implication closure can answer both parity trials for an entire off-set. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.SharedParity

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern erase)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)
open SignedTwin (Boundary readBoundary equality)

def pairClauses (different : Bool) (e : Edge) : CNF Nat :=
  [[(e.1,true),(e.2,different)],[(e.1,false),(e.2,!different)]]

def parityCNF (p : Pattern) (off : List Nat) : CNF Nat :=
  (((erase p).2.filter (Feedback.both off)).flatMap (pairClauses true)) ++
    (((table p).filter (Feedback.both off)).flatMap (pairClauses false))

def query (o : Oracle) (e : Edge) (different : Bool) : Bool :=
  precedes o (e.1,false) (e.2,!different)

abbrev Request := List Nat × Edge
abbrev Cache := List (List Nat × Oracle)

def keyOf (names off : List Nat) : List Nat := names.filter off.contains

def key (p : Pattern) (o : Oracle) (e : Edge) : List Nat := keyOf (erase p).1 (underOff p o e)

def request (names : List Nat) (book : GuardImplicationTable.Rows) (e : Edge) : Request :=
  (keyOf names (Feedback.Pair.combined book ((e.1,false),(e.2,false))),e)

def requests (p : Pattern) (o : Oracle) : List Request :=
  let names := (erase p).1
  let book := Feedback.Pair.book p o
  (PairQuotient.pool names).map (request names book)

def keys (rs : List Request) : List (List Nat) := (rs.map Prod.fst).dedup

def cache (p : Pattern) (ks : List (List Nat)) : Cache :=
  ks.map fun off => (off,build (parityCNF p off))

def lookup (c : Cache) (off : List Nat) : Oracle :=
  ((c.find? fun r => r.1 == off).getD (off,(false,[]))).2

def mark (b : Boundary) (membershipTable tintTable : Oracle) (e : Edge) : Flags :=
  let offImpossible := noNonmembers membershipTable e
  let odd := adjacent b.1 e.1 e.2 || (noMembers membershipTable e && (offImpossible || query tintTable e false))
  let even := adjacent (equality b) e.1 e.2 || offImpossible || query tintTable e true
  (odd,even)

def record (b : Boundary) (o : Oracle) (c : Cache) (ts : List Request) : Rows :=
  ts.map fun t => (t.2,mark b o (lookup c t.1) t.2)

def rows (p : Pattern) (o : Oracle) : Rows :=
  let ts := requests p o
  let c := cache p (keys ts)
  record (readBoundary p) o c ts

def learned (p : Pattern) : Boundary :=
  let facts := rows p (build (binary p))
  fill (erase p).1 facts

theorem pair_clauses_exact (different : Bool) (e : Edge) (d : Nat → Bool) :
    (pairClauses different e).eval d = true ↔ (d e.1 != d e.2) = different := by
  cases different <;> cases a : d e.1 <;> cases b : d e.2 <;> simp [pairClauses,a,b]

theorem parity_width (p : Pattern) (off : List Nat) : ∀ c ∈ parityCNF p off,c.length ≤ 2 := by
  intro r listed
  rcases List.mem_append.mp listed with odd | even
  · obtain ⟨e,_,h⟩ := List.mem_flatMap.mp odd
    rcases List.mem_pair.mp h with rfl | rfl <;> exact Nat.le_refl 2
  · obtain ⟨e,_,h⟩ := List.mem_flatMap.mp even
    rcases List.mem_pair.mp h with rfl | rfl <;> exact Nat.le_refl 2

theorem parity_cnf_exact (p : Pattern) (off : List Nat) (d : Nat → Bool) :
    (parityCNF p off).eval d = true ↔ (Feedback.system p off).Holds d := by
  rw [Feedback.system_exact]
  constructor
  · intro yes
    have each := (CNF.eval_eq_true_iff ..).mp yes
    constructor
    · intro e use a b
      have keep : Feedback.both off e = true := (Feedback.both_exact ..).mpr ⟨a,b⟩
      apply bne_iff_ne.mp
      apply (pair_clauses_exact true e d).mp
      exact (CNF.eval_eq_true_iff ..).mpr fun c hd => each c
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨use,keep⟩,hd⟩))
    · intro e use a b
      have keep : Feedback.both off e = true := (Feedback.both_exact ..).mpr ⟨a,b⟩
      apply bne_eq_false_iff_eq.mp
      apply (pair_clauses_exact false e d).mp
      exact (CNF.eval_eq_true_iff ..).mpr fun c hd => each c
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨use,keep⟩,hd⟩))
  · rintro ⟨odd,even⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rcases List.mem_append.mp used with forward | back
    · obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp forward
      obtain ⟨live,keep⟩ := List.mem_filter.mp he
      obtain ⟨a,b⟩ := (Feedback.both_exact ..).mp keep
      have vals := (pair_clauses_exact true e d).mpr (bne_iff_ne.mpr (odd e live a b))
      exact (CNF.eval_eq_true_iff ..).mp vals c inside
    · obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp back
      obtain ⟨live,keep⟩ := List.mem_filter.mp he
      obtain ⟨a,b⟩ := (Feedback.both_exact ..).mp keep
      have vals := (pair_clauses_exact false e d).mpr (bne_eq_false_iff_eq.mpr (even e live a b))
      exact (CNF.eval_eq_true_iff ..).mp vals c inside

private theorem equation_exact (e : Edge) (d : Nat → Bool) (q : Bool) :
    (Feedback.equation q e).Holds d ↔ (d e.1 != d e.2) = q := by
  unfold Feedback.equation AffineEquation.Holds
  cases q <;> cases h : d e.1 <;> cases k : d e.2 <;> simp [h,k] <;> decide

theorem parity_flip {p : Pattern} {off : List Nat} {d : Nat → Bool}
    (fit : (Feedback.system p off).Holds d) : (Feedback.system p off).Holds (fun v => !d v) := by
  rw [Feedback.system_exact] at fit ⊢
  exact ⟨fun e used a b eq => fit.1 e used a b (by simpa using congrArg Bool.not eq),
    fun e used a b => congrArg Bool.not (fit.2 e used a b)⟩

private theorem equation_flip {e : Edge} {d : Nat → Bool} {q : Bool}
    (fit : (Feedback.equation q e).Holds d) : (Feedback.equation q e).Holds (fun v => !d v) := by
  rw [equation_exact] at fit ⊢
  cases a : d e.1 <;> cases b : d e.2 <;> simpa [a,b] using fit

theorem query_exact (p : Pattern) (off : List Nat) (e : Edge) (q : Bool) :
    query (build (parityCNF p off)) e q = true ↔ forbids (Feedback.system p off) e q = true := by
  rw [query,GuardImplicationTable.precedes_exact (parity_width p off)]
  have swapped (d : Nat → Bool) (h : d e.1 = false) :
      (d e.2 = !q) ↔ ¬ (Feedback.equation q e).Holds d := by
    rw [equation_exact]
    cases q <;> cases d e.2 <;> simp [h]
  have excluded : forbids (Feedback.system p off) e q = true ↔
      ¬ ∃ d,(Feedback.system p off).Holds d ∧ (Feedback.equation q e).Holds d := by
    rw [forbids,Bool.not_eq_true',Bool.eq_false_iff]
    apply not_congr
    rw [XORSAT.solve_eq_true_iff]
    constructor
    · rintro ⟨d,fit⟩
      exact ⟨d,fun r he => fit r (List.mem_cons_of_mem _ he),fit _ List.mem_cons_self⟩
    · rintro ⟨d,fit,added⟩
      exact ⟨d,fun c h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ added) (fit c)⟩
  rw [excluded]
  constructor
  · intro entail
    rintro ⟨d,old,fix⟩
    cases h : d e.1 with
    | false =>
      have yes := entail d ((parity_cnf_exact ..).mpr old) (beq_iff_eq.mpr h)
      exact ((swapped d h).mp (beq_iff_eq.mp yes)) fix
    | true =>
      let t (v : Nat) : Bool := !d v
      have state : t e.1 = false := by simp [t,h]
      have yes := entail t ((parity_cnf_exact ..).mpr (parity_flip old)) (beq_iff_eq.mpr state)
      exact ((swapped t state).mp (beq_iff_eq.mp yes)) (equation_flip fix)
  · intro impossible d sat phase
    have h : d e.1 = false := beq_iff_eq.mp phase
    exact beq_iff_eq.mpr ((swapped d h).mpr fun relation =>
      impossible ⟨d,(parity_cnf_exact ..).mp sat,relation⟩)

theorem key_members {p : Pattern} {o : Oracle} {e : Edge} {v : Nat} :
    v ∈ key p o e ↔ v ∈ underOff p o e := by
  constructor
  · exact fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · intro inUnion
    have live : v ∈ (erase p).1 := by
      rcases List.mem_append.mp inUnion with a | b
      · exact (List.mem_filter.mp a).1
      · exact (List.mem_filter.mp b).1
    exact List.mem_filter.mpr ⟨live,List.contains_iff_mem.mpr inUnion⟩

theorem key_parity (p : Pattern) (o : Oracle) (e : Edge) :
    Feedback.system p (key p o e) = parity p o e := by
  have pred : Feedback.both (key p o e) = Feedback.both (underOff p o e) := by
    funext r
    exact Bool.eq_iff_iff.mpr (by rw [Feedback.both_exact,Feedback.both_exact,key_members,key_members])
  simp only [parity,Feedback.system,pred]

theorem requests_eq (p : Pattern) (o : Oracle) :
    requests p o = (PairQuotient.pool (erase p).1).map fun e => (key p o e,e) := by
  unfold requests
  apply List.map_congr_left
  intro e used
  obtain ⟨left,right,order⟩ := PairQuotient.mem_pool.mp used
  have named (x : Nat) (live : x ∈ (erase p).1) : (x,false) ∈ Feedback.Pair.literals p :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨x,live,List.mem_cons_self⟩)
  have allowed : Feedback.Pair.approved (e.1,false) (e.2,false) = true := by
    rcases Nat.lt_or_eq_of_le order with lt | same
    · simp [Feedback.Pair.approved,lt]
    · simp [Feedback.Pair.approved,same]
  have listed : ((e.1,false),(e.2,false)) ∈ Feedback.Pair.catalogue p :=
    List.mem_flatMap.mpr ⟨_,named _ left,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨named _ right,allowed⟩,rfl⟩⟩
  refine Prod.ext ?_ rfl
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,Feedback.Pair.combined_iff listed,underOff,List.mem_append]

theorem lookup_exact (p : Pattern) {ks : List (List Nat)} {q : List Nat} (chosen : q ∈ ks) :
    lookup (cache p ks) q = build (parityCNF p q) := by
  induction ks with
  | nil => contradiction
  | cons a rest ih =>
    by_cases equal : a = q
    · subst a
      simp [lookup,cache]
    · have more := (List.mem_cons.mp chosen).resolve_left (Ne.symm equal)
      simpa [lookup,cache,List.find?_cons,equal] using ih more

theorem mark_exact (p : Pattern) (o : Oracle) (e : Edge) :
    mark (readBoundary p) o (build (parityCNF p (key p o e))) e = flags p o e := by
  have one (q : Bool) : query (build (parityCNF p (key p o e))) e q = forbids (parity p o e) e q :=
    Bool.eq_iff_iff.mpr (by rw [query_exact,key_parity])
  simp only [mark,flags,LearnedSign.mark,one]

theorem rows_eq (p : Pattern) (o : Oracle) : rows p o = LearnedSign.rows p o := by
  simp only [rows,record,requests_eq,LearnedSign.rows,List.map_map]
  apply List.map_congr_left
  intro e used
  have recorded : key p o e ∈ keys (requests p o) := by
    rw [keys,requests_eq]
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(key p o e,e),List.mem_map_of_mem used,rfl⟩)
  rw [← requests_eq p o]
  change (e,mark (readBoundary p) o (lookup (cache p (keys (requests p o))) (key p o e)) e) = (e,flags p o e)
  rw [lookup_exact p recorded,mark_exact]

theorem learned_eq (p : Pattern) : learned p = LearnedSign.learned p := by
  simp only [learned,LearnedSign.learned,rows_eq]

theorem cache_count (p : Pattern) (o : Oracle) :
    (cache p (keys (requests p o))).length = (keys (requests p o)).length :=
  List.length_map _

theorem key_count_le (p : Pattern) (o : Oracle) :
    (keys (requests p o)).length ≤ (erase p).1.length * (erase p).1.length := by
  have h := (List.dedup_sublist (requests p o |>.map Prod.fst)).length_le
  simp only [keys,requests_eq,List.length_map] at h ⊢
  exact h.trans (PairQuotient.pool_count _)

structure TwoPhases (p : Pattern) (f : CNF Nat) (a b : Nat → Bool) : Prop where
  modelA : f.eval a = true
  modelB : f.eval b = true
  flips : ∀ v ∈ (erase p).1,b v = !a v
  exhaustive : ∀ z,f.eval z = true →
    (∀ v ∈ (erase p).1,z v = a v) ∨ (∀ v ∈ (erase p).1,z v = b v)

private theorem under_picks_phase {p : Pattern} {f : CNF Nat} {x : Nat} {a : Nat → Bool}
    (width : ∀ c ∈ f,c.length ≤ 2) (fit : f.eval a = true) (xOff : a x = false)
    (determines : ∀ z,f.eval z = true → z x = false → ∀ v ∈ (erase p).1,z v = a v) :
    Feedback.under p (build f) (x,false) = Feedback.outside p a := by
  apply List.filter_congr
  intro v live
  apply Bool.eq_iff_iff.mpr
  rw [GuardImplicationTable.precedes_exact width]
  constructor
  · intro rule
    have yes := rule a fit (beq_iff_eq.mpr xOff)
    show !a v = true
    have zero : a v = false := beq_iff_eq.mp yes
    simp [zero]
  · intro off z model pinned
    have zero : a v = false := by simpa using off
    exact beq_iff_eq.mpr ((determines z model (beq_iff_eq.mp pinned) v live).trans zero)

private theorem under_phase {p : Pattern} {f : CNF Nat} {a b : Nat → Bool}
    (width : ∀ r ∈ f,r.length ≤ 2) (phases : TwoPhases p f a b) {x : Nat} (live : x ∈ (erase p).1) :
    Feedback.under p (build f) (x,false) = Feedback.outside p a ∨
      Feedback.under p (build f) (x,false) = Feedback.outside p b := by
  cases first : a x with
  | false =>
    refine .inl (under_picks_phase width phases.modelA first ?_)
    intro z model pinned
    rcases phases.exhaustive z model with yes | no
    · exact yes
    · have one : b x = true := by simp [phases.flips x live,first]
      exact (Bool.false_ne_true (pinned.symm.trans ((no x live).trans one))).elim
  | true =>
    have second : b x = false := by simp [phases.flips x live,first]
    refine .inr (under_picks_phase width phases.modelB second ?_)
    intro z model pinned
    rcases phases.exhaustive z model with no | yes
    · exact (Bool.false_ne_true (pinned.symm.trans ((no x live).trans first))).elim
    · exact yes

private theorem combine_same (p : Pattern) (z : Nat → Bool) :
    keyOf (erase p).1 (Feedback.outside p z ++ Feedback.outside p z) = Feedback.outside p z := by
  apply List.filter_congr
  intro v live
  apply Bool.eq_iff_iff.mpr
  simp [Feedback.outside,live]

private theorem combine_other {p : Pattern} {a b : Nat → Bool}
    (flips : ∀ v ∈ (erase p).1,b v = !a v) :
    keyOf (erase p).1 (Feedback.outside p a ++ Feedback.outside p b) = (erase p).1 := by
  apply List.filter_eq_self.mpr
  intro v live
  simp [Feedback.outside,live,flips v live]

theorem three_keys {p : Pattern} {f : CNF Nat} {a b : Nat → Bool}
    (width : ∀ r ∈ f,r.length ≤ 2) (phases : TwoPhases p f a b) :
    (keys (requests p (build f))).length ≤ 3 := by
  let choices := [Feedback.outside p a,Feedback.outside p b,(erase p).1]
  have contained : (keys (requests p (build f))).toFinset ⊆ choices.toFinset := by
    intro off used
    have actual := List.mem_dedup.mp (List.mem_toFinset.mp used)
    obtain ⟨t,inRequests,rfl⟩ := List.mem_map.mp actual
    rw [requests_eq] at inRequests
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp inRequests
    obtain ⟨u,v,_⟩ := PairQuotient.mem_pool.mp he
    apply List.mem_toFinset.mpr
    change keyOf (erase p).1 (Feedback.under p (build f) (e.1,false) ++
      Feedback.under p (build f) (e.2,false)) ∈ choices
    have reverse (x : Nat) (live : x ∈ (erase p).1) : a x = !b x := by simp [phases.flips x live]
    rcases under_phase width phases u with first | first <;> rcases under_phase width phases v with second | second
    · rw [first,second,combine_same]
      exact List.mem_cons_self
    · rw [first,second,combine_other phases.flips]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [first,second,combine_other reverse]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [first,second,combine_same]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  calc
    (keys (requests p (build f))).length = (keys (requests p (build f))).toFinset.card :=
      (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
    _ ≤ choices.toFinset.card := Finset.card_le_card contained
    _ ≤ 3 := List.toFinset_card_le _

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.SharedParity
