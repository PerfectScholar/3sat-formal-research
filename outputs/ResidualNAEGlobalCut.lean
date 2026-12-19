import ResidualChoiceAffinePairNAEBarrierFano
import Mathlib.Data.List.Perm.Subperm

/-! Pair multiplicities retain the exact NAE condition. Signed scopes certify upper bounds on the cut. -/
namespace CanonicalResidual.NAE.GlobalCut

open Cslib.Logic.PL ProjectionWidth

abbrev EdgeRows := List (List Nat)
abbrev Pair := Nat × Nat
abbrev Lit := Literal Nat

def pairs {A : Type} (r : List A) : List (A × A) :=
  r.flatMap (fun x => r.map (x, ·))

def pairTable (rows : EdgeRows) : List Pair := rows.flatMap pairs

def disagrees {A : Type} (a : A → Bool) (p : A × A) : Bool := a p.1 != a p.2

def score {A : Type} (a : A → Bool) (ps : List (A × A)) : Nat :=
  ps.countP (disagrees a)

private theorem sum_by_flag {A : Type} (a : A → Bool) (r : List A) (on off : Nat) :
    (r.map fun x => if a x then on else off).sum =
      r.countP a * on + r.countP (fun x => !a x) * off := by
  induction r with
  | nil => simp
  | cons x tail ih =>
    cases bit : a x <;> simp [bit,ih,Nat.succ_mul] <;> omega

theorem row_score {A : Type} (a : A → Bool) (r : List A) :
    score a (pairs r) = 2 * r.countP a * r.countP (fun x => !a x) := by
  unfold score pairs
  rw [List.countP_flatMap]
  have per (x : A) :
      (r.map (x, ·)).countP (disagrees a) =
        if a x then r.countP (fun y => !a y) else r.countP a := by
    rw [List.countP_map]
    cases bit : a x <;> simp [Function.comp_def,disagrees,bit]
  simp only [Function.comp_def,per,sum_by_flag]
  ring

def AllMixed (rows : EdgeRows) (a : Nat → Bool) : Prop :=
  ∀ r ∈ rows, (∃ v ∈ r, a v = true) ∧ (∃ v ∈ r, a v = false)

def TripleRows (rows : EdgeRows) : Prop := ∀ r ∈ rows, r.length = 3

private theorem row_cap {r : List Nat} (width : r.length = 3) (a : Nat → Bool) :
    score a (pairs r) ≤ 4 := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [score,pairs,disagrees,hx,hy,hz]

private theorem row_full {r : List Nat} (width : r.length = 3) (a : Nat → Bool) :
    score a (pairs r) = 4 ↔ (∃ v ∈ r, a v = true) ∧ (∃ v ∈ r, a v = false) := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [score,pairs,disagrees,hx,hy,hz]

theorem full_score {rows : EdgeRows} (width : TripleRows rows) (a : Nat → Bool) :
    score a (pairTable rows) = 4 * rows.length ↔ AllMixed rows a := by
  induction rows with
  | nil => simp [score,pairTable,AllMixed]
  | cons r tail ih =>
    have rn : r.length = 3 := width r List.mem_cons_self
    have tn : TripleRows tail := fun w hw => width w (List.mem_cons_of_mem _ hw)
    have upper : score a (pairTable tail) ≤ 4 * tail.length := by
      clear ih width rn r
      unfold TripleRows at tn
      induction tail with
      | nil => simp [score,pairTable]
      | cons q qs ih =>
        have one := row_cap (tn q List.mem_cons_self) a
        have rem := ih (fun w hw => tn w (List.mem_cons_of_mem _ hw))
        simpa only [pairTable,score,List.flatMap_cons,List.countP_append,List.length_cons,Nat.mul_succ]
          using (show score a (pairs q) + score a (pairTable qs) ≤ 4*qs.length+4 by omega)
    have head := row_cap rn a
    rw [show score a (pairTable (r :: tail)) = score a (pairs r) + score a (pairTable tail) by
      simp [score,pairTable]]
    constructor
    · intro eq q hq
      have one : score a (pairs r) = 4 := by simp only [List.length_cons,Nat.mul_succ] at eq; omega
      have rem : score a (pairTable tail) = 4*tail.length := by
        simp only [List.length_cons,Nat.mul_succ] at eq
        omega
      rcases List.mem_cons.mp hq with rfl | used
      · exact (row_full rn a).mp one
      · exact (ih tn).mp rem q used
    · intro good
      have one := (row_full rn a).mpr (good _ List.mem_cons_self)
      have rem := (ih tn).mpr (fun q hq => good q (List.mem_cons_of_mem _ hq))
      simp [one,rem,Nat.mul_succ,Nat.add_comm]

private theorem pairTable_size {rows : EdgeRows} (width : TripleRows rows) :
    (pairTable rows).length = 9*rows.length := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    obtain ⟨x,y,z,eq⟩ := List.length_eq_three.mp (width r List.mem_cons_self)
    have later := ih (fun q hq => width q (List.mem_cons_of_mem _ hq))
    change (pairs r ++ pairTable tail).length = _
    have nine : (pairs r).length = 9 := by rw [eq]; rfl
    simp [nine,later,Nat.mul_succ,Nat.add_comm]

theorem same_pair_counts {rows next : EdgeRows} (lhs : TripleRows rows) (rhs : TripleRows next)
    (counts : ∀ p, (pairTable rows).count p = (pairTable next).count p) (a : Nat → Bool) :
    AllMixed rows a ↔ AllMixed next a := by
  have same : (pairTable rows).Perm (pairTable next) := List.perm_iff_count.mpr counts
  have lengths := same.length_eq
  rw [pairTable_size lhs,pairTable_size rhs] at lengths
  have card : rows.length = next.length := by omega
  rw [← full_score lhs a,← full_score rhs a,card]
  unfold score
  rw [same.countP_eq]

def litPairs (factors : CNF Nat) : List (Lit × Lit) := factors.flatMap pairs

def namesOf (p : Lit × Lit) : Pair := (p.1.1,p.2.1)

def sameSign (p : Lit × Lit) : Bool := p.1.2 == p.2.2

def positive (p : List (Lit × Lit)) : List Pair := (p.filter sameSign).map namesOf

def negative (p : List (Lit × Lit)) : List Pair := (p.filter fun q => !(sameSign q)).map namesOf

private theorem signed_score (a : Nat → Bool) (ps : List (Lit × Lit)) :
    score (fun l => l.eval a) ps + score a (negative ps) =
      score a (positive ps) + (negative ps).length := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨⟨x,b⟩,⟨y,c⟩⟩ := p
    cases hx : a x <;> cases hy : a y <;> cases b <;> cases c <;>
      simp [score,negative,positive,namesOf,sameSign,disagrees,Literal.eval,hx,hy]
        at ih ⊢ <;> omega

def budget (factors : CNF Nat) : Nat := (litPairs factors).length

private theorem budget_eq (factors : CNF Nat) :
    budget factors = (factors.map fun r => r.length * r.length).sum := by
  simp [budget,litPairs,List.length_flatMap,pairs]

private theorem factor_bound (a : Nat → Bool) (factors : CNF Nat) :
    2 * score (fun l => l.eval a) (litPairs factors) ≤ budget factors := by
  simp only [budget_eq]
  induction factors with
  | nil => simp [score,litPairs]
  | cons r tail ih =>
    have row : 2 * score (fun l : Lit => l.eval a) (pairs r) ≤ r.length * r.length := by
      rw [row_score]
      have len := List.length_eq_countP_add_countP (fun l : Lit => l.eval a) (l := r)
      have sq := sq_nonneg ((r.countP (fun l : Lit => l.eval a) : ℤ) -
        (r.countP (fun l : Lit => !(l.eval a)) : ℤ))
      exact_mod_cast (show (2 : ℤ) * (2 * (r.countP (fun l : Lit => l.eval a) : ℤ) *
          (r.countP (fun l : Lit => !(l.eval a)) : ℤ)) ≤ ((r.length : ℤ)*(r.length : ℤ)) by
        have form : (r.length : ℤ) = (r.countP (fun l : Lit => l.eval a) : ℤ) +
            (r.countP (fun l : Lit => !(l.eval a)) : ℤ) := by
          simpa only [Nat.cast_add,decide_not,Bool.decide_coe] using (congrArg (fun n : Nat => (n : ℤ)) len)
        rw [form]
        nlinarith)
    simp only [litPairs,score,List.flatMap_cons,List.countP_append,List.map_cons,List.sum_cons] at *
    omega

def different (p : Pair) : Bool := p.1 != p.2

def dominates (d : Nat) (src neg pos : List Pair) : Bool :=
  ((src ++ neg).filter different).dedup.all
    (fun k => decide (d * src.count k + neg.count k ≤ pos.count k))

private theorem score_distinct (a : Nat → Bool) (ps : List Pair) :
    score a (ps.filter different) = score a ps := by
  rw [score,score,List.countP_filter]
  apply List.countP_congr
  rintro ⟨x,y⟩ _
  by_cases eq : x = y <;> simp [different,disagrees,eq]

private theorem count_expanded {k : Pair} (d : Nat) (ps : List Pair) :
    ((List.replicate d ps).flatten).count k = d * ps.count k := by
  induction d with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

private theorem score_expanded (a : Nat → Bool) (d : Nat) (ps : List Pair) :
    score a (List.replicate d ps).flatten = d * score a ps := by
  induction d with
  | zero => simp [score]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,show score a (ps ++ (List.replicate n ps).flatten) =
        score a ps + score a (List.replicate n ps).flatten by simp [score],ih,Nat.succ_mul,Nat.add_comm]

theorem dominates_score {d : Nat} {src neg pos : List Pair} (yes : dominates d src neg pos = true)
    (a : Nat → Bool) : d * score a src + score a neg ≤ score a pos := by
  let demand := (List.replicate d src).flatten ++ neg
  have sub : List.Subperm (demand.filter different) pos := by
    apply List.subperm_ext_iff.mpr
    intro k hk
    have neq := (List.mem_filter.mp hk).2
    have hit : k ∈ src ++ neg := by
      rcases List.mem_append.mp (List.mem_filter.mp hk).1 with before | after
      · obtain ⟨_,listed,inside⟩ := List.mem_flatten.mp before
        obtain ⟨_,eq⟩ := List.mem_replicate.mp listed
        exact List.mem_append_left _ (eq ▸ inside)
      · exact List.mem_append_right _ after
    rw [List.count_filter neq]
    rw [show demand = (List.replicate d src).flatten ++ neg from rfl,List.count_append,count_expanded]
    exact of_decide_eq_true (List.all_eq_true.mp yes k (List.mem_dedup.mpr
      (List.mem_filter.mpr ⟨hit,neq⟩)))
  obtain ⟨middle,perm,inc⟩ := sub
  have lower : score a (demand.filter different) ≤ score a pos := by
    unfold score
    rw [← perm.countP_eq (disagrees a)]
    simpa only [List.countP_eq_length_filter] using (inc.filter (disagrees a)).length_le
  rw [score_distinct] at lower
  have eq : score a demand = d * score a src + score a neg := by
    have extend : score a demand = score a (List.replicate d src).flatten + score a neg := by
      simp [demand,score]
    rw [extend,score_expanded]
  exact eq ▸ lower

/-- Check a scaled upper bound without expanding the scale in the executable comparison. -/
def check (rows : EdgeRows) (d : Nat) (factors : CNF Nat) : Bool :=
  let ps := litPairs factors
  let neg := negative ps
  let src := pairTable rows
  dominates d src neg (positive ps) && decide (budget factors < 2 * (d * (4 * rows.length) + neg.length))

theorem check_refutes {rows : EdgeRows} {d : Nat} {factors : CNF Nat}
    (width : TripleRows rows) (yes : check rows d factors = true) :
    ¬ ∃ a, AllMixed rows a := by
  rintro ⟨a,good⟩
  let ps := litPairs factors
  have hit : dominates d (pairTable rows) (negative ps) (positive ps) = true ∧
      budget factors < 2 * (d * (4 * rows.length) + (negative ps).length) := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using yes
  have count := dominates_score hit.1 a
  rw [(full_score width a).mpr good] at count
  have total := signed_score a ps
  have cap := factor_bound a factors
  change 2 * score (fun l : Lit => l.eval a) ps ≤ budget factors at cap
  omega


def opposite (r : Clause Nat) : Clause Nat := r.map Unate.flip

def usable (f : CNF Nat) (r : Clause Nat) : Bool :=
  decide (r.length = 3) && r.all Prod.snd && AffineCertificate.covers f (opposite r)

def recover (f : CNF Nat) : EdgeRows :=
  (f.filter (usable f)).map (List.map Prod.fst)

theorem recover_width (f : CNF Nat) : TripleRows (recover f) := by
  intro r used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  have test := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hq).2
  have three : q.length = 3 := of_decide_eq_true ((Bool.and_eq_true _ _).mp test.1).1
  simpa using three

theorem recover_mixed {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    AllMixed (recover f) a := by
  intro r used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨inF,test⟩ := List.mem_filter.mp hq
  obtain ⟨front,cover⟩ := (Bool.and_eq_true _ _).mp test
  have uniform := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp front).2
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model q inF)
  obtain ⟨k,hk,no⟩ := (Clause.eval_eq_true_iff ..).mp (AffineCertificate.covers_sound model cover)
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hk
  refine ⟨⟨l.1,List.mem_map_of_mem hl,yes.trans (uniform l hl)⟩,m.1,List.mem_map_of_mem hm,?_⟩
  rcases m with ⟨v,b⟩
  have bit : b = true := uniform _ hm
  simpa [Unate.flip,bit] using no

theorem encodedRows_exact (rows : EdgeRows) (a : Nat → Bool) :
    (NAE.encodeRows rows).eval a = true ↔ AllMixed rows a := by
  rw [NAE.encodeRows_coloring]
  constructor
  · intro color r hr
    obtain ⟨x,hx,y,hy,on,off⟩ := color _ (NAE.mem_edgesOf.mpr ⟨r,hr,rfl⟩)
    exact ⟨⟨x,List.mem_toFinset.mp hx,on⟩,y,List.mem_toFinset.mp hy,off⟩
  · intro color e he
    obtain ⟨r,hr,rfl⟩ := NAE.mem_edgesOf.mp he
    obtain ⟨⟨x,hx,on⟩,⟨y,hy,off⟩⟩ := color r hr
    exact ⟨x,List.mem_toFinset.mpr hx,y,List.mem_toFinset.mpr hy,on,off⟩

def checkCNF (f : CNF Nat) (scale : Nat) (factors : CNF Nat) : Bool :=
  check (recover f) scale factors

theorem checkCNF_refutes {f : CNF Nat} {scale : Nat} {factors : CNF Nat}
    (hit : checkCNF f scale factors = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  exact check_refutes (recover_width f) hit ⟨a,recover_mixed model⟩

def vertexNames (rows : EdgeRows) : List Nat := rows.flatten.dedup

def oneScope (rows : EdgeRows) : CNF Nat :=
  [(vertexNames rows).map (·,true)]

def topology (rows : EdgeRows) : List ParityReach.Edge :=
  (((pairTable rows).filter different).dedup).map (fun p => (p.1,p.2,false))

def componentScope (names : List Nat) (edges : List ParityReach.Edge) (v : Nat) : Clause Nat :=
  let marks := ParityReach.anchored (edges,[(v,false)])
  (names.filter fun w => marks.contains (w,false)).map (·,true)

def componentScopes (rows : EdgeRows) : CNF Nat :=
  let names := vertexNames rows
  let edges := topology rows
  (names.map (componentScope names edges)).dedup

def reject (f : CNF Nat) : Bool :=
  let rows := recover f
  check rows 1 (oneScope rows)

theorem reject_sound {f : CNF Nat} (hit : reject f = true) : ¬ f.Satisfiable :=
  checkCNF_refutes hit

def rejectFactored (f : CNF Nat) : Bool :=
  let rows := recover f
  check rows 1 (componentScopes rows)

theorem rejectFactored_sound {f : CNF Nat} (hit : rejectFactored f = true) : ¬ f.Satisfiable :=
  checkCNF_refutes hit

def rejectWithSaturation (f : CNF Nat) : Bool :=
  (reject f || rejectFactored f) || ProjectionWidth.AffinePairSaturation.reject f

theorem rejectWithSaturation_sound {f : CNF Nat} (hit : rejectWithSaturation f = true) :
    ¬ f.Satisfiable :=
  ((Bool.or_eq_true _ _).mp hit).elim
    (fun added => ((Bool.or_eq_true _ _).mp added).elim reject_sound rejectFactored_sound)
    ProjectionWidth.AffinePairSaturation.reject_sound

theorem rejectWithSaturation_retains {f : CNF Nat}
    (hit : ProjectionWidth.AffinePairSaturation.reject f = true) : rejectWithSaturation f = true :=
  (Bool.or_eq_true _ _).mpr (Or.inr hit)

end CanonicalResidual.NAE.GlobalCut
