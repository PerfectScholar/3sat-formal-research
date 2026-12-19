import ResidualImplicationSyndromeBinary
import ResidualPairProjectionSupportSynthesis

namespace CanonicalResidual.ImplicationSyndrome.Binary

open Cslib.Logic.PL
open ParityMajorityCover (BitField Vector Word)
open CanonicalResidual.AffineBinaryCover (readBits)
open PairProjectionSupport (lists mem_lists)

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pinList (f : CNF ι) (base : Word ι) (seeds : List ι) : CNF ι :=
  f ++ seeds.map fun v => [(v,!base v)]

def Compatible (f : CNF ι) (base : Word ι) (seeds : List ι) : Prop :=
  ∃ a : Word ι, f.eval a = true ∧ ∀ v ∈ seeds, a v = !base v

def SatOracle (sat : CNF ι → Bool) : Prop :=
  ∀ f, (∀ r ∈ f, r.length ≤ 2) → (sat f = true ↔ f.Satisfiable)

omit [Fintype ι] [DecidableEq ι] in
theorem pinList_exact (f : CNF ι) (base a : Word ι) (seeds : List ι) :
    (pinList f base seeds).eval a = true ↔ f.eval a = true ∧ ∀ v ∈ seeds, a v = !base v := by
  have pins : CNF.eval a (seeds.map fun v => [(v,!base v)]) = true ↔
      ∀ v ∈ seeds, a v = !base v := by
    simp [CNF.eval_eq_true_iff,Clause.eval_cons,Literal.eval]
  rw [pinList,CNF.eval_append,Bool.and_eq_true,pins]

omit [Fintype ι] [DecidableEq ι] in
theorem pinList_width {f : CNF ι} (width : ∀ r ∈ f,r.length ≤ 2) (base : Word ι) (seeds : List ι) :
    ∀ r ∈ pinList f base seeds, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with old | pinned
  · exact width r old
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp pinned
    change 1 ≤ 2
    decide

def materialize (sat : CNF ι → Bool) (scope : List ι)
    (f : CNF ι) (base : Word ι) (seeds : List ι) : Option (List ι) :=
  let pinned := pinList f base seeds
  if sat pinned then
    some (scope.filter fun v =>
      if sat (pinned ++ [[(v,base v)]]) then base v else !base v)
  else none

omit [Fintype ι] [DecidableEq ι] in
theorem materialize_exact {sat : CNF ι → Bool} (oracle : SatOracle sat)
    (scope : List ι) {f : CNF ι} (width : ∀ r ∈ f,r.length ≤ 2)
    {base : Word ι} (seeds : List ι) :
    (materialize sat scope f base seeds).isSome = true ↔ Compatible f base seeds := by
  have reads : sat (pinList f base seeds) = true ↔ Compatible f base seeds :=
    (oracle _ (pinList_width width base seeds)).trans (exists_congr (fun _ => pinList_exact ..))
  simp only [materialize]
  cases h : sat (pinList f base seeds) <;> simp [reads.symm,h]

theorem materialize_model {sat : CNF ι → Bool} (oracle : SatOracle sat)
    (scope : List ι) (complete : ∀ i, i ∈ scope) {f : CNF ι} (width : ∀ r ∈ f,r.length ≤ 2)
    {base : Word ι} (anchor : f.eval base = true) {seeds : List ι} {table : List ι}
    (answer : materialize sat scope f base seeds = some table) :
    (fun v => table.contains v) = changeOn base (closure (rules f base) seeds.toFinset) ∧
      f.eval (changeOn base (closure (rules f base) seeds.toFinset)) = true := by
  classical
  let p := pinList f base seeds
  have narrow := pinList_width width base seeds
  have yes : sat p = true := by
    by_contra no
    have off : sat p = false := Bool.eq_false_iff.mpr no
    simp [materialize,p,off] at answer
  obtain ⟨a,ha⟩ := (oracle p narrow).mp yes
  obtain ⟨live,seedPins⟩ := (pinList_exact f base a seeds).mp ha
  let M : Finset ι := Finset.univ.filter fun i => a i ≠ base i
  have values : changeOn base M = a := by
    funext v
    by_cases eq : a v = base v
    · exact (change_outside (by simp [M,eq])).trans eq.symm
    · rw [change_inside (show v ∈ M by simp [M,eq])]
      cases av : a v <;> cases bv : base v <;> simp_all
  let C := closure (rules f base) seeds.toFinset
  have subset : C ⊆ M := by
    intro v hv
    obtain ⟨u,hu,path⟩ := mem_closure.mp hv
    have on : a v = !base v := CNF.eval_of_reach live path (seedPins u (List.mem_toFinset.mp hu))
    simp [M,on]
  have coreModel : f.eval (changeOn base C) = true :=
    model_down width anchor (values.symm ▸ live) subset (closure_closed (rules f base) seeds.toFinset)
  have pinsCore : p.eval (changeOn base C) = true := (pinList_exact f base _ seeds).mpr
    ⟨coreModel,fun v hv => change_inside (mem_closure.mpr
      ⟨v,List.mem_toFinset.mpr hv,(rules f base).refl v⟩)⟩
  have tableEq : table = scope.filter (fun v =>
      if sat (p ++ [[(v,base v)]]) then base v else !base v) := by
    simpa [materialize,p,yes] using answer.symm
  refine ⟨?_,coreModel⟩
  funext v
  have trialWidth : ∀ r ∈ p ++ [[(v,base v)]], r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with old | added
    · exact narrow r old
    · obtain rfl : r = [(v,base v)] := by simpa using added
      change 1 ≤ 2
      decide
  have test : sat (p ++ [[(v,base v)]]) = true ↔ v ∉ C := by
    rw [oracle _ trialWidth]
    constructor
    · rintro ⟨b,hb⟩ inside
      have parts : p.eval b = true ∧ CNF.eval b [[(v,base v)]] = true := by
        simpa only [CNF.eval_append,Bool.and_eq_true] using hb
      obtain ⟨ok,pins⟩ := (pinList_exact f base b seeds).mp parts.1
      have point : b v = base v := by
        simpa [CNF.eval_cons,Clause.eval_cons,Literal.eval] using parts.2
      obtain ⟨u,hu,reach⟩ := mem_closure.mp inside
      have flipped' := CNF.eval_of_reach ok reach (pins u (List.mem_toFinset.mp hu))
      change b v = !base v at flipped'
      cases bv : base v <;> simp_all
    · intro off
      refine ⟨changeOn base C,?_⟩
      have point := change_outside (base := base) off
      simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,pinsCore,point]
  rw [tableEq]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.mem_filter]
  by_cases inside : v ∈ C
  · have no : sat (p ++ [[(v,base v)]]) = false :=
      Bool.eq_false_iff.mpr fun yes' => (test.mp yes') inside
    simp [complete v,no,change_inside (base := base) inside,C]
  · have yes' := test.mpr inside
    simp [complete v,yes',change_outside (base := base) inside,C]

def search (k : Nat) (sat : CNF ι → Bool) (scope : List ι)
    (f : CNF ι) (base : Word ι) (accept : Word ι → Bool) : Bool :=
  (lists k scope).any fun seeds =>
    match materialize sat scope f base seeds with
    | none => false
    | some table => accept (fun v => table.contains v)

theorem search_exact {sat : CNF ι → Bool} (oracle : SatOracle sat)
    (scope : List ι) (complete : ∀ i, i ∈ scope) {f : CNF ι} (width : ∀ r ∈ f,r.length ≤ 2)
    {base : Word ι} (anchor : f.eval base = true) {k : Nat}
    (observe : Vector ι →ₗ[BitField] Vector (Fin k)) (target : Vector (Fin k))
    (accept : Word ι → Bool) (check : ∀ a, accept a = true ↔ observe (readBits a) = target) :
    search k sat scope f base accept = true ↔
      ∃ a : Word ι, f.eval a = true ∧ observe (readBits a) = target := by
  classical
  simp only [search,List.any_eq_true]
  rw [binary_signature_exact width anchor observe target]
  constructor
  · rintro ⟨s,hs,pass⟩
    cases ans : materialize sat scope f base s with
    | none => simp [ans] at pass
    | some table =>
      obtain ⟨values,inside⟩ := materialize_model oracle scope complete width anchor ans
      have yes : accept (fun v => table.contains v) = true := by simpa [ans] using pass
      refine ⟨s.toFinset,(List.toFinset_card_le s).trans ((mem_lists k scope s).mp hs).1,inside,?_⟩
      rw [← values]
      exact (check _).mp yes
  · rintro ⟨s,small,yes,value⟩
    let seeds := s.toList
    have mem : seeds ∈ lists k scope := (mem_lists k scope seeds).mpr
      ⟨by simpa [seeds] using small,fun v _ => complete v⟩
    have setEq : seeds.toFinset = s := by simp [seeds]
    have compatible : Compatible f base seeds := by
      refine ⟨changeOn base (closure (rules f base) s),yes,fun v hv => change_inside ?_⟩
      exact mem_closure.mpr ⟨v,Finset.mem_toList.mp hv,(rules f base).refl v⟩
    have some := (materialize_exact oracle scope width seeds).mpr compatible
    cases ans : materialize sat scope f base seeds with
    | none => simp [ans] at some
    | some table =>
      have values := (materialize_model oracle scope complete width anchor ans).1
      refine ⟨seeds,mem,?_⟩
      rw [ans]
      change accept (fun v => table.contains v) = true
      rw [check,values,setEq]
      exact value

omit [Fintype ι] [DecidableEq ι] in
theorem candidate_count (k : Nat) (scope : List ι) :
    (lists k scope).length ≤ (scope.length + 1)^k := by
  induction k with
  | zero => simp [lists]
  | succ k ih =>
    have rows : (scope.flatMap (fun a => (lists k scope).map (a :: ·))).length =
        scope.length * (lists k scope).length := by
      simp [List.length_flatMap,List.length_map,List.sum_replicate]
    rw [lists,List.length_cons,rows,pow_succ]
    have positive : 0 < (scope.length+1)^k := by positivity
    have pos : 1 ≤ (scope.length+1)^k := by omega
    calc
      _ ≤ scope.length * (scope.length+1)^k + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ _ := by rw [Nat.mul_succ,mul_comm scope.length]; exact Nat.add_le_add_left pos _

end CanonicalResidual.ImplicationSyndrome.Binary
