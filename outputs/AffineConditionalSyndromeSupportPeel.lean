import AffineConditionalSyndromeMatchedFibreNative

/-! Small variable scopes can be removed uniformly in the polarity offset at every occurrence. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.SupportPeel

open Cslib Cslib.Logic.PL MatchedFibre
open scoped BigOperators

abbrev Row := Clause Nat × Nat
abbrev Rows := List Row

def scope (c : Clause Nat) : List Nat := (c.map Prod.fst).dedup

def pins (s : List Nat) (c : Clause Nat) : List Nat :=
  s.filter fun v => (c.map Prod.fst).contains v

def charge (n : Nat) : Nat := if n = 0 then 0 else if n = 1 then 4 else if n = 2 then 2 else 1

def costs (s : List Nat) (rs : Rows) : List Nat :=
  rs.map fun r => charge (pins s r.1).length

def eligible (s : List Nat) (rs : Rows) : Bool :=
  decide (s.length ≤ 3) && decide ((costs s rs).sum < 8)

def erase (s : List Nat) (rs : Rows) : Rows :=
  rs.filter fun r => (pins s r.1).isEmpty

def Model (d : Shift) (rs : Rows) (a : Nat → Bool) : Prop :=
  ∀ r ∈ rs, ∃ l k, (l,k) ∈ r.1.zipIdx ∧ a l.1 + d (r.2,k) = l.2

private theorem pins_mem (s : List Nat) (c : Clause Nat) (v : Nat) :
    v ∈ pins s c ↔ v ∈ s ∧ ∃ l ∈ c, l.1 = v := by
  simp [pins,List.mem_map]

private theorem pins_subset (s : List Nat) (c : Clause Nat) :
    (pins s c).toFinset ⊆ s.toFinset := by
  intro v hv
  exact List.mem_toFinset.mpr ((pins_mem s c v).mp (List.mem_toFinset.mp hv)).1

private theorem sum_costs (s : List Nat) (rs : Rows) :
    (costs s rs).sum = ∑ i : Fin rs.length, charge (pins s rs[i.val].1).length := by
  rw [← List.sum_ofFn]
  unfold costs
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem scope_assignment {s : List Nat} {rs : Rows} (unique : s.Nodup)
    (ok : eligible s rs = true) (d : Shift) :
    ∃ a : Nat → Bool, ∀ r ∈ rs, pins s r.1 ≠ [] →
      ∃ l k, (l,k) ∈ r.1.zipIdx ∧ l.1 ∈ s ∧ a l.1 + d (r.2,k) = l.2 := by
  classical
  let S := s.toFinset
  let names (i : Fin rs.length) := (pins s rs[i.val].1).toFinset
  let A := (↑S : Type) → Bool
  let assigned (x : A) (v : Nat) := if h : v ∈ S then x ⟨v,h⟩ else false
  let bad (i : Fin rs.length) : Finset A := Finset.univ.filter fun x =>
    (pins s rs[i.val].1 ≠ []) ∧
    ¬ ∃ l k, (l,k) ∈ rs[i.val].1.zipIdx ∧ l.1 ∈ s ∧
      assigned x l.1 + d (rs[i.val].2,k) = l.2
  have cap : s.length ≤ 3 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have budget : (costs s rs).sum < 8 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have cardS : S.card = s.length := List.toFinset_card_of_nodup unique
  have count (i : Fin rs.length) :
      (bad i).card * 2^(3-s.length) ≤ charge (pins s rs[i.val].1).length := by
    let q := pins s rs[i.val].1
    by_cases empty : q = []
    · have zero : bad i = ∅ := by ext x; simp [bad,← show q = pins s rs[i.val].1 from rfl,empty]
      simp [zero]
    let free := S \ names i
    let restrict (x : A) (v : (↑free : Type)) : Bool :=
      x ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩
    have fewer : (bad i).card ≤ Fintype.card ((↑free : Type) → Bool) := by
      rw [← Finset.card_univ]
      apply Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _)
      intro x hx y hy equal
      funext v
      by_cases shared : v.val ∈ names i
      · have inPins := (pins_mem _ _ _).mp (List.mem_toFinset.mp shared)
        obtain ⟨l,hl,hv⟩ := inPins.2
        obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp hl
        have occurs := List.mk_mem_zipIdx_iff_getElem?.mpr atK
        have nx := (Finset.mem_filter.mp hx).2.2
        have ny := (Finset.mem_filter.mp hy).2.2
        have inside : l.1 ∈ s := hv ▸ (List.mem_toFinset.mp v.property)
        have fx : x v + d (rs[i.val].2,k) ≠ l.2 := by
          intro eq
          apply nx
          exact ⟨l,k,occurs,inside,by simpa [hv,assigned,v.property] using eq⟩
        have fy : y v + d (rs[i.val].2,k) ≠ l.2 := by
          intro eq
          apply ny
          exact ⟨l,k,occurs,inside,by simpa [hv,assigned,v.property] using eq⟩
        revert fx fy
        cases x v <;> cases y v <;> cases d (rs[i.val].2,k) <;> cases l.2 <;> decide +kernel
      · exact congrFun equal ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,shared⟩⟩
    have cardPins : (names i).card = q.length := List.toFinset_card_of_nodup (unique.filter _)
    have sub : names i ⊆ S := pins_subset _ _
    have small : q.length ≤ s.length := by
      have bound := Finset.card_le_card sub
      rwa [cardPins,cardS] at bound
    have positive : 0 < q.length := List.length_pos_iff.mpr empty
    have power : Fintype.card ((↑free : Type) → Bool) = 2^(s.length-q.length) := by
      simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,free,
        Finset.card_sdiff_of_subset sub,cardPins,cardS]
    rw [power] at fewer
    exact (Nat.mul_le_mul_right _ fewer).trans (by
      rw [← pow_add]
      have exponent : s.length-q.length+(3-s.length) = 3-q.length := by omega
      rw [exponent]
      change 2^(3-q.length) ≤ charge q.length
      have bound := small.trans cap
      generalize q.length = k at positive bound ⊢
      interval_cases k <;> decide +kernel)
  have available : (Fintype.card A) * 2^(3-s.length) = 8 := by
    simp only [A,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,cardS,← pow_add]
    rw [show s.length+(3-s.length) = 3 by omega]
    decide
  by_contra no
  have covers : (Finset.univ : Finset A) ⊆ (Finset.univ : Finset (Fin rs.length)).biUnion bad := by
    intro x _
    have fails : ∃ i : Fin rs.length, x ∈ bad i := by
      by_contra misses
      apply no
      refine ⟨assigned x,fun r hr nonempty => ?_⟩
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hr
      have miss := fun hit : x ∈ bad ⟨j,hj⟩ => misses ⟨_,hit⟩
      exact Classical.byContradiction (fun noHit => miss
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [eq] using And.intro nonempty noHit⟩))
    obtain ⟨i,hi⟩ := fails
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have whole : Fintype.card A ≤ ∑ i,(bad i).card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card covers).trans Finset.card_biUnion_le
  have impossible : 8 ≤ (costs s rs).sum := by
    calc
      8 = (Fintype.card A)*2^(3-s.length) := available.symm
      _ ≤ (∑ i,(bad i).card)*2^(3-s.length) := Nat.mul_le_mul_right _ whole
      _ = ∑ i,(bad i).card*2^(3-s.length) := Finset.sum_mul ..
      _ ≤ _ := by rw [sum_costs]; exact Finset.sum_le_sum fun i _ => count i
  omega

theorem erase_model {s : List Nat} {rs : Rows} (unique : s.Nodup) (ok : eligible s rs = true)
    (d : Shift) : (∃ a, Model d (erase s rs) a) ↔ ∃ a, Model d rs a := by
  constructor
  · rintro ⟨a,solves⟩
    obtain ⟨localValue,can⟩ := scope_assignment unique ok d
    let out (v : Nat) := if v ∈ s then localValue v else a v
    refine ⟨out,fun r hr => ?_⟩
    by_cases empty : pins s r.1 = []
    · have kept : r ∈ erase s rs := List.mem_filter.mpr ⟨hr,by simp [empty]⟩
      obtain ⟨l,k,hl,sat⟩ := solves r kept
      have away : l.1 ∉ s := by
        intro hit
        have yes := (pins_mem s r.1 l.1).mpr ⟨hit,l,List.mem_iff_getElem?.mpr
          ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp hl⟩,rfl⟩
        simp [empty] at yes
      exact ⟨l,k,hl,by simpa [out,away] using sat⟩
    · obtain ⟨l,k,hl,here,sat⟩ := can r hr empty
      exact ⟨l,k,hl,by simpa [out,here] using sat⟩
  · rintro ⟨a,solves⟩
    exact ⟨a,fun r hr => solves r (List.mem_filter.mp hr).1⟩

def candidate (rs : Rows) (r : Row) : Bool :=
  !(scope r.1).isEmpty && eligible (scope r.1) rs

def select (rs : Rows) : Option Row := rs.find? (candidate rs)

def step (rs : Rows) : Rows :=
  (select rs).elim rs fun r => erase (scope r.1) rs

theorem step_sublist (rs : Rows) : (step rs).Sublist rs := by
  cases hs : select rs <;> simp only [step,hs,Option.elim_none,Option.elim_some]
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem step_model (rs : Rows) (d : Shift) : (∃ a, Model d (step rs) a) ↔ ∃ a, Model d rs a := by
  cases hs : select rs with
  | none => simp [step,hs]
  | some r =>
    have good : candidate rs r = true := List.find?_some (p := candidate rs) hs
    have ok : eligible (scope r.1) rs = true := (Bool.and_eq_true_iff.mp good).2
    exact (show (∃ a, Model d (step rs) a) ↔ ∃ a, Model d (erase (scope r.1) rs) a by
      rw [step,hs]; rfl).trans (erase_model (List.nodup_dedup _) ok d)

theorem step_descends {rs : Rows} {r : Row} (hs : select rs = some r) : (step rs).length < rs.length := by
  have used : r ∈ rs := List.mem_of_find?_eq_some (p := candidate rs) hs
  have good : candidate rs r = true := List.find?_some (p := candidate rs) hs
  have nonempty : scope r.1 ≠ [] := by
    have hit := (Bool.and_eq_true_iff.mp good).1
    simpa using hit
  have stays : pins (scope r.1) r.1 = scope r.1 := by
    apply List.filter_eq_self.mpr
    intro v hv
    simpa only [List.contains_iff_mem] using List.mem_dedup.mp hv
  rw [step,hs,Option.elim_some]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,used,by simpa [stays] using nonempty⟩

def close (rs : Rows) : Rows := step^[rs.length] rs

theorem close_sublist (rs : Rows) : (close rs).Sublist rs := by
  have stays (n : Nat) : (step^[n] rs).Sublist rs := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih
  exact stays _

theorem close_model (rs : Rows) (d : Shift) : (∃ a, Model d (close rs) a) ↔ ∃ a, Model d rs a := by
  have stays (n : Nat) : (∃ a, Model d (step^[n] rs) a) ↔ ∃ a, Model d rs a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_model,ih]
  exact stays _

theorem close_fixed (rs : Rows) : select (close rs) = none := by
  have stop (n : Nat) (rs : Rows) (fuel : rs.length ≤ n) : select (step^[n] rs) = none := by
    induction n generalizing rs with
    | zero =>
      have nil : rs = [] := List.length_eq_zero_iff.mp (by omega)
      simp [nil,select]
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      cases found : select rs with
      | none =>
        have eq : step rs = rs := by simp [step,found]
        simpa only [eq,Function.iterate_fixed eq] using found
      | some r =>
        have less := step_descends found
        exact ih (step rs) (by omega)
  exact stop _ _ le_rfl

open Occurrence

theorem syndrome_model (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (d : Shift) :
    (fun i => d (keyAt f i)) ∈ choices (marks f).length (variableBlocks f ++ clauseBlocks f) ↔
      ∃ a, Model d f.zipIdx a := by
  constructor
  · intro reaches
    obtain ⟨x,hx,y,hy,combined⟩ := (choices_append _ _ _).mp reaches
    obtain ⟨a,ax⟩ := (variables_exact f x).mp hx
    obtain ⟨pick,allowed,ay⟩ := (clauses_exact f y).mp hy
    refine ⟨a,fun r hr => ?_⟩
    obtain ⟨l,k,hl,pass⟩ := legal_witness.mp (List.mem_filter.mp (allowed r.1 r.2 hr)).2
    have mark : (r.2,k,l) ∈ marks f := mark_iff.mpr ⟨r.1,hr,hl⟩
    obtain ⟨j,hj,atMark⟩ := List.mem_iff_getElem.mp mark
    let i : Fin (marks f).length := ⟨j,hj⟩
    have shift := congrFun combined i
    change x i + y i = d (key (marks f)[i.val]) at shift
    rw [ax i,ay i,show (marks f)[i.val] = (r.2,k,l) from atMark] at shift
    change a l.1 + (pick r.2).getD k false = d (r.2,k) at shift
    refine ⟨l,k,hl,?_⟩
    rw [← shift,← pass]
    cases a l.1 <;> cases (pick r.2).getD k false <;> rfl
  · rintro ⟨a,valid⟩
    exact offset_assignment_realizes f width d a (fun c j hr => valid (c,j) hr)

theorem close_syndrome_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (d : Shift) :
    (fun i => d (keyAt f i)) ∈ choices (marks f).length (variableBlocks f ++ clauseBlocks f) ↔
      ∃ a, Model d (close f.zipIdx) a :=
  (syndrome_model f width d).trans (close_model f.zipIdx d).symm

def remaining (f : CNF Nat) : CNF Nat := (close f.zipIdx).map Prod.fst

theorem remaining_sublist (f : CNF Nat) : (remaining f).Sublist f := by
  simpa only [remaining,List.zipIdx_map_fst] using (close_sublist f.zipIdx).map Prod.fst

theorem zero_model (rs : Rows) : (∃ a, Model (fun _ => false) rs a) ↔ CNF.Satisfiable (rs.map Prod.fst) := by
  have zero (b : Bool) : b + false = b := by cases b <;> rfl
  refine exists_congr fun a => ?_
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro solves c hc
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,k,hl,agree⟩ := solves r used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_iff_getElem?.mpr
      ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp hl⟩,by simpa [Literal.eval,zero] using agree⟩
  · intro solves r used
    obtain ⟨l,hl,agree⟩ := (Clause.eval_eq_true_iff ..).mp (solves r.1 (List.mem_map_of_mem used))
    obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp hl
    exact ⟨l,k,List.mk_mem_zipIdx_iff_getElem?.mpr atK,by simpa [Literal.eval,zero] using agree⟩

theorem remaining_sat (f : CNF Nat) : (remaining f).Satisfiable ↔ f.Satisfiable := by
  rw [remaining,← zero_model,close_model,zero_model,List.zipIdx_map_fst]

theorem model_of_representatives (rs : Rows) (width : ∀ r ∈ rs, r.1.length ≤ 3)
    (matchable : HasRepresentatives (rs.map Prod.fst)) (d : Shift) : ∃ a, Model d rs a := by
  let g : CNF Nat := rs.map Prod.fst
  let shifted : Shift := fun p => d ((rs[p.1]?.getD ([],0)).2,p.2)
  have gw : ∀ c ∈ g, c.length ≤ 3 := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact width r hr
  have attained := representatives_realize_all gw matchable (fun i => shifted (keyAt g i))
  obtain ⟨a,ha⟩ := (syndrome_model g gw shifted).mp attained
  refine ⟨a,fun r hr => ?_⟩
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp hr
  have rowAt : g[j]? = some r.1 := by simp [g,List.getElem?_map,atJ]
  obtain ⟨l,k,hl,valid⟩ := ha (r.1,j) (List.mk_mem_zipIdx_iff_getElem?.mpr rowAt)
  exact ⟨l,k,hl,by simpa [shifted,atJ] using valid⟩

theorem remaining_representatives_full {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3)
    (matchable : HasRepresentatives (remaining f)) (z : Word (marks f).length) :
    z ∈ choices (marks f).length (variableBlocks f ++ clauseBlocks f) := by
  obtain ⟨d,agrees⟩ := offsets_cover f z
  rw [← funext agrees,close_syndrome_exact f width d]
  apply model_of_representatives _ ?_ matchable d
  intro r hr
  have used := (close_sublist f.zipIdx).subset hr
  exact width r.1 (by simpa using List.mem_map_of_mem (f := Prod.fst) used)

end BooleanWitnessAlgebra.Conditional.Syndrome.SupportPeel
