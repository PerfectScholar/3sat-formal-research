import ResidualScopeGuardAnchorChoice

/-! Encode a clause by the three possible cuts of a two-literal chain. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorChain (Lit links cuts)

abbrev Instance := CNF Nat × CNF Nat

def original (v : Nat) : Nat := 3*v
def first (i : Nat) : Nat := 3*i+1
def last (i : Nat) : Nat := 3*i+2

def carry (l : Lit) : Lit := (original l.1,l.2)

def singleton (v : Nat) : Clause Nat := [(original v,true)]
def selector (i : Nat) : Clause Nat := [(first i,true),(last i,true)]

def link (i : Nat) : Clause Nat := [(first i,false),(last i,true)]

def head (r : Clause Nat) : Lit := r.getD 0 (0,false)
def middle (r : Clause Nat) : Lit := r.getD 1 (0,false)
def tail (r : Clause Nat) : Lit := r.getD 2 (0,false)

def block (p : Clause Nat × Nat) : CNF Nat :=
  [link p.2, [(first p.2,false),carry (head p.1)],
    [(first p.2,true),(last p.2,false),carry (middle p.1)], [(last p.2,true),carry (tail p.1)]]

def chains (f : CNF Nat) : CNF Nat :=
  f.distinctVars.map singleton ++ (List.range f.length).map selector

def encode (f : CNF Nat) : Instance := (f.zipIdx.flatMap block,chains f)

def names (c : Clause Nat) : List Nat := c.map Prod.fst

def Local (cs : CNF Nat) (r : Clause Nat) : Prop :=
  (∃ c ∈ cs, names r ⊆ names c) ∨
  ∃ s ∈ cs, ∃ t ∈ cs, s.length = 1 ∧ t.length = 2 ∧
    names r ⊆ names s ++ names t ∧ (names r).countP (fun v => (names s).contains v) = 1

structure Shape (p : Instance) : Prop where
  width : ∀ r ∈ p.1, r.length ≤ 3
  chain_lengths : ∀ c ∈ p.2, c.length = 1 ∨ c.length = 2
  disjoint : (p.2.flatMap names).Nodup
  covers : p.1.distinctVars ⊆ p.2.flatMap names
  links_present : ∀ c ∈ p.2, links c ⊆ p.1
  row_local : ∀ r ∈ p.1, Local p.2 r

def Language : Set Instance := {p | Shape p ∧ p.1.Satisfiable}

private theorem original_ne_first (v i : Nat) : original v ≠ first i := by unfold original first; omega
private theorem original_ne_last (v i : Nat) : original v ≠ last i := by unfold original last; omega
private theorem first_ne_last (i j : Nat) : first i ≠ last j := by unfold first last; omega

theorem links_selector (i : Nat) : links (selector i) = [link i] := rfl

theorem encoding_size (f : CNF Nat) : (encode f).1.length = 4*f.length ∧
    (encode f).2.length = f.distinctVars.length + f.length ∧
    ((encode f).2.flatMap names).length = f.distinctVars.length + 2*f.length := by
  constructor
  · simp [encode,block,List.length_flatMap,Nat.mul_comm]
  · simp [encode,chains,names,singleton,selector,List.flatMap_map,List.length_flatMap,Nat.mul_comm]

theorem cut_product (f : CNF Nat) : (((encode f).2.map fun c => (cuts c).length).prod) =
    2^f.distinctVars.length * 3^f.length := by
  simp [encode,chains,cuts,singleton,selector,List.map_map,Function.comp_def,List.map_const',List.prod_replicate]

private theorem singleton_mem {f : CNF Nat} {v : Nat} (used : v ∈ f.distinctVars) : singleton v ∈ chains f :=
  List.mem_append_left _ (List.mem_map_of_mem used)

private theorem selector_mem {f : CNF Nat} {i : Nat} (used : i < f.length) : selector i ∈ chains f :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr used))

private theorem names_disjoint (f : CNF Nat) : ((chains f).flatMap names).Nodup := by
  have put : (f.distinctVars.map original).Nodup := f.nodup_distinctVars.map (by intro a b eq; unfold original at eq; omega)
  have localNames : ∀ i, ([first i,last i] : List Nat).Nodup := by
    intro i
    simp [first_ne_last]
  have double : ((List.range f.length).flatMap fun i => [first i,last i]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => localNames i,(List.nodup_range).imp ?_⟩
    intro i j different
    apply List.disjoint_left.mpr
    intro v h k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
    rcases h with rfl | rfl <;> rcases k with same | same
    · exact different (by unfold first at same; omega)
    · exact first_ne_last _ _ same
    · exact first_ne_last _ _ same.symm
    · exact different (by unfold last at same; omega)
  have left : ((f.distinctVars.map singleton).flatMap names) = f.distinctVars.map original := by
    induction f.distinctVars with
    | nil => rfl
    | cons v vs ih => simp [singleton,names,ih]
  rw [chains,List.flatMap_append,left,List.flatMap_map,List.nodup_append]
  refine ⟨put,double,?_⟩
  intro a ha b hb eq
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,_,hb⟩ := List.mem_flatMap.mp hb
  change b ∈ [first i,last i] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  exact hb.elim (fun h => original_ne_first v i (eq.trans h)) (fun h => original_ne_last v i (eq.trans h))

private theorem pick_three {r : Clause Nat} (shape : r.length = 3) : ∃ a b c : Lit, r = [a,b,c] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp at shape
  exact ⟨a,b,c,rfl⟩

private theorem original_in_singleton {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {l : Lit} (hl : l ∈ r) :
    singleton l.1 ∈ chains f := singleton_mem (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,hr,l.2,hl⟩))

private theorem single_local {f : CNF Nat} {i : Nat} {r : Clause Nat} {l : Lit} (hr : r ∈ f) (hl : l ∈ r)
    (inside : i < f.length) :
    Local (chains f) [(first i,false),carry l] ∧
    Local (chains f) [(first i,true),(last i,false),carry l] ∧
    Local (chains f) [(last i,true),carry l] := by
  have one := original_in_singleton hr hl
  have two := selector_mem (f := f) inside
  refine ⟨Or.inr ⟨_,one,_,two,rfl,rfl,?_,?_⟩,
          Or.inr ⟨_,one,_,two,rfl,rfl,?_,?_⟩,
          Or.inr ⟨_,one,_,two,rfl,rfl,?_,?_⟩⟩ <;>
    simp [names,singleton,selector,carry,List.cons_subset,original_ne_first,original_ne_last,Ne.symm]

theorem encode_shape {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) : Shape (encode f) := by
  have localScope : ∀ r ∈ (encode f).1, Local (chains f) r := by
    intro c hc
    obtain ⟨⟨r,i⟩,used,emitted⟩ := List.mem_flatMap.mp hc
    have inside := List.snd_lt_of_mem_zipIdx used
    have hr := List.fst_mem_of_mem_zipIdx used
    obtain ⟨a,b,d,rfl⟩ := pick_three (shape r hr)
    simp only [block,head,middle,tail,List.getD_cons_zero,List.getD_cons_succ,List.mem_cons,List.not_mem_nil,or_false] at emitted
    rcases emitted with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨selector i,selector_mem inside,by simp [names,link,selector]⟩
    · exact (single_local hr (show a ∈ [a,b,d] by simp) inside).1
    · exact (single_local hr (show b ∈ [a,b,d] by simp) inside).2.1
    · exact (single_local hr (show d ∈ [a,b,d] by simp) inside).2.2
  refine ⟨?_,?_,names_disjoint f,?_,?_,localScope⟩
  · intro r used
    obtain ⟨⟨c,i⟩,_,hr⟩ := List.mem_flatMap.mp used
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [link]
  · intro c used
    rcases List.mem_append.mp used with fromSource | fromSelector
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp fromSource
      exact Or.inl rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp fromSelector
      exact Or.inr rfl
  · intro v hv
    obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    have inside : v ∈ names r := List.mem_map_of_mem (f := Prod.fst) hit
    rcases localScope r hr with ⟨c,seen,sub⟩ | ⟨s,seen,t,seen',_,_,sub,_⟩
    · exact List.mem_flatMap.mpr ⟨c,seen,sub inside⟩
    · exact (List.mem_append.mp (sub inside)).elim (fun h => List.mem_flatMap.mpr ⟨s,seen,h⟩)
        (fun h => List.mem_flatMap.mpr ⟨t,seen',h⟩)
  · intro c used r hr
    rcases List.mem_append.mp used with fromSource | fromSelector
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp fromSource
      exact (List.not_mem_nil hr).elim
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp fromSelector
      rw [links_selector,List.mem_singleton] at hr
      subst r
      have inside := List.mem_range.mp hi
      have inZip : (f[i],i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside)
      exact List.mem_flatMap.mpr ⟨_,inZip,List.mem_cons_self⟩

def restrict (a : Nat → Bool) (v : Nat) : Bool := a (original v)

theorem block_exact (a : Nat → Bool) (x y z : Lit) (i : Nat) :
    (block ([x,y,z],i)).eval a = true ↔
      match a (first i),a (last i) with
      | true,true => x.eval (restrict a) = true
      | false,true => y.eval (restrict a) = true
      | false,false => z.eval (restrict a) = true
      | true,false => False := by
  cases h : a (first i) <;> cases k : a (last i) <;>
    simp [block,link,head,middle,tail,carry,restrict,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,k]

private def extend (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  let r := f.getD (v/3) []
  if v%3 = 0 then a (v/3) else
  if v%3 = 1 then (head r).eval a else (head r).eval a || (middle r).eval a

private theorem extend_original (f : CNF Nat) (a : Nat → Bool) : restrict (extend f a) = a := by
  funext v
  have q : original v / 3 = v := by unfold original; omega
  have k : original v % 3 = 0 := by unfold original; omega
  simp [restrict,extend,q,k]

private theorem extend_selectors {f : CNF Nat} {r : Clause Nat} {i : Nat} (present : (r,i) ∈ f.zipIdx) (a : Nat → Bool) :
    extend f a (first i) = (head r).eval a ∧
    extend f a (last i) = ((head r).eval a || (middle r).eval a) := by
  have atRow : f[i]?.getD [] = r := by rw [List.mem_zipIdx_iff_getElem?.mp present]; rfl
  have fq : first i / 3 = i := by unfold first; omega
  have fk : first i % 3 = 1 := by unfold first; omega
  have lq : last i / 3 = i := by unfold last; omega
  have lk : last i % 3 = 2 := by unfold last; omega
  simp [extend,fq,fk,lq,lk,atRow]

theorem encode_model {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b, (encode f).1.eval b = true ∧ restrict b = a := by
  constructor
  · intro model
    refine ⟨extend f a,?_,extend_original f a⟩
    apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    rintro ⟨r,i⟩ present
    have hr := List.fst_mem_of_mem_zipIdx present
    obtain ⟨x,y,z,rfl⟩ := pick_three (shape r hr)
    have yes := (CNF.eval_eq_true_iff ..).mp model _ hr
    have phases := extend_selectors present a
    rw [block_exact,phases.1,phases.2,extend_original]
    simp only [head,middle,List.getD_cons_zero,List.getD_cons_succ]
    cases hx : x.eval a with
    | true => rfl
    | false =>
      cases hy : y.eval a with
      | true => rfl
      | false =>
        simpa only [Clause.eval_cons,Clause.eval_nil,hx,hy,Bool.false_or,Bool.or_false] using yes
  · rintro ⟨b,model,rfl⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,located⟩ := List.mem_iff_getElem?.mp hr
    have present : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr located
    obtain ⟨x,y,z,rfl⟩ := pick_three (shape r hr)
    have verified := (block_exact ..).mp ((CNF.eval_flatMap_eq_true_iff ..).mp model _ present)
    cases h : b (first i) <;> cases k : b (last i) <;>
      simp_all [Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

theorem encode_satisfiable {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) :
    (encode f).1.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨restrict b,(encode_model shape (restrict b)).mpr ⟨b,hb,rfl⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := (encode_model shape a).mp ha
    exact ⟨b,hb⟩

def rejectInstance : Instance := ([[(0,true)],[(0,false)]],[[(0,true)]])

theorem reject_shape : Shape rejectInstance := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · intro c hc r hr
    obtain rfl := List.mem_singleton.mp hc
    exact (List.not_mem_nil hr).elim
  · intro r hr
    apply Or.inl
    refine ⟨[(0,true)],by simp [rejectInstance],?_⟩
    simp only [rejectInstance,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> exact List.Subset.refl _

theorem reject_unsatisfiable : ¬ rejectInstance.1.Satisfiable := by
  rintro ⟨a,yes⟩
  cases h : a 0 <;> simp [rejectInstance,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h] at yes

def reduce (f : CNF Nat) : Instance := if EUThreeSAT.syntaxCheck f then encode f else rejectInstance

theorem reduce_shape (f : CNF Nat) : Shape (reduce f) := by
  unfold reduce
  split
  · rename_i checked
    exact encode_shape fun r hr => ((EUThreeSAT.syntaxCheck_iff f).mp checked r hr).1
  · exact reject_shape

theorem reduce_exact (f : CNF Nat) : reduce f ∈ Language ↔ f ∈ EUThreeSAT := by
  change (Shape (reduce f) ∧ (reduce f).1.Satisfiable) ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  rw [and_iff_right (reduce_shape f)]
  cases checked : EUThreeSAT.syntaxCheck f with
  | false =>
    have absent : ¬ f.IsExactThreeDistinct := fun h => Bool.false_ne_true (checked.symm.trans ((EUThreeSAT.syntaxCheck_iff f).mpr h))
    simp [reduce,checked,absent,reject_unsatisfiable]
  | true =>
    have ready := (EUThreeSAT.syntaxCheck_iff f).mp checked
    simp [reduce,checked,ready,encode_satisfiable (fun r hr => (ready r hr).1)]

end CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains
