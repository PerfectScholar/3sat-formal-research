import ResidualPhaseRelativeBorderPortChainRowPair
import ResidualPhaseChoicePairExact

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open BinaryInterface (FeasiblePrepared)
open ProjectedPins (Binary viable viable_exact)

abbrev Framed := BinaryInterface.Prepared

abbrev IndexedTable := Constraint Table Nat × Nat
abbrev Entry := Pins × ChoicePair.Choice

def domain (t : IndexedTable) : ChoicePair.Domain :=
  (t.1.rel.rows.zipIdx.map (fun w => (w.2,true)),t.2)

def entries (t : IndexedTable) : List Entry :=
  t.1.rel.rows.zipIdx.map (fun w => (t.1.scope.zip w.1,(t.2,(w.2,true))))

def pool (f : Tables) : List Entry := f.zipIdx.flatMap entries

def relation (q : CNF Nat) (rows : List Entry) : ChoicePair.Relation :=
  rows.flatMap fun a => (rows.filter fun b => viable q (a.1++b.1)).map (fun b => (a.2,b.2))

def compile (p : Framed) : ChoicePair.State :=
  (p.2.zipIdx.map domain,relation p.1 (pool p.2))

theorem compile_unique (p : Framed) : ChoicePair.Unique (compile p) := by
  change ((p.2.zipIdx.map domain).map Prod.snd).Nodup
  rw [List.map_map]
  change (p.2.zipIdx.map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem compile_domains (p : Framed) : (compile p).1.length=p.2.length := by
  simp [compile]

theorem domain_spec (t : IndexedTable) (l : Literal Nat) :
    l∈(domain t).1 ↔ ∃ w, t.1.rel.rows[l.1]?=some w ∧ l.2=true := by
  constructor
  · intro used
    obtain ⟨⟨w,i⟩,hi,rfl⟩ := List.mem_map.mp used
    exact ⟨w,List.mk_mem_zipIdx_iff_getElem?.mp hi,rfl⟩
  · rintro ⟨w,hw,yes⟩
    exact List.mem_map.mpr ⟨(w,l.1),List.mk_mem_zipIdx_iff_getElem?.mpr hw,Prod.ext rfl yes.symm⟩

theorem offer_mem_pool {f : Tables} {t : IndexedTable} (used : t∈f.zipIdx)
    {l : Literal Nat} {w : List Bool} (row : t.1.rel.rows[l.1]?=some w) (tag : l.2=true) :
    (t.1.scope.zip w,ChoicePair.offer (domain t) l)∈pool f := by
  refine List.mem_flatMap.mpr ⟨t,used,List.mem_map.mpr ⟨(w,l.1),?_,?_⟩⟩
  · exact List.mk_mem_zipIdx_iff_getElem?.mpr row
  · change (t.1.scope.zip w,(t.2,(l.1,true)))=(t.1.scope.zip w,(t.2,l))
    congr 2
    exact Prod.ext rfl tag.symm

private theorem pool_reads {f : Tables} {e : Entry} (used : e∈pool f) :
    ∃ c w, f[e.2.1]?=some c ∧ c.rel.rows[e.2.2.1]?=some w ∧ e.1=c.scope.zip w := by
  obtain ⟨⟨c,i⟩,atI,inRow⟩ := List.mem_flatMap.mp used
  obtain ⟨⟨w,j⟩,atJ,rfl⟩ := List.mem_map.mp inRow
  exact ⟨c,w,List.mk_mem_zipIdx_iff_getElem?.mp atI,List.mk_mem_zipIdx_iff_getElem?.mp atJ,rfl⟩

private theorem pool_functional {f : Tables} {e g : Entry} (le : e∈pool f) (ri : g∈pool f)
    (same : e.2=g.2) : e.1=g.1 := by
  obtain ⟨c,w,hc,hw,ec⟩ := pool_reads le
  obtain ⟨d,u,hd,hu,gd⟩ := pool_reads ri
  have c_eq : c=d := Option.some.inj (hc.symm.trans (by simpa only [same] using hd))
  subst d
  have w_eq : w=u := Option.some.inj (hw.symm.trans (by simpa only [same] using hu))
  subst u
  exact ec.trans gd.symm

theorem relation_exact {q : CNF Nat} {f : Tables} {e g : Entry} (le : e∈pool f) (ri : g∈pool f) :
    (e.2,g.2)∈relation q (pool f) ↔ viable q (e.1++g.1)=true := by
  constructor
  · intro allowed
    obtain ⟨a,ha,inner⟩ := List.mem_flatMap.mp allowed
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp inner
    obtain ⟨there,yes⟩ := List.mem_filter.mp hb
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    rwa [pool_functional ha le left,pool_functional there ri right] at yes
  · intro yes
    exact List.mem_flatMap.mpr ⟨e,le,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨ri,yes⟩,rfl⟩⟩

theorem allowed_exact {p : Framed} (binary : Binary p.1) {e g : Entry}
    (le : e∈pool p.2) (ri : g∈pool p.2) :
    ChoicePair.allowed (compile p).2 e.2 g.2=true ↔ viable p.1 (e.1++g.1)=true := by
  simp only [compile,ChoicePair.allowed,Bool.and_eq_true,List.contains_iff_mem]
  rw [relation_exact le ri,relation_exact ri le,← viable_append_swap binary e.1 g.1]
  simp only [and_self]

theorem relation_count (q : CNF Nat) (rows : List Entry) :
    (relation q rows).length≤rows.length^2 := by
  have lines : ∀ keys : List Entry,
      (keys.flatMap (fun a => (rows.filter fun b => viable q (a.1++b.1)).map (fun b => (a.2,b.2)))).length
        ≤keys.length*rows.length := by
    intro keys
    induction keys with
    | nil => simp
    | cons key tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      have count := List.length_filter_le (fun b => viable q (key.1++b.1)) rows
      omega
  exact (lines rows).trans_eq (pow_two _).symm

def shaped (f : Tables) : Prop :=
  ∀ c∈f, c.rel.wellFormed=true ∧ c.rel.arity=c.scope.length

def liveRows (p : Framed) : Prop :=
  ∀ c∈p.2, ∀ w∈c.rel.rows, viable p.1 (c.scope.zip w)=true

private theorem zip_map_eq (names : List Nat) (a : Nat → Bool) :
    names.zip (names.map a)=names.map (fun v => (v,a v)) := by
  induction names with
  | nil => rfl
  | cons _ tail ih => simp [ih]

private theorem pins_exact {names : List Nat} {w : List Bool} (len : w.length=names.length)
    (a : Nat → Bool) (values : ∀ p∈names.zip w, a p.1=p.2) : names.map a=w := by
  induction names generalizing w with
  | nil => rcases w with _ | ⟨_,_⟩ <;> simp_all
  | cons v tail ih =>
    rcases w with _ | ⟨b,bs⟩
    · simp at len
    · simp only [List.length_cons, Nat.succ.injEq] at len
      have first : a v=b := values (v,b) List.mem_cons_self
      have more := ih len (fun p hp => values p (List.mem_cons_of_mem _ hp))
      simp [first,more]

theorem compile_exact {p : Framed} (binary : Binary p.1) (sat : p.1.Satisfiable)
    (shape : shaped p.2) (live : liveRows p) : ChoicePair.Model (compile p) ↔ FeasiblePrepared p := by
  constructor
  · rintro ⟨w,domains,links⟩
    let picks (t : IndexedTable) := t.1.rel.rows.getD (w t.2).1 []
    let pins (t : IndexedTable) := t.1.scope.zip (picks t)
    let all := p.2.zipIdx.map pins
    have choice {t : IndexedTable} (used : t∈p.2.zipIdx) :
        t.1.rel.rows[(w t.2).1]?=some (picks t) ∧ (w t.2).2=true := by
      obtain ⟨row,found,tag⟩ := (domain_spec t (w t.2)).mp (domains _ (List.mem_map_of_mem used))
      have same : picks t=row := by simp [picks,List.getD_eq_getElem?_getD,found]
      exact ⟨same.symm ▸ found,tag⟩
    have both (t u : IndexedTable) (ht : t∈p.2.zipIdx) (hu : u∈p.2.zipIdx) :
        viable p.1 (pins t++pins u)=true := by
      by_cases same : t.2=u.2
      · have sameTable : t=u := by
          obtain ⟨c,i⟩ := t
          obtain ⟨d,j⟩ := u
          change i=j at same
          subst j
          exact congrArg (·,i) (Option.some.inj
            ((List.mk_mem_zipIdx_iff_getElem?.mp ht).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp hu)))
        subst u
        apply (viable_double binary _).mpr
        exact live t.1 (List.fst_mem_of_mem_zipIdx ht) _ (List.mem_of_getElem? (choice ht).1)
      · exact (allowed_exact binary
          (offer_mem_pool ht (choice ht).1 (choice ht).2)
          (offer_mem_pool hu (choice hu).1 (choice hu).2)).mp
          (links _ (List.mem_map_of_mem ht) _ (List.mem_map_of_mem hu) same)
    have pairs : ∀ a∈all, ∀ b∈all, viable p.1 (a++b)=true := by
      intro a ha b hb
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
      exact both t u ht hu
    obtain ⟨a,ha,restored⟩ := (joint_extension binary sat all).mp pairs
    refine ⟨a,ha,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hc
    let t : IndexedTable := (c,i)
    have used : t∈p.2.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
    have stored : picks t∈c.rel.rows := List.mem_of_getElem? (choice used).1
    have len := (Table.wellFormed_eq_true.mp (shape c hc).1 _ stored).trans (shape c hc).2
    have value : c.scope.map a=picks t := pins_exact len a (fun k hk =>
      restored _ (List.mem_flatten.mpr ⟨pins t,List.mem_map_of_mem used,hk⟩))
    apply Table.sem_eq_true.mpr
    exact ⟨(shape c hc).1,value.symm ▸ stored⟩
  · rintro ⟨a,model,valid⟩
    let w (i : Nat) : Literal Nat :=
      ((p.2[i]?.map (fun c => c.rel.rows.idxOf (c.scope.map a))).getD 0,true)
    have chosen {t : IndexedTable} (used : t∈p.2.zipIdx) :
        t.1.rel.rows[(w t.2).1]?=some (t.1.scope.map a) := by
      have atTable := List.mk_mem_zipIdx_iff_getElem?.mp (show (t.1,t.2)∈p.2.zipIdx from used)
      have passed := (Table.sem_eq_true.mp (List.all_eq_true.mp valid _ (List.fst_mem_of_mem_zipIdx used))).2
      simp only [w,atTable,Option.map_some,Option.getD_some]
      exact List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem passed,List.getElem_idxOf _⟩
    refine ⟨w,?_,?_⟩
    · intro d used
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
      exact (domain_spec t _).mpr ⟨_,chosen ht,rfl⟩
    · intro d hd e he _
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      apply (allowed_exact binary (offer_mem_pool ht (chosen ht) rfl) (offer_mem_pool hu (chosen hu) rfl)).mpr
      rw [zip_map_eq,zip_map_eq]
      refine (viable_exact binary _).mpr ⟨a,model,fun k hk => ?_⟩
      rcases List.mem_append.mp hk with h | h
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        rfl
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        rfl

def execute (p : Framed) : Option Bool :=
  if TwoSAT.solve p.1 then (ChoicePair.decideResidual (ChoicePair.sweep (compile p))).map (!·)
  else some false

theorem execute_sound {p : Framed} (binary : Binary p.1) (shape : shaped p.2)
    (live : liveRows p) {b : Bool} (found : execute p=some b) :
    b=true ↔ FeasiblePrepared p := by
  unfold execute at found
  split at found
  · rename_i yes
    have sat := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    cases hit : ChoicePair.decideResidual (ChoicePair.sweep (compile p)) with
    | none => simp [hit] at found
    | some answer =>
      have result : some (!answer)=some b := by simpa only [hit,Option.map_some] using found
      have eq : (!answer)=b := Option.some.inj result
      rw [← eq]
      have exactness := (ChoicePair.residual_exact hit).trans
        (not_congr ((ChoicePair.sweep_exact (compile_unique p)).trans (compile_exact binary sat shape live)))
      cases answer <;> simp_all
  · rename_i no
    obtain rfl := Option.some.inj found
    refine ⟨by simp,fun ⟨a,ha,_⟩ => ?_⟩
    exact (no ((TwoSAT.solve_eq_true_iff _).mpr ⟨binary,a,ha⟩)).elim

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair
