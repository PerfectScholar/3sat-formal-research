import ResidualLinearPacketCyclePairDecision

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1400000

abbrev L := Literal Nat
abbrev Tagged := L × Nat
abbrev ClauseBlock := Clause Nat × Option (Clause Nat)
abbrev Assignment := Nat → Bool

def positive (i : Nat) : L := (3*i+1,true)
def relay (i : Nat) : L := (3*i+2,true)
def root (l : L) : L := (3*l.1,l.2)
def neg (l : L) : L := (l.1,!l.2)

def markRow (row : Clause Nat × Nat) : List Tagged :=
  row.1.zipIdx.map fun (l,j) => (l,Nat.pair row.2 j)

def tagged (f : CNF Nat) : List Tagged := f.zipIdx.flatMap markRow

def labelAt (f : CNF Nat) (k : Nat) : Option L :=
  (f[k.unpair.1]?).bind fun c => c[k.unpair.2]?

theorem mark_lookup {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx)
    {t : Tagged} (ht : t ∈ markRow p) : labelAt f t.2 = some t.1 := by
  obtain ⟨c,i⟩ := p
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp ht
  have hc := List.mk_mem_zipIdx_iff_getElem?.mp hp
  have hl := List.mk_mem_zipIdx_iff_getElem?.mp hj
  simp [labelAt,Nat.unpair_pair,hc,hl]

theorem tagged_lookup {f : CNF Nat} {t : Tagged} (ht : t ∈ tagged f) :
    labelAt f t.2 = some t.1 := by
  obtain ⟨p,hp,hpair⟩ := List.mem_flatMap.mp ht
  exact mark_lookup hp hpair

def group (xs : List Tagged) (l : L) : List Nat := (xs.filter fun p => p.1 == l).map Prod.snd

theorem mem_group {xs : List Tagged} {l : L} {i : Nat} : i ∈ group xs l ↔ (l,i) ∈ xs := by
  constructor
  · intro h
    obtain ⟨⟨m,j⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,eq⟩ := List.mem_filter.mp mem
    have same : m = l := beq_iff_eq.mp eq
    subst m
    exact hm
  · intro mem
    apply List.mem_map.mpr
    exact ⟨(l,i),List.mem_filter.mpr ⟨mem,beq_self_eq_true l⟩,rfl⟩

def feed (i : Nat) (target : L) : ClauseBlock :=
  ([neg (positive i),target],some [neg (relay i),target])

def chain (target : L) (ids : List Nat) : List ClauseBlock :=
  (ids.zip ((ids.drop 1).map relay ++ [target])).map fun (i,l) => feed i l

theorem chain_nil (l : L) : chain l [] = [] := rfl

theorem chain_cons (l : L) (i : Nat) (ids : List Nat) :
    chain l (i::ids) = feed i ((ids.head?).elim l relay) :: chain l ids := by
  cases ids <;> rfl

def rowBlock (p : Clause Nat × Nat) : ClauseBlock :=
  ((markRow p).map fun w => positive w.2,none)

def compile (f : CNF Nat) : List ClauseBlock :=
  let xs := tagged f
  f.zipIdx.map rowBlock ++ (f.flatten.dedup).flatMap fun l => chain (root l) (group xs l)

def rows (b : ClauseBlock) : CNF Nat := b.1 :: b.2.toList

def flatten (bs : List ClauseBlock) : CNF Nat := bs.flatMap rows

def Holds (a : Assignment) (bs : List ClauseBlock) : Prop :=
  ∀ b ∈ bs, (rows b).eval a = true

theorem holds_exact (a : Assignment) (bs : List ClauseBlock) :
    (flatten bs).eval a = true ↔ Holds a bs := by
  simp only [flatten,Holds,CNF.eval_eq_true_iff,List.forall_mem_flatMap]

private theorem chain_flow {a : Assignment} {target : L} {ids : List Nat}
    (held : Holds a (chain target ids))
    (on : (∃ i ∈ ids, (positive i).eval a = true) ∨
      ∃ i, ids.head? = some i ∧ (relay i).eval a = true) : target.eval a = true := by
  induction ids with
  | nil => simp at on
  | cons i tail ih =>
    rw [chain_cons] at held
    have pair := held _ List.mem_cons_self
    have clauses := (CNF.eval_eq_true_iff _ _).mp pair
    let head := (tail.head?).elim target relay
    have source : Clause.eval a [neg (positive i),head] = true := clauses _ (by simp [rows,feed,head])
    have carry : Clause.eval a [neg (relay i),head] = true := clauses _ (by simp [rows,feed,head])
    have trigger {x : L} (h : x.eval a = true) (valid : Clause.eval a [neg x,head] = true) :
        head.eval a = true := by
      have off : (neg x).eval a = false := by
        obtain ⟨v,b⟩ := x
        cases b <;> cases e : a v <;> simp_all [neg,Literal.eval]
      simpa [off] using valid
    have propagate (h : head.eval a = true) : target.eval a = true := by
      cases tail with
      | nil => exact h
      | cons j more => exact ih (fun b hb => held b (List.mem_cons_of_mem _ hb)) (Or.inr ⟨j,rfl,h⟩)
    rcases on with ⟨j,hj,truth⟩ | ⟨j,same,truth⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact propagate (trigger truth source)
      · exact ih (fun b hb => held b (List.mem_cons_of_mem _ hb)) (Or.inl ⟨j,hj,truth⟩)
    · simp only [List.head?_cons,Option.some.injEq] at same
      subst j
      exact propagate (trigger truth carry)

def project (a : Assignment) : Assignment := fun v => a (3*v)

theorem root_eval (a : Assignment) (l : L) : (root l).eval a = l.eval (project a) := rfl

def extend (f : CNF Nat) (a : Assignment) (v : Nat) : Bool :=
  if v % 3 = 0 then a (v/3) else ((labelAt f (v/3)).map (Literal.eval a)).getD false

private theorem extend_bit {f : CNF Nat} (a : Assignment) {i : Nat} {l : L}
    (found : labelAt f i = some l) :
    (positive i).eval (extend f a) = l.eval a ∧ (relay i).eval (extend f a) = l.eval a := by
  have mod₁ : (3*i+1)%3 = 1 := by omega
  have mod₂ : (3*i+2)%3 = 2 := by omega
  have div₁ : (3*i+1)/3 = i := by omega
  have div₂ : (3*i+2)/3 = i := by omega
  simp [positive,relay,Literal.eval,extend,mod₁,mod₂,div₁,div₂,found]

private theorem extend_root (f : CNF Nat) (a : Assignment) (l : L) :
    (root l).eval (extend f a) = l.eval a := by
  have dv : 3*l.1/3 = l.1 := by omega
  simp [root,Literal.eval,extend,dv]

private theorem feed_held {a : Assignment} {i : Nat} {l : L}
    (source : (positive i).eval a = l.eval a) (carry : (relay i).eval a = l.eval a) :
    (rows (feed i l)).eval a = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  simp [rows,feed] at hc
  have implication {x : L} (same : x.eval a = l.eval a) : Clause.eval a [neg x,l] = true := by
    have neq : (neg x).eval a = !x.eval a := by
      obtain ⟨v,s⟩ := x
      cases s <;> cases h : a v <;> simp [neg,Literal.eval,h]
    simp [neq,same]
  rcases hc with rfl | rfl
  · exact implication source
  · exact implication carry

private theorem chain_held (f : CNF Nat) (a : Assignment) (l : L) (ids : List Nat)
    (keys : ∀ i ∈ ids, labelAt f i = some l) : Holds (extend f a) (chain (root l) ids) := by
  induction ids with
  | nil => simp [Holds,chain_nil]
  | cons i tail ih =>
    rw [chain_cons]
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · have current := extend_bit a (keys i List.mem_cons_self)
      have next : ((tail.head?).elim (root l) relay).eval (extend f a) = l.eval a := by
        cases tail with
        | nil => exact extend_root f a l
        | cons j more => exact (extend_bit a (keys j (by simp))).2
      exact feed_held (current.1.trans next.symm) (current.2.trans next.symm)
    · exact ih (fun j hj => keys j (List.mem_cons_of_mem _ hj)) b hb

theorem compile_models (f : CNF Nat) : (flatten (compile f)).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    have all := (holds_exact a (compile f)).mp ha
    refine ⟨project a,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    let p : Clause Nat × Nat := (f[i],i)
    have hp : p ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have primary : (rowBlock p).1.eval a = true := (CNF.eval_eq_true_iff _ _).mp
      (all _ (List.mem_append_left _ (List.mem_map_of_mem hp))) _ List.mem_cons_self
    obtain ⟨m,hm,yes⟩ := (Clause.eval_eq_true_iff _ _).mp primary
    obtain ⟨⟨l,j⟩,hjr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨k,idx⟩,onRow,eq⟩ := List.mem_map.mp hjr
    have hval : k = l := congrArg Prod.fst eq
    subst k
    have used : l ∈ f[i] := List.fst_mem_of_mem_zipIdx onRow
    have label : l ∈ f.flatten.dedup := List.mem_dedup.mpr
      (List.mem_flatten.mpr ⟨_,List.getElem_mem hi,used⟩)
    have member : j ∈ group (tagged f) l := mem_group.mpr (List.mem_flatMap.mpr ⟨p,hp,hjr⟩)
    have feeds : Holds a (chain (root l) (group (tagged f) l)) := fun b hb =>
      all b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,label,hb⟩))
    have hit := chain_flow feeds (Or.inl ⟨j,member,(Literal.eval_eq_true_iff _ _).mpr yes⟩)
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,used,(Literal.eval_eq_true_iff _ _).mp ((root_eval a l) ▸ hit)⟩
  · rintro ⟨a,ha⟩
    refine ⟨extend f a,(holds_exact _ _).mpr ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with before | after
    · obtain ⟨⟨c,i⟩,hp,rfl⟩ := List.mem_map.mp before
      have live := List.fst_mem_of_mem_zipIdx hp
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp ha _ live)
      obtain ⟨j,hj,atIdx⟩ := List.mem_iff_getElem.mp hl
      have marked : (l,Nat.pair i j) ∈ markRow (c,i) := by
        apply List.mem_map.mpr
        exact ⟨(l,j),List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem hj).trans (congrArg some atIdx)),rfl⟩
      have same := (extend_bit a (mark_lookup hp marked)).1
      have goal : (rowBlock (c,i)).1.eval (extend f a) = true :=
        (Clause.eval_eq_true_iff _ _).mpr ⟨positive (Nat.pair i j),List.mem_map_of_mem marked,
          (Literal.eval_eq_true_iff _ _).mp (same.trans ((Literal.eval_eq_true_iff _ _).mpr yes))⟩
      simpa [rows,CNF.eval_cons,rowBlock] using goal
    · obtain ⟨l,_,here⟩ := List.mem_flatMap.mp after
      exact chain_held f a l _ (fun i hi => tagged_lookup (mem_group.mp hi)) b here

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit
