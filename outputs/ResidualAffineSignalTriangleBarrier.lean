import ResidualAffineSignalProjection
import AffineBinaryHardness

/-! A width-three clause uses one triangle of retained vertices. The parities
on two edges encode the auxiliary bit and the third literal, while the
diagonal provides their XOR. Each original variable uses its own edge,
independent of every triangle. Only the Boolean clauses link these blocks. -/

namespace CanonicalResidual.AffineSignalProjection.TriangleBarrier

open Cslib Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 5800
set_option maxHeartbeats 2400000

abbrev Indexed := Clause Nat × Nat

def master (n : Nat) : Nat := 8*n+8
def site (i k : Nat) : Nat := 8*i+k
def masterEdge (n : Nat) : Signal := [site n 0,site n 4]
def dummyEdge : Signal := [5,6]
def leftEdge (i : Nat) : Signal := [site i 1,site i 2]
def rightEdge (i : Nat) : Signal := [site i 1,site i 3]
def diagonal (i : Nat) : Signal := [site i 2,site i 3]

def rename (l : Literal Nat) : Literal Nat := (master l.1,l.2)
def slot (c : Clause Nat) (j : Nat) : Literal Nat := (c.map rename).getD j (0,true)
def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def block (p : Indexed) : CNF Nat :=
  [[slot p.1 0,(site p.2 1,true)],[slot p.1 1,(site p.2 3,false)],
   [(site p.2 2,false),slot p.1 2],[(site p.2 2,true),flip (slot p.1 2)]]

def rowBinding (n : Nat) (s : Signal) : Binding := (n,⟨s,false⟩)
def masterBinding (l : Literal Nat) : Binding := rowBinding (master l.1) (masterEdge l.1)
def localBindings (p : Indexed) : Bindings :=
  (p.1.map masterBinding) ++
    [rowBinding (site p.2 1) (leftEdge p.2),rowBinding (site p.2 2) (rightEdge p.2),
     rowBinding (site p.2 3) (diagonal p.2)]

def make (f : CNF Nat) : Request :=
  ([(0,false)] :: f.zipIdx.flatMap block,rowBinding 0 dummyEdge :: f.zipIdx.flatMap localBindings)

theorem fits_make (f : CNF Nat) : fits (make f).1 = true := by
  apply List.all_eq_true.mpr
  intro c hc
  rcases List.mem_cons.mp hc with rfl | used
  · rfl
  obtain ⟨p,_,inBlock⟩ := List.mem_flatMap.mp used
  rcases List.mem_cons.mp inBlock with rfl | inBlock
  · rfl
  rcases List.mem_cons.mp inBlock with rfl | inBlock
  · rfl
  rcases List.mem_cons.mp inBlock with rfl | inBlock
  · rfl
  rcases List.mem_cons.mp inBlock with rfl | empty
  · rfl
  · cases empty

def mark (c : Clause Nat) (j : Nat) (a : Nat → Bool) : Bool :=
  (c.map (Literal.eval a)).getD j false

private theorem eval_slot (u : Nat → Bool) (zero : u 0 = false) (c : Clause Nat) (j : Nat) :
    (slot c j).eval u = mark c j (u ∘ master) := by
  simp [slot,mark,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases c[j]? with
  | none => simp [Literal.eval_mk,zero]
  | some l => cases l; simp [rename,Literal.eval_mk]

private theorem eval_flip (u : Nat → Bool) (l : Literal Nat) : (flip l).eval u = !l.eval u := by
  obtain ⟨n,b⟩ := l
  cases b <;> cases h : u n <;> simp [flip,Literal.eval_mk,h]

private theorem eval_marks (a : Nat → Bool) (c : Clause Nat) (width : c.length ≤ 3) :
    c.eval a = (mark c 0 a || mark c 1 a || mark c 2 a) := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨p,ps⟩⟩⟩⟩
  all_goals simp [mark,Clause.eval_cons,Clause.eval_nil,Bool.or_assoc] at *
  omega

theorem value_pair (a : Nat → Bool) (x y : Nat) : value a [x,y] = (a x ^^ a y) := by
  simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  generalize a x = b
  generalize a y = c
  cases b <;> cases c <;> rfl

def sourceAssignment (a : Nat → Bool) (n : Nat) : Bool := value a (masterEdge n)

theorem eval_agreement (f : CNF Nat) (a b : Nat → Bool)
    (same : ∀ c ∈ f, ∀ l ∈ c,a l.1 = b l.1) :
    f.eval a = true ↔ f.eval b = true := by
  have agree (c : Clause Nat) (eq : ∀ l ∈ c,a l.1 = b l.1) : c.eval a = c.eval b := by
    induction c with
    | nil => rfl
    | cons l tail ih =>
      rw [Clause.eval_cons,Clause.eval_cons,ih (fun q h => eq q (List.mem_cons_of_mem _ h))]
      obtain ⟨n,bit⟩ := l
      simp only [Literal.eval_mk]
      rw [eq (n,bit) List.mem_cons_self]
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  exact forall_congr' fun c => forall_congr' fun hc => by rw [agree c (same c hc)]

private theorem local_mem {f : CNF Nat} {p : Indexed} {b : Binding} (used : p ∈ f.zipIdx)
    (inside : b ∈ localBindings p) : b ∈ (make f).2 :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,used,inside⟩)

private theorem block_mem {f : CNF Nat} {p : Indexed} {r : Clause Nat} (used : p ∈ f.zipIdx)
    (inside : r ∈ block p) : r ∈ (make f).1 :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,used,inside⟩)

theorem triangle_equation (a : Nat → Bool) (i : Nat) :
    value a (diagonal i) = (value a (leftEdge i) ^^ value a (rightEdge i)) := by
  simp only [diagonal,leftEdge,rightEdge,value_pair]
  generalize a (site i 1) = root
  generalize a (site i 2) = bit
  generalize a (site i 3) = third
  cases root <;> cases bit <;> cases third <;> decide

private theorem block_exact (u : Nat → Bool) (zero : u 0 = false) (p : Indexed) :
    (block p).eval u = true ↔
      ((mark p.1 0 (u ∘ master) || u (site p.2 1)) = true) ∧
      ((mark p.1 1 (u ∘ master) || !u (site p.2 3)) = true) ∧
      u (site p.2 2) = mark p.1 2 (u ∘ master) := by
  simp only [block,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Literal.eval_mk,Bool.and_true,eval_slot u zero,eval_flip]
  generalize mark p.1 0 (u ∘ master) = x
  generalize mark p.1 1 (u ∘ master) = y
  generalize mark p.1 2 (u ∘ master) = z
  generalize u (site p.2 1) = bit
  generalize u (site p.2 2) = third
  generalize u (site p.2 3) = mix
  cases x <;> cases y <;> cases z <;> cases bit <;> cases third <;> cases mix <;> decide

theorem model_restrict {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {a u : Nat → Bool} (h : (make f).1.eval u = true)
    (bound : ∀ b ∈ (make f).2,u b.1 = read a b.2) :
    f.eval (u ∘ master) = true := by
  have models := (CNF.eval_eq_true_iff ..).mp h
  have zero : u 0 = false := by
    have eval := models [(0,false)] (by simp [make])
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval_mk] using eval
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨i,hidx⟩ := List.mem_iff_getElem?.mp used
  have present : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hidx
  have blockModel : (block (c,i)).eval u = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => models r (block_mem present hr)
  obtain ⟨first,second,third⟩ := (block_exact u zero (c,i)).mp blockModel
  have left := bound (rowBinding (site i 1) (leftEdge i))
    (local_mem present (by simp [localBindings]))
  have right := bound (rowBinding (site i 2) (rightEdge i))
    (local_mem present (by simp [localBindings]))
  have mixed := bound (rowBinding (site i 3) (diagonal i))
    (local_mem present (by simp [localBindings]))
  simp only [rowBinding,read,Bool.xor_false] at left right mixed
  rw [triangle_equation,← left,← right,third] at mixed
  change (mark c 1 (u ∘ master) || !u (site i 3)) = true at second
  rw [mixed, ← Bool.not_xor] at second
  rw [eval_marks _ _ (width c used)]
  exact (AffineBinaryHardness.projection_gadget ..).mp ⟨u (site i 1),first,second⟩

def clauseAt (f : CNF Nat) (i : Nat) : Clause Nat := f.getD i []
def choice (a : Nat → Bool) (c : Clause Nat) : Bool := !mark c 0 a || mark c 2 a

def retained (f : CNF Nat) (a : Nat → Bool) (n : Nat) : Bool :=
  let i := n / 8
  match n % 8 with
  | 0 => a i
  | 2 => choice a (clauseAt f i)
  | 3 => mark (clauseAt f i) 2 a
  | _ => false

def internal (f : CNF Nat) (a : Nat → Bool) (n : Nat) : Bool :=
  let i := n / 8
  match n % 8 with
  | 0 => if i = 0 then false else a (i-1)
  | 1 => choice a (clauseAt f i)
  | 2 => mark (clauseAt f i) 2 a
  | 3 => choice a (clauseAt f i) ^^ mark (clauseAt f i) 2 a
  | _ => false

private theorem site_div (i : Nat) {k : Nat} (small : k < 8) : site i k / 8 = i := by
  unfold site
  omega

private theorem site_mod (i : Nat) {k : Nat} (small : k < 8) : site i k % 8 = k := by
  unfold site
  omega

private theorem internal_zero (f : CNF Nat) (a : Nat → Bool) : internal f a 0 = false := rfl

private theorem internal_master (f : CNF Nat) (a : Nat → Bool) (n : Nat) :
    internal f a (master n) = a n := by
  have hm : master n % 8 = 0 := by unfold master; omega
  have hd : master n / 8 = n+1 := by unfold master; omega
  simp [internal,hm,hd]

private theorem identifies {f : CNF Nat} {c : Clause Nat} {i : Nat} (used : (c,i) ∈ f.zipIdx) :
    clauseAt f i = c := by
  rw [clauseAt,List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp used]
  rfl

private theorem internal_local (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    internal f a (site i 1) = choice a (clauseAt f i) ∧
    internal f a (site i 2) = mark (clauseAt f i) 2 a ∧
    internal f a (site i 3) = (choice a (clauseAt f i) ^^ mark (clauseAt f i) 2 a) := by
  simp [internal,site_div _ (by decide : 1 < 8),site_div _ (by decide : 2 < 8),
    site_div _ (by decide : 3 < 8),site_mod _ (by decide : 1 < 8),
    site_mod _ (by decide : 2 < 8),site_mod _ (by decide : 3 < 8)]

private theorem internal_bindings (f : CNF Nat) (a : Nat → Bool) :
    ∀ b ∈ (make f).2,internal f a b.1 = read (retained f a) b.2 := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl | tail
  · rfl
  obtain ⟨p,_,inLocal⟩ := List.mem_flatMap.mp tail
  rcases List.mem_append.mp inLocal with old | fresh
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp old
    simp [masterBinding,read,masterEdge,value_pair,rowBinding,internal_master,retained,
      site_div _ (by decide : 0 < 8),
      site_mod _ (by decide : 0 < 8),site_mod _ (by decide : 4 < 8)]
  have parts := internal_local f a p.2
  rcases List.mem_cons.mp fresh with rfl | fresh
  · simp [read,rowBinding,leftEdge,value_pair,parts.1,retained,
      site_div _ (by decide : 2 < 8),site_mod _ (by decide : 1 < 8),site_mod _ (by decide : 2 < 8)]
  rcases List.mem_cons.mp fresh with rfl | fresh
  · simp [read,rowBinding,rightEdge,value_pair,parts.2.1,retained,
      site_div _ (by decide : 3 < 8),site_mod _ (by decide : 1 < 8),site_mod _ (by decide : 3 < 8)]
  rcases List.mem_cons.mp fresh with rfl | empty
  · simp [read,rowBinding,diagonal,value_pair,parts.2.2,retained,
      site_div _ (by decide : 2 < 8),site_div _ (by decide : 3 < 8),
      site_mod _ (by decide : 2 < 8),site_mod _ (by decide : 3 < 8)]
  · cases empty

private theorem choose_exact (x y z : Bool) (good : (x || y || z) = true) :
    (x || (!x || z)) = true ∧ (y || !((!x || z) ^^ z)) = true := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem model_extend {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {a : Nat → Bool} (h : f.eval a = true) : Boundary (make f) (retained f a) := by
  refine ⟨internal f a,?_,internal_bindings f a⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_cons.mp hr with rfl | tail
  · rfl
  obtain ⟨⟨c,i⟩,indexed,used⟩ := List.mem_flatMap.mp tail
  have onInput := List.fst_mem_of_mem_zipIdx indexed
  have row := (CNF.eval_eq_true_iff ..).mp h c onInput
  rw [eval_marks _ _ (width c onInput)] at row
  have agreement : internal f a ∘ master = a := funext (internal_master f a)
  have ⟨left,right,mixed⟩ := internal_local f a i
  rw [identifies indexed] at left right mixed
  have ready : (block (c,i)).eval (internal f a) = true := by
    apply (block_exact _ (internal_zero f a) _).mpr
    simp only [agreement,left,right,mixed]
    exact ⟨(choose_exact _ _ _ row).1,(choose_exact _ _ _ row).2,True.intro⟩
  exact (CNF.eval_eq_true_iff ..).mp ready r used

theorem boundary_exists_iff (f : CNF Nat) (width : ∀ c ∈ f,c.length ≤ 3) :
    (∃ a,Boundary (make f) a) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,u,h,link⟩
    exact ⟨u ∘ master,model_restrict width h link⟩
  · rintro ⟨a,h⟩
    exact ⟨retained f a,model_extend width h⟩

theorem restrict_visible {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {a : Nat → Bool} (h : Boundary (make f) a) :
    f.eval (sourceAssignment a) = true := by
  obtain ⟨u,h,link⟩ := h
  have sourceModel := model_restrict width h link
  apply (eval_agreement f (u ∘ master) (sourceAssignment a) ?_).mp sourceModel
  intro c hc l hl
  obtain ⟨i,hidx⟩ := List.mem_iff_getElem?.mp hc
  have present : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hidx
  have binding := link (masterBinding l)
    (local_mem present (List.mem_append_left _ (List.mem_map_of_mem hl)))
  simpa [masterBinding,rowBinding,read,sourceAssignment] using binding

theorem retained_reads_source (f : CNF Nat) (a : Nat → Bool) :
    sourceAssignment (retained f a) = a := by
  funext n
  simp [sourceAssignment,masterEdge,value_pair,retained,
    site_div _ (by decide : 0 < 8),site_mod _ (by decide : 0 < 8),site_mod _ (by decide : 4 < 8)]

def GraphBlock (s : Signal) : Prop :=
  s.Perm dummyEdge ∨ (∃ n,s.Perm (masterEdge n)) ∨
    ∃ i,s.Perm (leftEdge i) ∨ s.Perm (rightEdge i) ∨ s.Perm (diagonal i)

theorem bindings_graph (f : CNF Nat) :
    ∀ b ∈ (make f).2,GraphBlock b.2.vars := by
  intro b used
  rcases List.mem_cons.mp used with rfl | tail
  · exact Or.inl (List.Perm.refl _)
  obtain ⟨p,_,fromBlock⟩ := List.mem_flatMap.mp tail
  rcases List.mem_append.mp fromBlock with usual | fresh
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp usual
    exact Or.inr (Or.inl ⟨l.1,List.Perm.refl _⟩)
  rcases List.mem_cons.mp fresh with rfl | fresh
  · exact Or.inr (Or.inr ⟨p.2,Or.inl (List.Perm.refl _)⟩)
  rcases List.mem_cons.mp fresh with rfl | fresh
  · exact Or.inr (Or.inr ⟨p.2,Or.inr (Or.inl (List.Perm.refl _))⟩)
  rcases List.mem_cons.mp fresh with rfl | empty
  · exact Or.inr (Or.inr ⟨p.2,Or.inr (Or.inr (List.Perm.refl _))⟩)
  · cases empty

private theorem graph_pairs {s : Signal} (h : GraphBlock s) :
    ∃ x y : Nat,x ≠ y ∧ s.Perm [x,y] := by
  rcases h with d | ⟨n,m⟩ | ⟨i,l | r | t⟩
  · exact ⟨5,6,by decide,d⟩
  · exact ⟨site n 0,site n 4,by unfold site; omega,m⟩
  · exact ⟨site i 1,site i 2,by unfold site; omega,l⟩
  · exact ⟨site i 1,site i 3,by unfold site; omega,r⟩
  · exact ⟨site i 2,site i 3,by unfold site; omega,t⟩

private theorem coeff_of_pair {x y v : Nat} (sep : x ≠ y) :
    XORSAT.coefficient [x,y] v = true ↔ v ∈ [x,y] := by
  by_cases hx : v = x
  · subst v
    simp [XORSAT.coefficient,Ne.symm sep,sep,Bool.zero_eq_false]
  by_cases hy : v = y
  · subst v
    simp [XORSAT.coefficient,Ne.symm sep,sep,Bool.zero_eq_false]
    decide
  simp [XORSAT.coefficient,hx,hy,Ne.symm hx,Ne.symm hy,Bool.zero_eq_false]

private theorem canonical_pair {ns : List Nat} {b : Binding} {x y : Nat} (sep : x ≠ y)
    (distinct : ns.Nodup) (inside : b.2.vars ⊆ ns) (pair : b.2.vars.Perm [x,y]) :
    (PhaseJoin.AffineRows.canonical ns b.2).vars.Perm b.2.vars := by
  have nd : b.2.vars.Nodup := pair.symm.nodup (by simp [sep])
  have coeff (v : Nat) : XORSAT.coefficient b.2.vars v = XORSAT.coefficient [x,y] v :=
    (pair.map (fun n => decide (n = v))).sum_eq
  apply (List.perm_ext_iff_of_nodup (distinct.filter _) nd).mpr
  intro v
  simp only [List.mem_filter,coeff v,coeff_of_pair sep]
  constructor
  · exact fun h => pair.mem_iff.mpr h.2
  · exact fun h => ⟨inside h,pair.mem_iff.mp h⟩

private theorem graph_perm {s t : Signal} (h : s.Perm t) (ht : GraphBlock t) : GraphBlock s := by
  rcases ht with d | ⟨n,m⟩ | ⟨i,l | r | q⟩
  · exact Or.inl (h.trans d)
  · exact Or.inr (Or.inl ⟨n,h.trans m⟩)
  · exact Or.inr (Or.inr ⟨i,Or.inl (h.trans l)⟩)
  · exact Or.inr (Or.inr ⟨i,Or.inr (Or.inl (h.trans r))⟩)
  · exact Or.inr (Or.inr ⟨i,Or.inr (Or.inr (h.trans q))⟩)

private theorem trial_graph {f : CNF Nat} {t : Trial} (mem : t ∈ trials (groups (make f).2)) :
    GraphBlock (literal t).1 := by
  obtain ⟨g,hg,ht⟩ := List.mem_flatMap.mp mem
  have group : t.1 = g := by
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    rcases List.mem_cons.mp ht with rfl | empty
    · rfl
    cases empty
  change GraphBlock t.1.1
  rw [group]
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨tag,inTags,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp inTags
  rw [← eq]
  have geom := bindings_graph f b hb
  obtain ⟨x,y,sep,pair⟩ := graph_pairs geom
  have hp : b.2.vars ⊆ XORSAT.labels ((make f).2.map Prod.snd) :=
    fun v hv => XORSAT.mem_labels.mpr ⟨b.2,List.mem_map_of_mem hb,hv⟩
  exact graph_perm (canonical_pair sep (XORSAT.nodup_labels _) hp pair) geom

def Shaped (m : CNF Signal) : Prop :=
  ∀ r ∈ m,r.length ≤ 2 ∧ ∀ l ∈ r,GraphBlock l.1

theorem output_shaped (f : CNF Nat) {m : CNF Signal} (done : project (make f) = some m) :
    Shaped m := by
  rw [project,ite_eq_left (fits_make f)] at done
  cases done
  intro r hr
  unfold finish at hr
  split at hr
  · have empty : r = [] := by simpa using hr
    subst r
    simp
  rcases List.mem_append.mp (show r ∈ units _ ++ pairs _ from hr) with hu | hp
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    refine ⟨by simp,fun l hl => ?_⟩
    have same : l = literal t := by simpa using hl
    subst l
    exact trial_graph (List.mem_filter.mp ht).1
  obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
  refine ⟨by simp,fun l hl => ?_⟩
  have same : l = literal t ∨ l = literal s := by simpa using hl
  rcases same with rfl | rfl
  · exact trial_graph ht
  · exact trial_graph (List.mem_filter.mp hs).1

end CanonicalResidual.AffineSignalProjection.TriangleBarrier
