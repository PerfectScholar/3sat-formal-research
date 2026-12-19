import ResidualScopeExteriorPolarity

/-! A failed binary fiber can encode all clauses of the source formula at once. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Layered

open Cslib.Logic.PL

def node (i : Nat) : Nat := 2*i
def visible (v : Nat) : Nat := 2*v+3
def gate : Nat := 1

def scope (f : CNF Nat) : List Nat := (List.range (f.length+2)).map node

def forward (i : Nat) (l : Literal Nat) : Clause Nat :=
  [(node i,false),(node (i+1),true),(l.1,!l.2)]

def backward (i : Nat) : Clause Nat := [(node (i+1),false),(node i,true)]

def headRows (m : Nat) : CNF Nat := [[(node 0,true)],[(node (m+1),false)],forward m (gate,true)]

def label (l : Literal Nat) : Literal Nat := (visible l.1,l.2)

def block (p : Clause Nat × Nat) : CNF Nat := p.1.map (fun l => forward p.2 (label l))

def encode (f : CNF Nat) : CNF Nat :=
  headRows f.length ++ (List.range (f.length+1)).map backward ++ f.zipIdx.flatMap block

def query (f : CNF Nat) : Polarity.Query := (encode f,scope f)

theorem scope_length (f : CNF Nat) : (scope f).length = f.length+2 := by simp [scope]

private theorem node_mem {f : CNF Nat} {i : Nat} (small : i < f.length+2) : node i ∈ scope f :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr small,rfl⟩

theorem visible_not_scope (f : CNF Nat) (v : Nat) : visible v ∉ scope f := by
  intro h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  unfold node visible at eq
  omega

theorem gate_not_scope (f : CNF Nat) : gate ∉ scope f := by
  intro h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  unfold node gate at eq
  omega

private theorem endRows_mem {f : CNF Nat} {r : Clause Nat} (in_ : r ∈ headRows f.length) : r ∈ encode f :=
  List.mem_append_left _ (List.mem_append_left _ in_)

private theorem backward_mem {f : CNF Nat} {i : Nat} (small : i < f.length+1) : backward i ∈ encode f :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr small,rfl⟩))

private theorem forward_mem {f : CNF Nat} {i : Nat} (hi : i < f.length) {l : Literal Nat} (used : l ∈ f[i]) :
    forward i (label l) ∈ encode f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(f[i],i),
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),List.mem_map.mpr ⟨l,used,rfl⟩⟩)

theorem scope_live (f : CNF Nat) : scope f ⊆ (encode f).distinctVars := by
  intro v h
  obtain ⟨i,seen,rfl⟩ := List.mem_map.mp h
  have small : i < f.length+2 := List.mem_range.mp seen
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  cases i with
  | zero => exact ⟨[(node 0,true)],endRows_mem (by simp [headRows]),true,by simp⟩
  | succ i => exact ⟨backward i,backward_mem (by omega),false,by simp [backward]⟩

theorem encode_width (f : CNF Nat) : WidthThree (encode f) := by
  intro r in_
  rcases List.mem_append.mp in_ with fixed | generated
  · rcases List.mem_append.mp fixed with header | reverse
    · simp only [headRows,List.mem_cons,List.not_mem_nil,or_false] at header
      rcases header with rfl | rfl | rfl <;> simp [forward]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp reverse
      simp [backward]
  · obtain ⟨p,_,seen⟩ := List.mem_flatMap.mp generated
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp seen
    simp [forward]

private theorem forward_inside {f : CNF Nat} {i : Nat} {l : Literal Nat} (out : l.1 ∉ scope f) :
    (inner (scope f) (forward i l)).length ≤ 2 := by
  simp only [forward,inner,List.filter_cons,List.filter_nil,List.contains_iff_mem,out,ite_false]
  split <;> split <;> simp

theorem binary_inside (f : CNF Nat) : Polarity.binaryInside (encode f) (scope f) = true := by
  apply (Polarity.binaryInside_exact ..).mpr
  intro r in_
  rcases List.mem_append.mp in_ with fixed | generated
  · rcases List.mem_append.mp fixed with header | reverse
    · simp only [headRows,List.mem_cons,List.not_mem_nil,or_false] at header
      rcases header with rfl | rfl | rfl
      · exact (List.length_filter_le ..).trans (by simp)
      · exact (List.length_filter_le ..).trans (by simp)
      · exact forward_inside (gate_not_scope f)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp reverse
      exact (List.length_filter_le ..).trans (by simp [backward])
  · obtain ⟨p,_,seen⟩ := List.mem_flatMap.mp generated
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp seen
    exact forward_inside (visible_not_scope f l.1)

private theorem keep_binary (f : CNF Nat) (s b : List Nat) (short : Polarity.binaryInside f s = true) :
    Polarity.binaryInside (Polarity.trim f s b) s = true := by
  apply (Polarity.binaryInside_exact ..).mpr
  intro y in_
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp in_
  have width := (Polarity.binaryInside_exact ..).mp short r hr
  have swap : inner s (r.filter (fun l => s.contains l.1 || b.contains l.1)) = inner s r := by
    simp only [inner,List.filter_filter]
    congr 1
    funext x
    cases s.contains x.1 <;> simp
  exact swap.symm ▸ width

theorem prepared_binary_inside (f : CNF Nat) :
    Polarity.binaryInside (Polarity.prepare (query f)).1.1 (scope f) = true :=
  keep_binary (encode f) (scope f) _ (binary_inside f)

private theorem inside_val {f : CNF Nat} {i : Nat} (hi : i < f.length+2) (x a : Nat → Bool) :
    blend (scope f) x a (node i) = x (node i) := by simp [blend,node_mem hi]

private theorem external_val {f : CNF Nat} {v : Nat} (outside : v ∉ scope f) (x a : Nat → Bool) :
    blend (scope f) x a v = a v := by simp [blend,outside]

private theorem forward_push {i : Nat} {l : Literal Nat} {u : Nat → Bool}
    (row : (forward i l).eval u = true) (start : u (node i) = true) (hit : u l.1 = l.2) :
    u (node (i+1)) = true := by
  rcases l with ⟨v,b⟩
  cases b <;> simpa [forward,Clause.eval_cons,Literal.eval,start,hit] using row

private theorem forced_end {f : CNF Nat} {a x : Nat → Bool}
    (source : f.eval (a ∘ visible) = true) (switch : a gate = true)
    (yes : (encode f).eval (blend (scope f) x a) = true) : False := by
  let u := blend (scope f) x a
  have decoded := (CNF.eval_eq_true_iff ..).mp yes
  have begins : u (node 0) = true := by
    have row := decoded [(node 0,true)] (endRows_mem (by simp [headRows]))
    simpa [Clause.eval_cons,Literal.eval,u] using row
  have ends : u (node (f.length+1)) = false := by
    have row := decoded [(node (f.length+1),false)] (endRows_mem (by simp [headRows]))
    simpa [Clause.eval_cons,Literal.eval,u] using row
  have forced : ∀ i ≤ f.length, u (node i) = true := by
    intro i
    induction i with
    | zero => exact fun _ => begins
    | succ i ih =>
      intro bound
      have hi : i < f.length := by omega
      have active := (CNF.eval_eq_true_iff ..).mp source f[i] (List.getElem_mem hi)
      obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp active
      have line := decoded _ (forward_mem hi used)
      have marked : u (label l).1 = (label l).2 :=
        (external_val (visible_not_scope f _) x a).trans hit
      exact forward_push line (ih (by omega)) marked
  have last := decoded (forward f.length (gate,true)) (endRows_mem (by simp [headRows]))
  have mark : u gate = true := (external_val (gate_not_scope f) x a).trans switch
  exact Bool.false_ne_true (ends.symm.trans (forward_push last (forced _ (by rfl)) mark))

def prefixState (f : CNF Nat) (a : Nat → Bool) (i : Nat) : Bool :=
  decide (i ≤ f.length) && CNF.eval (a ∘ visible) (f.take i)

def assignment (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool := prefixState f a (v/2)

private theorem prefix_at {f : CNF Nat} (a : Nat → Bool) {i : Nat} (small : i < f.length+2) :
    blend (scope f) (assignment f a) a (node i) = prefixState f a i := by
  rw [inside_val small]
  simp [assignment,node]

private theorem prefix_step {f : CNF Nat} (a : Nat → Bool) {i : Nat} (hi : i < f.length) :
    prefixState f a (i+1) = (prefixState f a i && (f[i] : Clause Nat).eval (a ∘ visible)) := by
  have small : i ≤ f.length := by omega
  have next : i+1 ≤ f.length := by omega
  unfold prefixState
  rw [List.take_succ_eq_append_getElem hi,CNF.eval_append]
  simp [small,next,CNF.eval_cons]

private theorem prefix_checked {f : CNF Nat} {a : Nat → Bool}
    (ok : ¬ (a gate = true ∧ f.eval (a ∘ visible) = true)) :
    (encode f).eval (blend (scope f) (assignment f a) a) = true := by
  let u := blend (scope f) (assignment f a) a
  have later : u (node (f.length+1)) = false :=
    (prefix_at (f := f) a (i := f.length+1) (by omega)).trans (by simp [prefixState])
  have start : u (node 0) = true :=
    (prefix_at (f := f) a (i := 0) (by omega)).trans (by simp [prefixState])
  have atEnd : u (node f.length) = f.eval (a ∘ visible) :=
    (prefix_at (f := f) a (i := f.length) (by omega)).trans (by simp [prefixState])
  have atGate : u gate = a gate := external_val (gate_not_scope f) ..
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r in_
  change r.eval u = true
  rcases List.mem_append.mp in_ with fixed | generated
  · rcases List.mem_append.mp fixed with header | reverse
    · simp only [headRows,List.mem_cons,List.not_mem_nil,or_false] at header
      rcases header with rfl | rfl | rfl
      · simp [Clause.eval_cons,Literal.eval,start]
      · simp [Clause.eval_cons,Literal.eval,later]
      · cases checked : f.eval (a ∘ visible) <;> cases g : a gate <;>
          simp [forward,Clause.eval_cons,Literal.eval,atEnd,later,atGate,checked,g] at ok ⊢
    · obtain ⟨i,seen,rfl⟩ := List.mem_map.mp reverse
      have hi : i < f.length+1 := List.mem_range.mp seen
      have one : u (node i) = prefixState f a i := prefix_at a (by omega)
      have two : u (node (i+1)) = prefixState f a (i+1) := prefix_at a (by omega)
      by_cases h : i < f.length
      · rw [prefix_step a h] at two
        cases b : prefixState f a i <;> simp [backward,Clause.eval_cons,Literal.eval,one,two,b]
      · have eq : i = f.length := by omega
        subst i
        simp [backward,Clause.eval_cons,Literal.eval,later]
  · obtain ⟨p,where_,seen⟩ := List.mem_flatMap.mp generated
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨row,i⟩ := p
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp where_)
    change i < f.length at hi
    change f[i] = row at eq
    subst row
    have one : u (node i) = prefixState f a i := prefix_at a (by omega)
    have two : u (node (i+1)) = (prefixState f a i && (f[i] : Clause Nat).eval (a ∘ visible)) :=
      (prefix_at a (by omega)).trans (prefix_step a hi)
    have test : u (label l).1 = a (visible l.1) := external_val (visible_not_scope f _) ..
    cases prefixBit : prefixState f a i
    · simp [forward,Clause.eval_cons,Literal.eval,one,prefixBit]
    · by_cases hit : a (visible l.1) = l.2
      · have row : (f[i] : Clause Nat).eval (a ∘ visible) = true :=
          (Clause.eval_eq_true_iff ..).mpr ⟨l,used,hit⟩
        simp [forward,Clause.eval_cons,Literal.eval,two,prefixBit,row]
      · have opp : a (visible l.1) = !l.2 := by
          cases av : a (visible l.1) <;> cases sign : l.2 <;> simp [av,sign] at hit ⊢
        exact (Clause.eval_eq_true_iff ..).mpr ⟨((label l).1,!(label l).2),
          by simp [forward],test.trans opp⟩

theorem completion_iff (f : CNF Nat) (a : Nat → Bool) :
    (∃ x, (encode f).eval (blend (scope f) x a) = true) ↔
      ¬ (a gate = true ∧ f.eval (a ∘ visible) = true) := by
  constructor
  · rintro ⟨x,yes⟩ ⟨switch,source⟩
    exact forced_end source switch yes
  · exact fun ok => ⟨assignment f a,prefix_checked ok⟩

theorem fails_iff (f : CNF Nat) (a : Nat → Bool) :
    Fails (encode f) (scope f) a ↔ a gate = true ∧ f.eval (a ∘ visible) = true := by
  constructor
  · intro bad
    classical
    by_contra ok
    obtain ⟨x,yes⟩ := (completion_iff f a).mpr ok
    rw [bad x] at yes
    contradiction
  · intro impossible x
    exact Bool.eq_false_of_not_eq_true (fun yes => (completion_iff f a).mp ⟨x,yes⟩ impossible)

def lift (a : Nat → Bool) (v : Nat) : Bool := if v = gate then true else a ((v-3)/2)

theorem lift_gate (a : Nat → Bool) : lift a gate = true := by simp [lift]

theorem lift_visible (a : Nat → Bool) : lift a ∘ visible = a := by
  funext v
  have outside : visible v ≠ gate := by unfold visible gate; omega
  have decode : (visible v-3)/2 = v := by unfold visible; omega
  simp [lift,Function.comp_apply,outside,decode]

theorem failed_exterior_iff_sat (f : CNF Nat) :
    (∃ a, Fails (encode f) (scope f) a) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,bad⟩
    exact ⟨a ∘ visible,((fails_iff f a).mp bad).2⟩
  · rintro ⟨a,yes⟩
    exact ⟨lift a,(fails_iff f _).mpr ⟨lift_gate a,by rwa [lift_visible]⟩⟩

theorem universal_iff_unsat (f : CNF Nat) : Universal (encode f) (scope f) ↔ ¬f.Satisfiable := by
  constructor
  · intro covered sat
    obtain ⟨a,fail⟩ := (failed_exterior_iff_sat f).mpr sat
    obtain ⟨x,yes⟩ := covered a
    rw [fail x] at yes
    contradiction
  · intro no a
    exact (completion_iff f a).mpr (fun h => no ⟨a ∘ visible,h.2⟩)

theorem encode_sat (f : CNF Nat) : (encode f).Satisfiable := by
  let a : Nat → Bool := fun _ => false
  obtain ⟨x,yes⟩ := (completion_iff f a).mpr (by simp [a])
  exact ⟨blend (scope f) x a,yes⟩

end CanonicalResidual.PinSummary.ExteriorScope.Layered
