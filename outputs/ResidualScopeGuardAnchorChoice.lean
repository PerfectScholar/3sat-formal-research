import ResidualScopeGuardAnchorOrder
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

/-! Two incomparable names per level are enough to encode the choice of an anchor cover. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChoice

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorOrder (Precedes chain_exact comparable_of_mem)
open GuardAnchorChain (Lit admits)

def node (v : Nat) (b : Bool) : Nat := 2*v + b.toNat

def block (u v : Nat) : CNF Nat :=
  if u < v then
    [[(node u false,false),(node v false,true)], [(node u false,false),(node v true,true)],
     [(node u true,false),(node v false,true)], [(node u true,false),(node v true,true)]]
  else []

def background (ns : List Nat) : CNF Nat := ns.flatMap fun u => ns.flatMap (block u)

def token (l : Lit) : Lit := (node l.1 l.2,true)

def encode (f : CNF Nat) : CNF Nat := background f.distinctVars ++ f.map (List.map token)

def Language : Set (CNF Nat) := {f | ∃ chain : Clause Nat, admits (f,chain) = true}

private theorem node_half (v : Nat) (b : Bool) : node v b / 2 = v := by
  cases b with
  | false => simp [node]
  | true =>
    simp [node]
    omega

private theorem node_parity (v : Nat) (b : Bool) : node v b % 2 = b.toNat := by
  cases b <;> simp [node]

theorem node_injective {v w : Nat} {b c : Bool} (eq : node v b = node w c) : v = w ∧ b = c := by
  have layer := congrArg (· / 2) eq
  have slot := congrArg (· % 2) eq
  rw [node_half,node_half] at layer
  rw [node_parity,node_parity] at slot
  refine ⟨layer,?_⟩
  cases b <;> cases c <;> simp_all

theorem background_exact (ns : List Nat) (a : Nat → Bool) : (background ns).eval a = true ↔
    ∀ u ∈ ns, ∀ v ∈ ns, u < v → ∀ b c : Bool, a (node u b) = true → a (node v c) = true := by
  simp only [background,CNF.eval_flatMap_eq_true_iff]
  refine forall₂_congr fun u _ => forall₂_congr fun v _ => ?_
  by_cases h : u < v
  · simp only [block,h,ite_true,true_implies]
    cases hf : a (node u false) <;> cases ht : a (node u true) <;>
      simp [Bool.forall_bool,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hf,ht]
    tauto
  · simp [block,h]

theorem background_short (ns : List Nat) : ∀ r ∈ background ns, r.length = 2 := by
  intro r hr
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hu
  by_cases h : u < v
  · simp only [block,h,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl
  · simp [block,h] at hv

theorem exact_frame {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) :
    GuardFactor.frame (encode f) = background f.distinctVars := by
  rw [GuardFactor.frame,encode,List.filter_append]
  have kept : (background f.distinctVars).filter GuardFactor.short = background f.distinctVars :=
    List.filter_eq_self.mpr fun r hr => by simp [GuardFactor.short,background_short _ r hr]
  have dropped : (f.map (List.map token)).filter GuardFactor.short = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨used,ok⟩ := List.mem_filter.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    simp [GuardFactor.short,width c hc] at ok
  simp [kept,dropped]

def levelModel (v : Nat) (zero one : Bool) (n : Nat) : Bool :=
  if n / 2 < v then false else if v < n / 2 then true else if n % 2 = 0 then zero else one

private theorem level_on (v : Nat) (zero one b : Bool) :
    levelModel v zero one (node v b) = if b then one else zero := by
  cases b <;> simp [levelModel,node_half,node_parity]

theorem level_valid (ns : List Nat) (v : Nat) (zero one : Bool) :
    (background ns).eval (levelModel v zero one) = true := by
  apply (background_exact ..).mpr
  intro u _ w _ order b c live
  have low : ¬ u < v := by
    intro earlier
    simp [levelModel,node_half,earlier] at live
  have high : v < w := by omega
  simp [levelModel,node_half,high,Nat.not_lt_of_ge high.le]

theorem incomparable (ns : List Nat) (v : Nat) (s t : Bool) :
    ¬ Precedes (background ns) (node v false,s) (node v true,t) ∧
      ¬ Precedes (background ns) (node v true,t) (node v false,s) := by
  constructor
  · intro claim
    have yes := claim (levelModel v s (!t)) (level_valid ns v s (!t)) (by simp [Literal.eval,level_on])
    cases t <;> simp [Literal.eval,level_on] at yes
  · intro claim
    have yes := claim (levelModel v (!s) t) (level_valid ns v (!s) t) (by simp [Literal.eval,level_on])
    cases s <;> simp [Literal.eval,level_on] at yes

def decode (chain : Clause Nat) (v : Nat) : Bool := chain.any fun l => l.1 == node v true

theorem encode_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) : encode f ∈ Language ↔ f.Satisfiable := by
  constructor
  · rintro ⟨chain,accepted⟩
    have checked := (GuardAnchorChain.admits_exact _).mp accepted
    have paired := (chain_exact _ _).mp checked.2
    rw [exact_frame width] at paired
    refine ⟨decode chain,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    have row : c.map token ∈ encode f := List.mem_append_right _ (List.mem_map_of_mem hc)
    obtain ⟨_,l,hl,present⟩ := (checked.1 _ row).resolve_left (by simp [width c hc])
    obtain ⟨anchor,hit,eq⟩ := List.mem_map.mp present
    obtain ⟨lit,inRow,rfl⟩ := List.mem_map.mp hl
    refine (Clause.eval_eq_true_iff ..).mpr ⟨lit,inRow,?_⟩
    cases sign : lit.2 with
    | true =>
      have hi : anchor.1 = node lit.1 true := by simpa [token,sign] using eq
      exact List.any_eq_true.mpr ⟨anchor,hit,beq_iff_eq.mpr hi⟩
    | false =>
      have lo : anchor.1 = node lit.1 false := by simpa [token,sign] using eq
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨other,there,hi⟩ := List.any_eq_true.mp bad
      have same : anchor = (node lit.1 false,anchor.2) := Prod.ext lo rfl
      have opp : other = (node lit.1 true,other.2) := Prod.ext (beq_iff_eq.mp hi) rfl
      have impossible := incomparable f.distinctVars lit.1 anchor.2 other.2
      have relation := comparable_of_mem paired hit there
      rw [same,opp] at relation
      exact relation.elim impossible.1 impossible.2
  · rintro ⟨a,model⟩
    let ns := f.distinctVars.insertionSort (· ≤ ·)
    let asLit (v : Nat) : Lit := (node v (a v),true)
    let chain := ns.map asLit
    have nsPerm : ns.Perm f.distinctVars := List.perm_insertionSort _ _
    have nsOrd : ns.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    have nsUnique : ns.Nodup := nsPerm.nodup_iff.mpr (CNF.nodup_distinctVars f)
    have nsStrict : ns.Pairwise (· < ·) :=
      (nsOrd.and nsUnique).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have paired : chain.Pairwise (Precedes (background f.distinctVars)) := by
      apply List.pairwise_map.mpr
      refine nsStrict.imp_of_mem ?_
      intro u v hu hv uv x valid yes
      exact (background_exact f.distinctVars x).mp valid u (nsPerm.mem_iff.mp hu) v (nsPerm.mem_iff.mp hv) uv (a u) (a v) yes
    refine ⟨chain,(GuardAnchorChain.admits_exact _).mpr ⟨?_,?_⟩⟩
    · intro r hr
      rcases List.mem_append.mp hr with inBase | inSource
      · exact Or.inl (background_short f.distinctVars r inBase).le
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp inSource
        obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
        have var : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)
        refine Or.inr ⟨by simp [width c hc],token l,List.mem_map_of_mem hl,?_⟩
        exact List.mem_map.mpr ⟨asLit l.1,List.mem_map_of_mem (nsPerm.mem_iff.mpr var),by simp [asLit,token,good]⟩
    · rw [exact_frame width]
      exact (chain_exact _ _).mpr paired

theorem encode_satisfiable {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) : (encode f).Satisfiable := by
  let a (_ : Nat) := true
  refine ⟨a,?_⟩
  rw [encode,CNF.eval_append,Bool.and_eq_true]
  refine ⟨(background_exact ..).mpr (fun _ _ _ _ _ _ _ _ => rfl),?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have nonempty : c ≠ [] := by
    intro eq
    have length := width c hc
    simp [eq] at length
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil c nonempty
  exact (Clause.eval_eq_true_iff ..).mpr ⟨token l,List.mem_map_of_mem used,rfl⟩

theorem encode_shape {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) :
    ∀ r ∈ encode f, r.length = 2 ∨ r.length = 3 ∧ ∀ l ∈ r, l.2 = true := by
  intro r hr
  rcases List.mem_append.mp hr with inBase | inSource
  · exact .inl (background_short _ _ inBase)
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp inSource
    refine .inr ⟨by simp [width c hc],?_⟩
    intro l hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    rfl

def impossible : CNF Nat := [false,true].flatMap fun x => [false,true].flatMap fun y =>
  [false,true].map fun z => [(0,x),(1,y),(2,z)]

private theorem impossible_width : ∀ r ∈ impossible, r.length = 3 := by
  intro r hr
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem impossible_unsat : ¬ impossible.Satisfiable := by
  rintro ⟨a,model⟩
  have bools (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have live : [(0,!(a 0)),(1,!(a 1)),(2,!(a 2))] ∈ impossible :=
    List.mem_flatMap.mpr ⟨_,bools _,List.mem_flatMap.mpr ⟨_,bools _,List.mem_map.mpr ⟨_,bools _,rfl⟩⟩⟩
  have hit := (CNF.eval_eq_true_iff ..).mp model _ live
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2] at hit

def reduce (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then encode f else encode impossible

private theorem checked_width {f : CNF Nat} (h : EUThreeSAT.syntaxCheck f = true) :
    ∀ r ∈ f, r.length = 3 := fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp h r hr).1

theorem reduce_exact (f : CNF Nat) : reduce f ∈ Language ↔ f ∈ EUThreeSAT := by
  cases checked : EUThreeSAT.syntaxCheck f with
  | false =>
    have bad : ¬ f.IsExactThreeDistinct := fun h => Bool.false_ne_true (checked.symm.trans ((EUThreeSAT.syntaxCheck_iff _).mpr h))
    simp [reduce,checked,encode_exact impossible_width,impossible_unsat,EUThreeSAT,bad]
  | true =>
    have good := (EUThreeSAT.syntaxCheck_iff _).mp checked
    simp [reduce,checked,encode_exact (checked_width checked),EUThreeSAT,good]

theorem reduce_satisfiable (f : CNF Nat) : (reduce f).Satisfiable := by
  cases checked : EUThreeSAT.syntaxCheck f with
  | false => simpa [reduce,checked] using encode_satisfiable impossible_width
  | true => simpa [reduce,checked] using encode_satisfiable (checked_width checked)

theorem reduce_shape (f : CNF Nat) :
    ∀ r ∈ reduce f, r.length = 2 ∨ r.length = 3 ∧ ∀ l ∈ r, l.2 = true := by
  cases checked : EUThreeSAT.syntaxCheck f with
  | false => simpa [reduce,checked] using encode_shape impossible_width
  | true => simpa [reduce,checked] using encode_shape (checked_width checked)

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChoice
