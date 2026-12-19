import ResidualSelectorJointSubset

/-! A variable-length selector block with a width-three affine presentation. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineDenialFusion (Query)

def sourceVar (v : Nat) : Nat := 3*v
def key (r i k : Nat) : Nat := (r+1)*i+k
def selectVar (r i k : Nat) : Nat := 3*key r i k+1
def prefixVar (r i k : Nat) : Nat := 3*key r i k+2

def prefixParity (s : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => prefixParity s n + s n

theorem prefix_add (a b : Nat → Bool) (n : Nat) :
    prefixParity (fun k => a k+b k) n = prefixParity a n+prefixParity b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixParity,prefixParity,prefixParity,ih]; ac_rfl

theorem prefix_one (p : Nat) (b : Bool) (n : Nat) :
    prefixParity (fun k => if k=p then b else false) n = if p<n then b else false := by
  induction n with
  | zero => simp [prefixParity]
  | succ n ih =>
    rw [prefixParity,ih]
    by_cases before : p<n
    · have neq : n ≠ p := by omega
      simp [before,neq,show p<n+1 by omega,show (false : Bool)=0 by rfl]
    · by_cases atEnd : n=p
      · simp [atEnd,show (false : Bool)=0 by rfl]
      · simp [before,atEnd,show ¬ p<n+1 by omega]
        rfl

private theorem zero_prefix {s : Nat → Bool} (n : Nat) (off : ∀ k<n, s k = false) : prefixParity s n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixParity,ih (fun k hk => off k (by omega)),off n (by omega)]
    rfl

def advanceRow (r i k : Nat) : Eqn := ⟨[prefixVar r i k,selectVar r i k,prefixVar r i (k+1)],false⟩

def chain (r i : Nat) : Equations :=
  ⟨[prefixVar r i 0],false⟩ :: ⟨[prefixVar r i r],true⟩ :: (List.range r).map (advanceRow r i)

def link (r : Nat) (p : Clause Nat × Nat) (k : Nat) : Clause Nat :=
  let l := pickLiteral p.1 k
  [(selectVar r p.2 k,false),(sourceVar l.1,l.2)]

def blockLinks (r : Nat) (p : Clause Nat × Nat) : CNF Nat := (List.range r).map (link r p)

def encode (r : Nat) (f : CNF Nat) : Query :=
  (f.zipIdx.flatMap (fun p => chain r p.2), f.zipIdx.flatMap (blockLinks r))

theorem counts (r : Nat) (f : CNF Nat) :
    (encode r f).1.length = f.length*(r+2) ∧ (encode r f).2.length = f.length*r := by
  have rows (ps : List (Clause Nat × Nat)) : (ps.flatMap fun p => chain r p.2).length = ps.length*(r+2) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      change (chain r p.2 ++ ps.flatMap (fun p => chain r p.2)).length = (ps.length+1)*(r+2)
      have size : (chain r p.2).length = r+2 := by simp [chain]
      rw [List.length_append,size,ih,Nat.succ_mul,Nat.add_comm]
  have ls (ps : List (Clause Nat × Nat)) : (ps.flatMap (blockLinks r)).length = ps.length*r := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp [blockLinks,Nat.succ_mul,ih,Nat.add_comm]
  simp only [encode,rows,ls,List.length_zipIdx,and_self]

theorem widths (r : Nat) (f : CNF Nat) :
    (∀ e ∈ (encode r f).1, e.vars.length ≤ 3) ∧ ∀ c ∈ (encode r f).2, c.length = 2 := by
  constructor
  · intro e found
    obtain ⟨p,_,shape⟩ := List.mem_flatMap.mp found
    simp only [chain,List.mem_cons] at shape
    rcases shape with rfl | rfl | step
    · change 1 ≤ 3
      decide
    · change 1 ≤ 3
      decide
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp step
      exact le_rfl
  · intro c found
    obtain ⟨p,_,shape⟩ := List.mem_flatMap.mp found
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp shape
    rfl

private theorem advance_exact (a : Assignment) (r i k : Nat) : (advanceRow r i k).Holds a ↔
    a (prefixVar r i (k+1)) = a (prefixVar r i k) + a (selectVar r i k) := by
  have check (x y z : Bool) : x+(y+(z+0)) = false ↔ z=x+y := by cases x <;> cases y <;> cases z <;> decide
  exact check _ _ _

theorem chain_exact (a : Assignment) (r i : Nat) : (chain r i).Holds a ↔
    a (prefixVar r i 0) = false ∧ a (prefixVar r i r) = true ∧
      ∀ k<r, a (prefixVar r i (k+1)) = a (prefixVar r i k) + a (selectVar r i k) := by
  simp only [chain,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_map,List.mem_range,advance_exact]
  have pin (k : Nat) (b : Bool) : (AffineEquation.mk [prefixVar r i k] b).Holds a ↔ a (prefixVar r i k) = b := by
    change a (prefixVar r i k)+0 = b ↔ _
    rw [add_zero]
  rw [pin,pin]

theorem parity_of_board {r : Nat} {f : CNF Nat} {a : Assignment} (board : (encode r f).1.Holds a)
    {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) : prefixParity (a ∘ selectVar r p.2) r = true := by
  have localRows : (chain r p.2).Holds a := fun e he => board e (List.mem_flatMap.mpr ⟨p,hp,he⟩)
  obtain ⟨base,last,step⟩ := (chain_exact a r p.2).mp localRows
  have evolve (n : Nat) (bound : n≤r) : a (prefixVar r p.2 n) = prefixParity (a ∘ selectVar r p.2) n := by
    induction n with
    | zero => exact base
    | succ n ih => rw [step n (by omega),prefixParity,ih (by omega)]; rfl
  rw [← evolve r le_rfl,last]

def assemble (r : Nat) (originals : Assignment) (s : Nat → Nat → Bool) : Assignment := fun v =>
  let index := (v/3)/(r+1)
  let slot := (v/3)%(r+1)
  match v%3 with
  | 0 => originals (v/3)
  | 1 => s index slot
  | _ => prefixParity (s index) slot

theorem assemble_source (r : Nat) (a : Assignment) (s : Nat → Nat → Bool) :
    assemble r a s ∘ sourceVar = a := by
  funext v
  have m : sourceVar v % 3 = 0 := by unfold sourceVar; omega
  have d : sourceVar v / 3 = v := by unfold sourceVar; omega
  simp [assemble,Function.comp_apply,m,d]

private theorem key_div (r i k : Nat) (h : k≤r) : key r i k / (r+1) = i := by
  rw [key,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]

private theorem key_mod (r i k : Nat) (h : k≤r) : key r i k % (r+1) = k := by
  rw [key,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem assemble_select (r : Nat) (a : Assignment) (s : Nat → Nat → Bool) (i k : Nat) (h : k≤r) :
    assemble r a s (selectVar r i k) = s i k := by
  have m : selectVar r i k % 3 = 1 := by unfold selectVar; omega
  have d : selectVar r i k / 3 = key r i k := by unfold selectVar; omega
  simp [assemble,m,d,key_div r i k h,key_mod r i k h]

theorem assemble_prefix (r : Nat) (a : Assignment) (s : Nat → Nat → Bool) (i k : Nat) (h : k≤r) :
    assemble r a s (prefixVar r i k) = prefixParity (s i) k := by
  have m : prefixVar r i k % 3 = 2 := by unfold prefixVar; omega
  have d : prefixVar r i k / 3 = key r i k := by unfold prefixVar; omega
  simp [assemble,m,d,key_div r i k h,key_mod r i k h]

theorem assembled_board (r : Nat) (f : CNF Nat) (a : Assignment) (s : Nat → Nat → Bool)
    (odd : ∀ p ∈ f.zipIdx, prefixParity (s p.2) r = true) : (encode r f).1.Holds (assemble r a s) := by
  intro e he
  obtain ⟨p,hp,within⟩ := List.mem_flatMap.mp he
  refine (chain_exact _ _ _).mpr ⟨?_,?_,?_⟩ e within
  · rw [assemble_prefix _ _ _ _ _ (by omega)]; rfl
  · rw [assemble_prefix _ _ _ _ _ le_rfl,odd p hp]
  · intro k h
    simp only [assemble_prefix _ _ _ _ _ (by omega : k+1≤r),assemble_prefix _ _ _ _ _ (by omega : k≤r),
      assemble_select _ _ _ _ _ (by omega : k≤r),prefixParity]

theorem link_exact (r : Nat) (a : Assignment) (p : Clause Nat × Nat) (k : Nat) : (link r p k).eval a = true ↔
    (a (selectVar r p.2 k) = true → (pickLiteral p.1 k).eval (a ∘ sourceVar) = true) := by
  cases hs : a (selectVar r p.2 k) <;> simp [link,Clause.eval_cons,Literal.eval,hs,Function.comp_apply]

theorem chosen_links_exact {r : Nat} {f chosen : CNF Nat} (sub : chosen ⊆ (encode r f).2) (a : Assignment) :
    chosen.eval a = true ↔ ∀ p ∈ f.zipIdx, ∀ k<r, link r p k ∈ chosen →
      (a (selectVar r p.2 k) = true → (pickLiteral p.1 k).eval (a ∘ sourceVar) = true) := by
  constructor
  · intro h p hp k hk mem
    exact (link_exact r a p k).mp ((CNF.eval_eq_true_iff ..).mp h _ mem)
  · intro each
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨p,hp,pick⟩ := List.mem_flatMap.mp (sub hc)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp pick
    exact (link_exact r a p k).mpr (each p hp k (List.mem_range.mp hk) hc)

def full (r : Nat) (chosen : CNF Nat) (p : Clause Nat × Nat) : Bool :=
  (List.range r).all (fun k => chosen.contains (link r p k))

def projected (r : Nat) (f chosen : CNF Nat) : CNF Nat :=
  (f.zipIdx.filter (full r chosen)).map Prod.fst

theorem full_exact (r : Nat) (chosen : CNF Nat) (p : Clause Nat × Nat) : full r chosen p = true ↔
    ∀ k<r, link r p k ∈ chosen := by
  simp only [full,List.all_eq_true,List.mem_range,List.contains_iff_mem]

private theorem original_clause {r : Nat} (wide : 3≤r) (a : Assignment) {c : Clause Nat}
    (ok : 0<c.length ∧ c.length≤3) : c.eval a = true ↔ ∃ k<r, (pickLiteral c k).eval a = true := by
  constructor
  · intro sat
    rw [pick_exact a ok.1 ok.2,Bool.or_eq_true,Bool.or_eq_true] at sat
    rcases sat with (h | h) | h
    · exact ⟨0,by omega,h⟩
    · exact ⟨1,by omega,h⟩
    · exact ⟨2,by omega,h⟩
  · rintro ⟨k,_,sat⟩
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨pickLiteral c k,?_,(Literal.eval_eq_true_iff ..).mp sat⟩
    by_cases inside : k < c.length
    · rw [pickLiteral,List.getD_eq_getElem _ _ inside]
      exact List.getElem_mem inside
    · cases c with
      | nil => simp at ok
      | cons l ls =>
        change (l::ls)[k]?.getD l ∈ l::ls
        rw [List.getElem?_eq_none (by omega)]
        exact List.mem_cons_self

theorem pointwise {r : Nat} (wide : 3≤r) {f chosen : CNF Nat}
    (valid : ∀ c ∈ f, 0<c.length ∧ c.length≤3) (sub : chosen ⊆ (encode r f).2) (a : Assignment) :
    (∃ b : Assignment, b ∘ sourceVar = a ∧ (encode r f).1.Holds b ∧ chosen.eval b = true) ↔
      (projected r f chosen).eval a = true := by
  have cf p (hp : p ∈ f.zipIdx) : 0<p.1.length ∧ p.1.length≤3 := by
    obtain ⟨i,eq⟩ := List.mem_zipIdx' hp
    apply valid
    rw [eq]
    exact List.getElem_mem i
  have proj (a : Assignment) : (projected r f chosen).eval a = true ↔
      ∀ p ∈ f.zipIdx, full r chosen p = true → p.1.eval a = true := by
    simp only [projected,CNF.eval_eq_true_iff,List.forall_mem_map,List.forall_mem_filter]
  constructor
  · rintro ⟨b,rfl,board,ok⟩
    apply (proj _).mpr
    intro p hp completed
    obtain ⟨k,hk,on⟩ : ∃ k<r, b (selectVar r p.2 k) = true := by
      by_contra absent
      push Not at absent
      have zero := zero_prefix r (fun k hk => Bool.eq_false_of_not_eq_true (absent k hk))
      exact Bool.noConfusion (zero.symm.trans (parity_of_board board hp))
    apply (original_clause wide _ (cf p hp)).mpr
    exact ⟨k,hk,(chosen_links_exact sub b).mp ok p hp k hk ((full_exact _ _ _).mp completed k hk) on⟩
  · intro ok
    have available (p : Clause Nat × Nat) (hp : p ∈ f.zipIdx) :
        ∃ k<r, link r p k ∈ chosen → (pickLiteral p.1 k).eval a = true := by
      by_cases complete : full r chosen p = true
      · obtain ⟨k,hk,lit⟩ := (original_clause wide a (cf p hp)).mp ((proj a).mp ok p hp complete)
        exact ⟨k,hk,fun _ => lit⟩
      · have missing := mt (full_exact r chosen p).mpr complete
        push Not at missing
        obtain ⟨k,hk,no⟩ := missing
        exact ⟨k,hk,fun h => (no h).elim⟩
    have indexed (i : Nat) (hi : i < f.length) : (f.getD i [],i) ∈ f.zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      rw [List.getElem?_eq_getElem hi,List.getD_eq_getElem _ _ hi]
    let picked (i : Nat) := if h : i<f.length then Classical.choose (available _ (indexed i h)) else 0
    have slot p (hp : p ∈ f.zipIdx) : picked p.2 < r ∧
        (link r p (picked p.2) ∈ chosen → (pickLiteral p.1 (picked p.2)).eval a = true) := by
      obtain ⟨i,eq⟩ := List.mem_zipIdx' hp
      have shape : (f.getD p.2 [],p.2) = p := Prod.ext ((List.getD_eq_getElem _ _ i).trans eq.symm) rfl
      unfold picked
      rw [dite_eq_left i]
      generalize h : Classical.choose (available _ (indexed p.2 i)) = k
      have spec := Classical.choose_spec (available _ (indexed p.2 i))
      rw [h,shape] at spec
      exact spec
    let s (i j : Nat) : Bool := if j = picked i then true else false
    let b := assemble r a s
    have ab : b ∘ sourceVar = a := assemble_source _ _ _
    refine ⟨b,ab,assembled_board _ _ _ _ ?_,(chosen_links_exact sub b).mpr ?_⟩
    · intro p hp
      change prefixParity (fun j => if j = picked p.2 then true else false) r = true
      rw [prefix_one,ite_eq_left (slot p hp).1]
    · intro p hp k hk mem active
      change assemble r a s (selectVar r p.2 k) = true at active
      have same : k = picked p.2 := by simpa [assemble_select _ _ _ _ _ (Nat.le_of_lt hk),s] using active
      rw [ab,same]
      exact (slot p hp).2 (same ▸ mem)

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.counts
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.widths
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.pointwise
