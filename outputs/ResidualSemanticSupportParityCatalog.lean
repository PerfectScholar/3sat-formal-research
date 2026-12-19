import ResidualPhaseRelativeBorderPortChainTables
import ResidualAffineCertificateNative
import ResidualUniqueAutarky
import CslibFrontier.Logics.Propositional.CSP.ToCNF
import CslibFrontier.Foundations.Data.BitString.ListParity

/-! Replace complete lists of forbidden parity words by affine equations. -/
namespace CanonicalResidual.SemanticSupport.ParityCatalog

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)

def names (r : Clause Nat) : List Nat := (r.map Prod.fst).dedup

def fitsScope (ns : List Nat) (r : Clause Nat) : Bool :=
  (r.all fun l => ns.contains l.1) &&
    (ns.all fun v => r.contains (v,false) ^^ r.contains (v,true))

def fingerprint (ns : List Nat) (r : Clause Nat) : List Bool :=
  ns.map fun v => r.contains (v,false)

private theorem matching_sign {ns : List Nat} {r : Clause Nat} (fit : fitsScope ns r = true)
    {v : Nat} (live : v ∈ ns) (s : Bool) : (v,s) ∈ r ↔ r.contains (v,false) ≠ s := by
  have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).2 v live
  have sign (b : Bool) : (v,b) ∈ r ↔ r.contains (v,b) = true := List.contains_iff_mem.symm
  rw [sign]
  have lookup : r.contains (v,s) = if s then r.contains (v,true) else r.contains (v,false) := by
    cases s <;> rfl
  have truth (x y b : Bool) : (x ^^ y) = true → ((if b then y else x) = true ↔ x ≠ b) := by
    cases x <;> cases y <;> cases b <;> decide
  rw [lookup]
  exact truth _ _ _ hx

theorem fingerprint_exact {ns : List Nat} {r : Clause Nat} (fit : fitsScope ns r = true)
    (a : Nat → Bool) : r.eval a = false ↔ ns.map a = fingerprint ns r := by
  have scope (l : Literal Nat) (hl : l ∈ r) : l.1 ∈ ns :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).1 l hl)
  constructor
  · intro h
    apply List.map_congr_left
    intro v hv
    by_contra ne
    have lit := (matching_sign fit hv (a v)).mpr (Ne.symm ne)
    have sat := (Clause.eval_eq_true_iff a r).mpr ⟨(v,a v),lit,by simp⟩
    simp [h] at sat
  · intro h
    cases hc : r.eval a with
    | false => rfl
    | true =>
      obtain ⟨⟨v,s⟩,hl,hs⟩ := (Clause.eval_eq_true_iff a r).mp hc
      have hv := scope (v,s) hl
      have agree : a v = r.contains (v,false) := List.map_inj_left.mp h v hv
      have he : a v = s := by simpa [Literal.eval,beq_iff_eq] using hs
      exact ((matching_sign fit hv s).mp hl (agree.symm.trans he)).elim

def parityWords (n : Nat) (b : Bool) : List (List Bool) :=
  (bitWords n).filter fun w => wordParity w == b

theorem mem_parityWords (n : Nat) (b : Bool) (w : List Bool) :
    w ∈ parityWords n b ↔ w.length = n ∧ wordParity w = b := by
  simp [parityWords,mem_bitWords]

private theorem parityWords_succ (n : Nat) (b : Bool) :
    parityWords (n+1) b = (parityWords n b).map (false::·) ++
      (parityWords n (!b)).map (true::·) := by
  simp only [parityWords,bitWords,List.filter_append,List.filter_map,Function.comp_def,
    wordParity_cons,Bool.false_xor,Bool.true_xor]
  congr 2
  apply List.filter_congr
  intro w _
  cases b <;> cases wordParity w <;> rfl

theorem parityWords_count (n : Nat) (b : Bool) : (parityWords (n+1) b).length = 2^n := by
  induction n generalizing b with
  | zero => cases b <;> decide
  | succ n ih => rw [parityWords_succ,List.length_append,List.length_map,List.length_map,ih,ih,pow_succ,Nat.mul_two]

private theorem bitWords_nodup (n : Nat) : (bitWords n).Nodup := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    rw [bitWords,List.nodup_append]
    have inj (b : Bool) : Function.Injective (b::· : List Bool → List Bool) :=
      fun _ _ eq => (List.cons.inj eq).2
    refine ⟨ih.map (inj false),ih.map (inj true),?_⟩
    simp

def forbidden (f : CNF Nat) (ns : List Nat) (b : Bool) : List (List Bool) :=
  (((f.filter (fitsScope ns)).map (fingerprint ns)).filter (fun w => wordParity w == b)).dedup

theorem mem_forbidden (f : CNF Nat) (ns : List Nat) (b : Bool) (w : List Bool) :
    w ∈ forbidden f ns b ↔ wordParity w = b ∧
      ∃ r ∈ f, fitsScope ns r = true ∧ fingerprint ns r = w := by
  simp only [forbidden,List.mem_dedup,List.mem_filter,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨⟨r, ⟨hr,fit⟩,rfl⟩,h⟩
    exact ⟨h,r,hr,fit,rfl⟩
  · rintro ⟨h,r,hr,fit,rfl⟩
    exact ⟨⟨r,⟨hr,fit⟩,rfl⟩,h⟩

private theorem forbidden_subset (f : CNF Nat) (ns : List Nat) (b : Bool) :
    forbidden f ns b ⊆ parityWords ns.length b := by
  intro w hw
  obtain ⟨p,r,_,_,rfl⟩ := (mem_forbidden f ns b w).mp hw
  exact (mem_parityWords _ _ _).mpr ⟨List.length_map _,p⟩

def quota (n : Nat) : Nat := ofBits (List.replicate n false ++ [true])

theorem quota_eq (n : Nat) : quota n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ofBits (false :: (List.replicate n false ++ [true])) = _
    change 2 * quota n = _
    rw [ih,pow_succ,Nat.mul_comm]

def complete (f : CNF Nat) (ns : List Nat) (b : Bool) : Bool :=
  !ns.isEmpty && ((forbidden f ns b).length == quota (ns.length-1))

theorem complete_iff (f : CNF Nat) (ns : List Nat) (b : Bool) :
    complete f ns b = true ↔ ns ≠ [] ∧ parityWords ns.length b ⊆ forbidden f ns b := by
  cases ns with
  | nil => simp [complete]
  | cons v ns =>
    let seen := forbidden f (v::ns) b
    let all := parityWords (v::ns).length b
    have uniqSeen : seen.Nodup := List.nodup_dedup _
    have uniqAll : all.Nodup := (bitWords_nodup _).filter _
    have sub : seen.toFinset ⊆ all.toFinset := fun _ h =>
      List.mem_toFinset.mpr (forbidden_subset f _ _ (List.mem_toFinset.mp h))
    have card : all.length = 2^ns.length := parityWords_count _ _
    simp only [complete,List.isEmpty_cons,Bool.not_false,Bool.true_and,beq_iff_eq,
      List.length_cons,Nat.add_sub_cancel,quota_eq,ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
    change seen.length = 2^ns.length ↔ all ⊆ seen
    rw [← card,← List.toFinset_card_of_nodup uniqAll,← List.toFinset_card_of_nodup uniqSeen]
    constructor
    · intro eq w hw
      have same := Finset.eq_of_subset_of_card_le sub (Nat.le_of_eq eq.symm)
      exact List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr hw)
    · intro h
      exact Nat.le_antisymm (Finset.card_le_card sub)
        (Finset.card_le_card fun _ hw => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hw)))

theorem complete_sound {f : CNF Nat} {ns : List Nat} {b : Bool} (a : Nat → Bool)
    (h : complete f ns b = true) (sat : f.eval a = true) : wordParity (ns.map a) = !b := by
  have notSame : wordParity (ns.map a) ≠ b := by
    intro same
    have mem := (mem_parityWords _ _ _).mpr ⟨List.length_map _,same⟩
    obtain ⟨_,r,hr,fit,eq⟩ := (mem_forbidden f ns b (ns.map a)).mp ((complete_iff _ _ _).mp h |>.2 mem)
    have no := (fingerprint_exact fit a).mpr eq.symm
    have yes := (CNF.eval_eq_true_iff a f).mp sat r hr
    simp [no] at yes
  cases b <;> cases hp : wordParity (ns.map a) <;> simp_all

abbrev Key := List Nat × Bool

def candidates (f : CNF Nat) : List Key :=
  ((f.map fun r => (names r,false)) ++ (f.map fun r => (names r,true))).dedup

def selected (f : CNF Nat) : List Key :=
  (candidates f).filter fun q => complete f q.1 q.2

theorem selected_of_scope {f : CNF Nat} {r : Clause Nat} (h : r ∈ f) (b : Bool)
    (full : complete f (names r) b = true) : (names r,b) ∈ selected f := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_dedup.mpr (List.mem_append.mpr ?_),full⟩
  cases b with
  | false => exact Or.inl (List.mem_map_of_mem h)
  | true => exact Or.inr (List.mem_map_of_mem h)

def equation (q : Key) : AffineEquation Nat := ⟨q.1,!q.2⟩

def extract (f : CNF Nat) : XORSAT.System := (selected f).map equation

def excludes (q : Key) (r : Clause Nat) : Bool :=
  fitsScope q.1 r && (wordParity (fingerprint q.1 r) == q.2)

def residue (f : CNF Nat) : CNF Nat :=
  let keys := selected f
  f.filter fun r => !(keys.any fun q => excludes q r)

theorem extract_exact (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (extract f).Holds a ∧ (residue f).eval a = true := by
  constructor
  · intro hf
    refine ⟨?_,(CNF.eval_eq_true_iff a _).mpr fun r hr =>
      (CNF.eval_eq_true_iff a f).mp hf r (List.mem_filter.mp hr).1⟩
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    simpa only [equation,AffineEquation.Holds,wordParity_eq_sum] using
      complete_sound a (List.mem_filter.mp hq).2 hf
  · rintro ⟨xorSat,rest⟩
    apply (CNF.eval_eq_true_iff a f).mpr
    intro r hr
    by_cases has : ((selected f).any fun q => excludes q r) = true
    · obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp has
      obtain ⟨fit,tag⟩ := Bool.and_eq_true_iff.mp hit
      have model : wordParity (q.1.map a) = !q.2 := by
        simpa only [equation,AffineEquation.Holds,wordParity_eq_sum] using
          xorSat (equation q) (List.mem_map_of_mem hq)
      cases val : r.eval a with
      | true => rfl
      | false =>
        have same := (fingerprint_exact fit a).mp val
        rw [same,beq_iff_eq.mp tag] at model
        exact ((show q.2 ≠ !q.2 by cases q.2 <;> decide) model).elim
    · exact (CNF.eval_eq_true_iff a _).mp rest r (List.mem_filter.mpr ⟨hr,by simpa using has⟩)

def attempt (f : CNF Nat) : Option Bool :=
  if f.any List.isEmpty then some false
  else if !(XORSAT.solve (extract f)) then some false
  else if (residue f).isEmpty then some true else none

theorem attempt_sound {f : CNF Nat} {b : Bool} (answer : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at answer
  split at answer
  · rename_i empty
    have h : [] ∈ f := by simpa using empty
    have no : ¬f.Satisfiable := by
      rintro ⟨a,ha⟩
      have impossible := (CNF.eval_eq_true_iff a f).mp ha [] h
      contradiction
    simp [← (Option.some.inj answer),no]
  · split at answer
    · rename_i rejected
      have no : ¬f.Satisfiable := by
        rintro ⟨a,ha⟩
        have h := (XORSAT.solve_eq_true_iff _).mpr ⟨a,((extract_exact f a).mp ha).1⟩
        simp [h] at rejected
      simp [← (Option.some.inj answer),no]
    · split at answer
      · rename_i accepted cleared
        have sat : XORSAT.solve (extract f) = true := by simpa using accepted
        obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp sat
        have he : residue f = [] := List.isEmpty_iff.mp cleared
        have model : f.Satisfiable := ⟨a,(extract_exact f a).mpr ⟨ha,by simp [he,CNF.eval]⟩⟩
        simp [← (Option.some.inj answer),model]
      · contradiction

end CanonicalResidual.SemanticSupport.ParityCatalog
