import ResidualCNFPinHallCofactorSearch

/-! Independent parity blocks realize exponentially many incomparable signed cofactor keys. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.Antichain

open Cslib.Logic.PL Finset
open BoundaryStates (Fits)

def pin (i : Nat) : Nat := 3 * i
def left (i : Nat) : Nat := 3 * i + 1
def right (i : Nat) : Nat := 3 * i + 2

def body (i : Nat) (phase sign : Bool) : Clause Nat :=
  [(left i,sign),(right i,sign ^^ phase)]

def row (i : Nat) (phase sign : Bool) : Clause Nat := (pin i,!phase) :: body i phase sign

def block (i : Nat) : CNF Nat :=
  [row i false false,row i false true,row i true false,row i true true]

def source (n : Nat) : CNF Nat := (List.finRange n).flatMap fun i => block i.val
def scope (n : Nat) : List Nat := (List.finRange n).map fun i => pin i.val
def query {n : Nat} (phase : Fin n → Bool) : Clause Nat :=
  (List.finRange n).map fun i => (pin i.val,phase i)

theorem source_length (n : Nat) : (source n).length = 4 * n := by
  unfold source
  rw [List.length_flatMap]
  simp [block,Nat.mul_comm]

theorem source_rows {n : Nat} {r : Clause Nat} :
    r ∈ source n ↔ ∃ (i : Fin n) (p s : Bool), r = row i.val p s := by
  constructor
  · intro used
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp used
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h | h | h
    · exact ⟨i,false,false,h⟩
    · exact ⟨i,false,true,h⟩
    · exact ⟨i,true,false,h⟩
    · exact ⟨i,true,true,h⟩
  · rintro ⟨i,p,s,rfl⟩
    refine List.mem_flatMap.mpr ⟨i,by simp,?_⟩
    cases p <;> cases s <;> simp [block]

theorem exact_three (n : Nat) : ∀ r ∈ source n, r.length = 3 := by
  intro r used
  obtain ⟨i,p,s,rfl⟩ := source_rows.mp used
  rfl

theorem pin_in (i : Fin n) : pin i.val ∈ scope n := List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem left_out (n i : Nat) : left i ∉ scope n := by
  intro h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  dsimp [pin,left] at eq
  omega

theorem right_out (n i : Nat) : right i ∉ scope n := by
  intro h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  dsimp [pin,right] at eq
  omega

theorem query_pin {n : Nat} (p : Fin n → Bool) (i : Fin n) (v : Bool) :
    (pin i.val,v) ∈ query p ↔ p i = v := by
  constructor
  · intro used
    obtain ⟨j,_,same⟩ := List.mem_map.mp used
    have name := congrArg Prod.fst same
    have index : j = i := by
      apply Fin.ext
      change 3 * j.val = 3 * i.val at name
      omega
    subst j
    exact congrArg Prod.snd same
  · rintro rfl
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem split_block_row (i : Fin n) (p s : Bool) :
    splitRow (scope n,row i.val p s) = ([(pin i.val,!p)], body i.val p s) := by
  simp [splitRow,row,body,pin_in i,left_out,right_out]

def readySource (n : Nat) : Ready := (scope n,source n)

def key {n : Nat} (p : Fin n → Bool) : Key := signature (prepareBook (readySource n),query p)
def cofactor {n : Nat} (p : Fin n → Bool) : CNF Nat := decode ((prepareBook (readySource n)).1,key p)

theorem cofactor_row {n : Nat} (p : Fin n → Bool) (c : Clause Nat) :
    c ∈ cofactor p ↔ ∃ (i : Fin n) (s : Bool), c = body i.val (p i) s := by
  change c ∈ decode ((prepareBook (readySource n)).1,signature (prepareBook (readySource n),query p)) ↔ _
  rw [mem_decoded]
  change (∃ r ∈ source n, (splitRow (scope n,r)).2 = c ∧
    ((splitRow (scope n,r)).1.any (query p).contains) = false) ↔ _
  constructor
  · rintro ⟨r,inSource,eq,active⟩
    obtain ⟨i,phase,sign,rfl⟩ := source_rows.mp inSource
    rw [split_block_row] at eq active
    have phase_eq : p i = phase := by
      have no : (pin i.val,!phase) ∉ query p := by simpa using active
      have other : p i ≠ !phase := fun h => no ((query_pin p i _).mpr h)
      cases phase <;> cases bit : p i <;> simp_all
    exact ⟨i,sign,by simpa only [phase_eq] using eq.symm⟩
  · rintro ⟨i,s,rfl⟩
    refine ⟨row i.val (p i) s,source_rows.mpr ⟨i,p i,s,rfl⟩,?_⟩
    rw [split_block_row]
    have no : (pin i.val,!(p i)) ∉ query p := by
      rw [query_pin]
      cases p i <;> decide
    exact ⟨rfl,by simp [no]⟩

theorem cofactor_eval {n : Nat} (p : Fin n → Bool) (a : Nat → Bool) :
    (cofactor p).eval a = true ↔ ∀ i : Fin n, (a (left i.val) == a (right i.val)) = p i := by
  rw [CNF.eval_eq_true_iff]
  have gate (i : Fin n) (v : Bool) :
      ((body i.val v false).eval a = true ∧ (body i.val v true).eval a = true) ↔
        (a (left i.val) == a (right i.val)) = v := by
    have calcBody (phase sign : Bool) :
        (body i.val phase sign).eval a = ((a (left i.val) == sign) ||
          (a (right i.val) == (sign ^^ phase))) := by simp [body,Clause.eval_cons,Literal.eval]
    rw [calcBody,calcBody]
    cases v <;> cases a (left i.val) <;> cases a (right i.val) <;> decide
  constructor
  · intro sat i
    exact (gate i (p i)).mp ⟨sat _ ((cofactor_row p _).mpr ⟨i,false,rfl⟩),
      sat _ ((cofactor_row p _).mpr ⟨i,true,rfl⟩)⟩
  · intro all r present
    obtain ⟨i,s,rfl⟩ := (cofactor_row p r).mp present
    have both := (gate i (p i)).mpr (all i)
    cases s
    · exact both.1
    · exact both.2

def witness {n : Nat} (p : Fin n → Bool) (v : Nat) : Bool :=
  if h : v / 3 < n then v % 3 == 2 && !(p ⟨v / 3,h⟩) else false

theorem witness_left {n : Nat} (p : Fin n → Bool) (i : Fin n) : witness p (left i.val) = false := by
  have rem : left i.val % 3 = 1 := by unfold left; omega
  simp [witness,rem]

theorem witness_right {n : Nat} (p : Fin n → Bool) (i : Fin n) : witness p (right i.val) = !(p i) := by
  have quotient : right i.val / 3 = i.val := by unfold right; omega
  have rem : right i.val % 3 = 2 := by unfold right; omega
  simp [witness,quotient,rem,i.isLt]

theorem cofactor_has_model {n : Nat} (p : Fin n → Bool) : (cofactor p).eval (witness p) = true := by
  apply (cofactor_eval _ _).mpr
  intro i
  rw [witness_left,witness_right]
  cases p i <;> rfl

theorem cofactor_models_disjoint {n : Nat} {p q : Fin n → Bool} (different : p ≠ q) :
    ¬ ∃ a, (cofactor p).eval a = true ∧ (cofactor q).eval a = true := by
  rintro ⟨a,hp,hq⟩
  exact different (funext fun i => ((cofactor_eval p a).mp hp i).symm.trans
    ((cofactor_eval q a).mp hq i))

private theorem decode_eval_subset (f : CNF Nat) {p q : Key} (sub : p ⊆ q)
    (a : Nat → Bool) (model : (decode (f,q)).eval a = true) : (decode (f,p)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨⟨c,i⟩,kept,rfl⟩ := List.mem_map.mp used
  obtain ⟨indexed,keeps⟩ := List.mem_filter.mp kept
  exact (CNF.eval_eq_true_iff ..).mp model c (List.mem_map.mpr ⟨(c,i),
    List.mem_filter.mpr ⟨indexed,List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp keeps))⟩,rfl⟩)

theorem keys_incomparable {n : Nat} {p q : Fin n → Bool} (different : p ≠ q) :
    ¬ key p ⊆ key q := by
  intro sub
  exact cofactor_models_disjoint different ⟨witness q,
    decode_eval_subset _ sub _ (cofactor_has_model q),cofactor_has_model q⟩

theorem exponential_keys (n : Nat) :
    ((Finset.univ : Finset (Fin n → Bool)).image key).card = 2 ^ n := by
  classical
  have injective : Function.Injective (key (n := n)) := by
    intro p q same
    by_contra distinct
    exact keys_incomparable distinct (by rw [same])
  rw [Finset.card_image_of_injective _ injective,Finset.card_univ]
  simp

#print axioms exact_three
#print axioms cofactor_eval
#print axioms cofactor_models_disjoint
#print axioms keys_incomparable
#print axioms exponential_keys

end CanonicalResidual.CNFPinHall.CofactorKeys.Antichain
