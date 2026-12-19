import ResidualAffineObservationRankPrivateGroupExteriorLower
import AffineProjectionBlowup

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.BoundaryLower

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupMass (locked locked_exact)
open AffinePivotDefect (F₂ bit_cases)
open AffineProjectionBlowup (Variable Word Goal both valuation ordinaryHolds encoding
  small_encoding_projects small_encoding_width small_encoding_length)

set_option maxHeartbeats 2100000
set_option maxRecDepth 18400

def name {n : Nat} : Variable n → Nat
  | .left i => 2*i.val
  | .right i => 2*i.val+1
  | .select i => 2*n+i.val
  | .carry j => 3*n+j

private theorem name_injective (n : Nat) : Function.Injective (name (n := n)) := by
  intro a b same
  cases a <;> cases b <;> simp only [name] at same
  all_goals first
    | omega
    | (congr 1; omega)

private def bit (b : Bool) : F₂ := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

private theorem bit_read (b : F₂) : bit (decide (b = 1)) = b := by
  rcases bit_cases b with rfl | rfl <;> decide

private theorem bit_one (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> decide

def emitLit {n : Nat} (l : Variable n × F₂) : Literal Nat := (name l.1,decide (l.2 = 1))

def encoded (n : Nat) : CNF Nat := (encoding n).map (List.map emitLit)

def source (n : Nat) : Query := ([],encoded n)

theorem encoded_width (n : Nat) (c : Clause Nat) (listed : c ∈ encoded n) : c.length ≤ 3 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp listed
  simpa only [List.length_map] using small_encoding_width n r hr

theorem encoded_length (n : Nat) : (encoded n).length = 5*n+2 := by
  simpa only [encoded,List.length_map] using small_encoding_length n

theorem encoded_label_bound (n : Nat) {c : Clause Nat} (listed : c ∈ encoded n)
    {l : Literal Nat} (occurs : l ∈ c) : l.1 ≤ 4*n := by
  obtain ⟨sourceClause,used,rfl⟩ := List.mem_map.mp listed
  obtain ⟨original,seen,rfl⟩ := List.mem_map.mp occurs
  change name original.1 ≤ 4*n
  rcases List.mem_append.mp used with endpoints | blocks
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at endpoints
    rcases endpoints with rfl | rfl <;>
      obtain rfl := List.mem_singleton.mp seen <;> simp [name] <;> omega
  · obtain ⟨r,hr,part⟩ := List.mem_flatten.mp blocks
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have limit := i.isLt
    simp only [AffineProjectionBlowup.block,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    all_goals (rcases seen with rfl | rfl | rfl) <;> simp [name] <;> omega

private theorem emitted_exact (n : Nat) (a : Assignment) :
    (encoded n).eval a = true ↔ ordinaryHolds (fun v => bit (a (name v))) (encoding n) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro trueForm r hr
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (trueForm _ (List.mem_map_of_mem hr))
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp hl
    refine ⟨old,seen,?_⟩
    change a (name old.1) = decide (old.2 = 1) at yes
    exact (congrArg bit yes).trans (bit_read _)
  · intro trueForm c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,yes⟩ := trueForm r hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨emitLit l,List.mem_map_of_mem hl,
      bit_injective (yes.trans (bit_read _).symm)⟩

private def word (n : Nat) (a : Assignment) : Word n :=
  fun i => (bit (a (2*i.val)),bit (a (2*i.val+1)))

private theorem goal_exact (n : Nat) (a : Assignment) : Goal (word n a) ↔ hitPairs n a := by
  constructor
  · rintro ⟨i,atPair⟩
    exact ⟨i.val,i.isLt,(bit_one _).mp (congrArg Prod.fst atPair),
      (bit_one _).mp (congrArg Prod.snd atPair)⟩
  · rintro ⟨i,hi,left,right⟩
    exact ⟨⟨i,hi⟩,Prod.ext ((bit_one _).mpr left) ((bit_one _).mpr right)⟩

private theorem left_port {n : Nat} (i : Fin n) : name (.left i) ∈ ports n :=
  List.mem_range.mpr (by have := i.isLt; change 2*i.val < 2*n; omega)

private theorem right_port {n : Nat} (i : Fin n) : name (.right i) ∈ ports n :=
  List.mem_range.mpr (by have := i.isLt; change 2*i.val+1 < 2*n; omega)

theorem source_exact (n : Nat) : Exact n (source n) := by
  intro a
  constructor
  · rintro ⟨b,board,yes⟩
    have agree := (locked_exact ..).mp board |>.2
    let pick (i : Fin n) := bit (b (name (.select i)))
    let carry (j : Nat) := bit (b (name (.carry (n := n) j)))
    have same (v : Variable n) : bit (b (name v)) = valuation (word n a) pick carry v := by
      cases v with
      | left i => exact congrArg bit (agree _ (left_port i))
      | right i => exact congrArg bit (agree _ (right_port i))
      | select _ => rfl
      | carry _ => rfl
    have m := (emitted_exact n b).mp yes
    have lifted : ordinaryHolds (valuation (word n a) pick carry) (encoding n) := by
      intro c hc
      obtain ⟨l,hl,hit⟩ := m c hc
      exact ⟨l,hl,(same l.1).symm.trans hit⟩
    exact (goal_exact n a).mp ((small_encoding_projects (word n a)).mp ⟨pick,carry,lifted⟩)
  · intro hit
    classical
    obtain ⟨pick,carry,yes⟩ := (small_encoding_projects (word n a)).mpr ((goal_exact n a).mpr hit)
    let v := valuation (word n a) pick carry
    let b : Assignment := fun j =>
      if h : ∃ z : Variable n, name z = j then decide (v (Classical.choose h) = 1) else a j
    have read (z : Variable n) : bit (b (name z)) = v z := by
      have existsName : ∃ u : Variable n, name u = name z := ⟨z,rfl⟩
      have unique : Classical.choose existsName = z :=
        name_injective n (Classical.choose_spec existsName)
      simp only [b,dite_eq_left existsName,unique,bit_read]
    have common (j : Nat) (hj : j ∈ ports n) : b j = a j := by
      have bound : j < 2*n := List.mem_range.mp hj
      let i : Fin n := ⟨j/2,by omega⟩
      have form : j = 2*i.val ∨ j = 2*i.val+1 := by dsimp [i]; omega
      rcases form with ev | od
      · have num : name (.left i) = j := ev.symm
        have point := read (.left i)
        have old : v (.left i) = bit (a (name (.left i))) := rfl
        rw [old,num] at point
        exact bit_injective point
      · have num : name (.right i) = j := od.symm
        have point := read (.right i)
        have old : v (.right i) = bit (a (name (.right i))) := rfl
        rw [old,num] at point
        exact bit_injective point
    refine ⟨b,(locked_exact ..).mpr ⟨fun _ h => (List.not_mem_nil h).elim,common⟩,?_⟩
    apply (emitted_exact n b).mpr
    intro c hc
    obtain ⟨l,hl,test⟩ := yes c hc
    exact ⟨l,hl,(read l.1).trans test⟩

theorem sourceSize_bound (n : Nat) : sourceSize (source n) ≤ 20*n+9 := by
  have budget (f : CNF Nat) (fits : ∀ c ∈ f, c.length ≤ 3) : (f.map List.length).sum ≤ 3*f.length := by
    induction f with
    | nil => simp
    | cons c cs ih =>
      have first := fits c List.mem_cons_self
      have rest := ih (fun d hd => fits d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have lits : (encoded n).vars.length ≤ 3*(encoded n).length := by
    simpa [CNF.vars,List.length_flatMap,Function.comp_def] using budget _ (encoded_width n)
  change 1 + (encoded n).vars.length + (encoded n).length ≤ 20*n+9
  rw [encoded_length n] at lits ⊢
  omega

/-- The lower bound includes every auxiliary-using exact mixed replacement
for the specified compact width-three input. -/
theorem source_reformulation_lower {t cap : Nat} {q : Query} (positive : 0 < t)
    (preserves : ∀ a : Assignment,
      Satisfiable (locked q.1 (ports (2*t)) a,q.2) ↔
        Satisfiable (locked (source (2*t)).1 (ports (2*t)) a,(source (2*t)).2))
    (fits : ∀ g ∈ PrivateRank.Components.parts ((q.1,ports (2*t)),q.2),
      (PrivateRank.frame ((q.1,ports (2*t)),g)).2.length ≤ cap) :
    2^t ≤ (sourceSize q)^(2^cap+1) :=
  exponential_size_at_fixed_rank positive (fun a => (preserves a).trans (source_exact (2*t) a)) fits

theorem rank_one_obstruction_at_128 :
    ¬ ∀ g ∈ PrivateRank.Components.parts (((source 128).1,ports 128),(source 128).2),
      (PrivateRank.frame (((source 128).1,ports 128),g)).2.length ≤ 1 := by
  intro fits
  have lower := exponential_size_at_fixed_rank (t := 64) (cap := 1) (by decide) (source_exact 128) fits
  have upper := Nat.pow_le_pow_left (sourceSize_bound 128) (2^1+1)
  exact (by decide : ¬ (2 : Nat)^64 ≤ (20*128+9)^(2^1+1)) (lower.trans upper)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.BoundaryLower

