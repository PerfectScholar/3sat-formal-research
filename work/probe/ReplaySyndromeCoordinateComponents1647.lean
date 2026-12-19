import AffineConditionalSyndromeCoordinateComponentsNative
import AffineConditionalSyndromeCoordinateCutLower

namespace BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents.Replay

open Cslib Cslib.BitString

set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

def leftLocal : Options := [[false,false,false],[true,false,false],[false,true,false]]
def rightLocal : Options := [[false,false,false],[true,false,false],[false,false,true]]

def frame (n : Nat) : List Nat := List.range (3*n)

def sources (n : Nat) (opts : Options) : List (Nat × Options) :=
  (List.range n).map (fun j => (j,opts))

def painted (n : Nat) (opts : Options) : Blocks :=
  Occurrence.paintBlocks (frame n) (· / 3) (fun i w => w.getD (i%3) false) (sources n opts)

def left (n : Nat) : Blocks := painted n leftLocal

def right (n : Nat) : Blocks := painted n rightLocal

def zeroTarget (n : Nat) : Bits := (frame n).map (fun _ => false)

def negativeTarget (n : Nat) : Bits := (frame n).map (fun j => j < 3)

def positive (n : Nat) : Instance := (zeroTarget n,left n ++ right n)

def negative (n : Nat) : Instance := (negativeTarget n,left n ++ right n)

private def chooseBit {n : Nat} (p : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then p ⟨i,h⟩ else false

private def liveWord {n : Nat} (p : Fin n → Bool) : Word (frame n).length :=
  fun i => (i.val%3 == 0) && chooseBit p (i.val/3)

private theorem liveWord_injective (n : Nat) :
    Function.Injective (liveWord (n := n)) := by
  intro p q same
  funext i
  let slot : Fin (frame n).length := ⟨3*i.val,by
    simp only [frame,List.length_range]
    omega⟩
  have read (r : Fin n → Bool) : liveWord r slot = r i := by
    have quot : (3*i.val)/3 = i.val := by omega
    have rem : (3*i.val)%3 = 0 := by omega
    simp only [liveWord,slot,rem,quot,beq_self_eq_true,Bool.true_and,chooseBit,dite_eq_left i.isLt]
  simpa only [read] using congrFun same slot

private theorem source_names (n : Nat) (b : Options) : (sources n b).map Prod.fst = List.range n := by
  simp [sources,List.map_map,Function.comp_def]

private theorem liveWord_in {n : Nat} (p : Fin n → Bool) {b : Options}
    (permit : ∀ x : Bool,[x,false,false] ∈ b) :
    liveWord p ∈ choices (frame n).length (painted n b) := by
  have nd : ((sources n b).map Prod.fst).Nodup := by rw [source_names]; exact List.nodup_range
  apply (Occurrence.tagged_choices _ _ _ _ nd _).mpr
  refine ⟨fun i => [chooseBit p i,false,false],?_,?_⟩
  · intro s hs
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    exact permit _
  · intro i
    have size : i.val < 3*n := by simpa [frame] using i.isLt
    have idx : i.val/3 ∈ List.range n := List.mem_range.mpr (by omega)
    have rem : i.val%3 = 0 ∨ i.val%3 = 1 ∨ i.val%3 = 2 := by omega
    simp only [source_names,frame,List.getElem_range,idx,ite_true,liveWord]
    rcases rem with h | h | h <;> simp [h]

private theorem zeroTarget_read (n m : Nat) : ofList m (zeroTarget n) = 0 := by
  funext i
  simp [zeroTarget,ofList,Bool.zero_eq_false]

theorem interleaved_refuses_small_cap {n cap : Nat} (positiveSize : n > 0) (small : cap < 2^n) :
    run cap (positive n).1 (positive n).2 = none := by
  have nonempty : left n ≠ [] := by
    intro eq
    have length := congrArg List.length eq
    simp [left,painted,Occurrence.paintBlocks,sources] at length
    omega
  have lower (m : Nat) (width : m = (zeroTarget n).length) (code : (Fin n → Bool) → Word m)
      (inj : Function.Injective code) (hL : ∀ p, code p ∈ choices m (left n))
      (hR : ∀ p, code p ∈ choices m (right n)) {v : Bool}
      (got : run cap (zeroTarget n) (left n ++ right n) = some v) : 2^n ≤ cap := by
    subst m
    have supplies (p : Fin n → Bool) : ∃ w ∈ choices (zeroTarget n).length (right n),
        code p + w = ofList (zeroTarget n).length (zeroTarget n) := by
      refine ⟨code p,hR p,?_⟩
      rw [zeroTarget_read]
      funext i
      change code p i + code p i = (0 : Bool)
      cases code p i <;> rfl
    simpa [Fintype.card_fun] using cut_solution_lower nonempty code inj hL supplies got
  have hL (p : Fin n → Bool) : liveWord p ∈ choices (frame n).length (left n) :=
    liveWord_in p (fun b => by cases b <;> decide)
  have hR (p : Fin n → Bool) : liveWord p ∈ choices (frame n).length (right n) :=
    liveWord_in p (fun b => by cases b <;> decide)
  have eq : (frame n).length = (zeroTarget n).length := by simp [zeroTarget]
  change run cap (zeroTarget n) (left n ++ right n) = none
  cases found : run cap (zeroTarget n) (left n ++ right n) with
  | none => rfl
  | some v => exact (Nat.not_le_of_gt small (lower _ eq liveWord (liveWord_injective n) hL hR found)).elim

private def observations (n : Nat) :=
  let sat := positive n
  let unsat := negative n
  ((layout sat.2).map List.length, (prefixTable sat.1 [zeroWord sat.1] (right n) (left n)).length,
    (prefixTable unsat.1 [zeroWord unsat.1] (right n) (left n)).length,
    (RePair.findPair sat).isNone, RePair.solve 2 sat, RePair.solve 2 unsat, attempt sat,attempt unsat)

theorem replay_quiet : RePair.findPair (positive 3) = none := by decide +kernel

theorem replay_old_refuses :
    RePair.solve 2 (positive 3) = none ∧ RePair.solve 2 (negative 3) = none := by decide +kernel

theorem replay_components_decide :
    attempt (positive 3) = some true ∧ attempt (negative 3) = some false := by decide +kernel

private def withSharedCap (cap : Nat) (q : Instance) : Option Bool :=
  if within q then
    combine ((layout q.2).map (fun bs => run cap (part q.1 bs).1 bs))
  else some false

theorem replay_same_cap_decides :
    withSharedCap 2 (positive 3) = some true ∧
      withSharedCap 2 (negative 3) = some false := by decide +kernel

theorem replay_default_unpartitioned_refuses : adaptive (positive 14) = none := by
  exact interleaved_refuses_small_cap (n := 14) (by decide) (by decide +kernel)

#eval observations 3
#eval observations 6
#eval ((encInstance (positive 14)).length+1,
  (RePair.regularize (positive 14) == positive 14), (RePair.findPair (positive 14)).isNone,
  attempt (positive 14),attempt (negative 14))

end BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents.Replay

