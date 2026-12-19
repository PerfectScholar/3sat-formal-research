import ResidualFourChoiceFeedbackAffineCacheNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.AffineCache.Tests

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.K33Parity (Vertex)
open PhaseJoin.AffineClauseLearning (pin)

set_option maxRecDepth 25000
set_option maxHeartbeats 250000

def gateRows (v : Vertex) : CNF Nat := ProjectionWidth.K33Parity.rows v

def variant (flipped : Bool) : CNF Nat :=
  gateRows (0,1,2,false) ++ gateRows (3,1,2,flipped) ++ [[(3,true)]]

def key : Key := ((0,true),(0,true))

theorem scopes_agree : (variant false).map (List.map Prod.fst) =
    (variant true).map (List.map Prod.fst) := by decide +kernel

theorem key_used (flipped : Bool) : key ∈ keys (variant flipped) := by
  cases flipped <;> decide +kernel

theorem compatible_model : ∃ a, (variant false).eval a = true ∧ Fits a key := by
  refine ⟨fun v => v == 0 || v == 1 || v == 3,?_,rfl,rfl⟩
  decide +kernel

theorem flipped_has_model : (variant true).Satisfiable := by
  refine ⟨fun v => v == 3,?_⟩
  decide +kernel

private theorem width_variant (flipped : Bool) : ∀ c ∈ variant flipped,c.length ≤ 3 := by
  apply (widthCheck_exact _).mp
  cases flipped <;> decide +kernel

private theorem none_of_not_reject {e : Entry} {g : CNF Nat} (wide : e.2.2 = false)
    (no : reply e g ≠ some false) : reply e g = none := by
  simp only [reply,wide,Bool.false_eq_true,↓reduceIte] at no ⊢
  split <;> simp_all

theorem binary_before_both : reply (Feedback.seed (variant false) key) [] = none ∧
    reply (Feedback.seed (variant true) key) [] = none := by
  have both (flipped : Bool) : reply (Feedback.seed (variant flipped) key) [] = none := by
    apply none_of_not_reject (by cases flipped <;> decide +kernel)
    intro bad
    have no := (Feedback.reply_reject_iff (width_variant flipped) (by simp [Thin])
      (List.mem_map_of_mem (key_used flipped))).mp bad
    apply no
    let a : Nat → Bool := fun v => v == 0 || v == 1 || v == 3
    refine ⟨a,?_,rfl,rfl⟩
    cases flipped <;> decide +kernel
  exact ⟨both false,both true⟩

theorem affine_before_both :
    XORSAT.solve (pin key.1 :: core (variant false)) = true ∧
    XORSAT.solve (pin key.1 :: core (variant true)) = true := by
  have both (flipped : Bool) : XORSAT.solve (pin key.1 :: core (variant flipped)) = true := by
    apply (XORSAT.solve_eq_true_iff _).mpr
    let a : Nat → Bool := fun v => v == 0 || v == 1 || (v == 3 && !flipped)
    refine ⟨a,(PhaseJoin.AffineClauseVolume.cons_holds ..).mpr ⟨rfl,?_⟩⟩
    have all : (core (variant flipped)).all (fun e => (e.vars.map a).sum == e.rhs) = true := by
      cases flipped <;> decide +kernel
    exact fun e used => beq_iff_eq.mp (List.all_eq_true.mp all e used)
  exact ⟨both false,both true⟩

private theorem loose_reply {f g : CNF Nat} {p : Key} (root : p ∈ keys f)
    (width : ∀ c ∈ f,c.length ≤ 3) (thin : Thin g) (wide : (Feedback.seed f p).2.2 = false)
    (fits : LocalModel f (rows (setup f) p ++ g) p) : reply (entry (setup f) p) g = none := by
  have no : reply (entry (setup f) p) g ≠ some false :=
    fun reject => (reply_reject_iff width thin root).mp reject fits
  rw [reply_cached root] at no ⊢
  exact none_of_not_reject wide no

theorem merged_separates :
    reply (entry (setup (variant false)) key) [] = none ∧
    reply (entry (setup (variant true)) key) [] = some false := by
  constructor
  · apply loose_reply (key_used false) (width_variant false) (by simp [Thin]) (by decide +kernel)
    obtain ⟨a,model,fits⟩ := compatible_model
    apply (localModel_exact ..).mpr
    refine ⟨a,fits,?_,fun r used _ => (CNF.eval_eq_true_iff ..).mp model r used⟩
    simpa using rows_hold (key_used false) (core_holds model) fits
  · apply (reply_reject_iff (width_variant true) (by simp [Thin]) (key_used true)).mpr
    intro modeled
    obtain ⟨a,fits,bank,nearby⟩ := (localModel_exact ..).mp modeled
    have unit : [(3,true)] ∈ variant true := by decide +kernel
    have positive : a 3 = true := by
      simpa [Clause.eval_cons] using nearby [(3,true)] unit (.inl (by decide))
    have negative : [(3,false)] ∈ rows (setup (variant true)) key := by
      apply (rows_exact (key_used true) _).mpr
      refine ⟨by decide +kernel,?_⟩
      intro b affine pins
      have first := affine ⟨[0,1,2],false⟩ (by decide +kernel)
      have second := affine ⟨[3,1,2],true⟩ (by decide +kernel)
      change b 0 + (b 1 + (b 2 + 0)) = false at first
      change b 3 + (b 1 + (b 2 + 0)) = true at second
      have atZero : b 0 = true := pins.1
      simp only [atZero,add_zero] at first
      simp only [add_zero] at second
      have combine : ∀ y z w : Bool,
          true + (y + z) = false → w + (y + z) = true → w = false := by decide +kernel
      simpa [Clause.eval_cons] using combine _ _ _ first second
    have off := (CNF.eval_eq_true_iff ..).mp bank [(3,false)] (List.mem_append_left _ negative)
    simp [Clause.eval_cons,positive] at off

theorem flipped_pins_impossible : ¬ ∃ a, (variant true).eval a = true ∧ Fits a key := by
  intro model
  obtain ⟨a,original,fits⟩ := model
  have rejected := reply_exact (width_variant true) (g := [])
    (by simp [Thin]) (key_used true) merged_separates.2
  exact Bool.false_ne_true (rejected.mpr ⟨a,original,rfl,fits⟩)

def isolated : CNF Nat := gateRows (0,1,2,false) ++ [[(3,true)]]
def isolatedKey : Key := ((3,true),(3,true))
def clash : CNF Nat := [[(0,true)],[(1,true)],[(2,true)]]

private theorem can_flip {c : Clause Nat} (thin : c.length ≤ 2) :
    ∃ v : Fin 3, ∀ l ∈ c, l.1 ≠ v.val := by
  classical
  by_contra! no
  have contains : ([0,1,2] : List Nat) ⊆ c.map Prod.fst := by
    intro v used
    have small : v < 3 := by simp at used; rcases used with rfl | rfl | rfl <;> decide
    obtain ⟨l,hl,eq⟩ := no ⟨v,small⟩
    exact List.mem_map.mpr ⟨l,hl,eq⟩
  have bound := List.Nodup.length_le_of_subset (show ([0,1,2] : List Nat).Nodup by decide) contains
  simp only [List.length_cons,List.length_nil,List.length_map] at bound
  omega

private theorem remove_true_models (v : Fin 3) :
    isolated.eval (fun x => x != v.val) = true := by
  have all : ∀ j : Fin 3, isolated.eval (fun x => x != j.val) = true := by decide +kernel
  exact all v

theorem shadow_loses_ternary :
    reply (entry (setup isolated) isolatedKey) clash = none := by
  have root : isolatedKey ∈ keys isolated := by decide +kernel
  have width : ∀ c ∈ isolated,c.length ≤ 3 := (widthCheck_exact _).mp (by decide +kernel)
  have thin : Thin clash := by intro c used; simp [clash] at used; rcases used with rfl | rfl | rfl <;> decide
  apply loose_reply root width thin (by decide +kernel)
  refine ⟨fun _ => true,?_,rfl,rfl⟩
  rw [show visible isolated isolatedKey = [[(3,true)]] by decide +kernel,
    CNF.eval_append,CNF.eval_append,Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨v,fresh⟩ := can_flip (rows_thin isolated isolatedKey c used)
  have agrees : c.eval (fun _ => true) = c.eval (fun x => x != v.val) :=
    Clause.eval_congr fun l hl => (bne_iff_ne.mpr (fresh l hl)).symm
  have pinned : Fits (fun x => x != v.val) isolatedKey := by
    have different : 3 ≠ v.val := by have := v.isLt; omega
    exact ⟨bne_iff_ne.mpr different,bne_iff_ne.mpr different⟩
  exact agrees.trans (((rows_exact root c).mp used).2 _ (core_holds (remove_true_models v)) pinned)

theorem clash_has_no_joint_model :
    ¬ ∃ a, (core isolated).Holds a ∧ clash.eval a = true := by
  intro possible
  obtain ⟨a,affine,bank⟩ := possible
  have first : a 0 = true := by
    simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp bank [(0,true)] (by decide)
  have second : a 1 = true := by
    simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp bank [(1,true)] (by decide)
  have third : a 2 = true := by
    simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp bank [(2,true)] (by decide)
  let parity : AffineEquation Nat := ⟨[0,1,2],false⟩
  have included : parity ∈ core isolated := by decide +kernel
  have eq := affine parity included
  have impossible : (true + (true + true)) ≠ false := by decide +kernel
  exact impossible (by simpa [parity,AffineEquation.Holds,first,second,third] using eq)

#eval do
  let containsNegativeUnit flipped :=
    let b := (setup (variant flipped)).2.1
    let t := SharedAffineDenialReplay.condition b (denial key)
    !SharedAffineDenialReplay.survives b t [(3,false)]
  let replies := (containsNegativeUnit false,containsNegativeUnit true)
  IO.println s!"cached negative unit on the two parity controls: {repr replies}"
  if replies != (false,true) then throw (IO.userError "Unexpected conditional affine unit.")

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.AffineCache.Tests
