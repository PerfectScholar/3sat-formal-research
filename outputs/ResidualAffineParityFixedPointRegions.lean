import ResidualAffineParityFixedPoint

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn Equations)
open Cofactor
open TwoTerminal (mem_local)
open TwoTerminal.SignedIncidence
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions componentQuery region_closed)

def pair (k : Nat) : Support := [selector k,datum k]

def exposed (f : CNF Nat) : Equations := (BatchRepair.expose (build f)).1

private theorem pair_overlap {k l v : Nat} (left : v ∈ pair k) (right : v ∈ pair l) : k = l := by
  rcases List.mem_pair.mp left with h | h <;>
    rcases List.mem_pair.mp right with h' | h' <;>
    simp only [selector,datum] at h h' <;> omega

private theorem row_var {f : CNF Nat} {c j v : Nat} {d b : Bool}
    (used : (v,b) ∈ ordinaryRow f c j d) : v ∈ pair (pack c j d) := by
  rcases List.mem_pair.mp used with first | second
  · exact List.mem_pair.mpr (.inl (congrArg Prod.fst first))
  · exact List.mem_pair.mpr (.inr (congrArg Prod.fst second))

private theorem pair_visible {f : CNF Nat} {c j v : Nat} {d : Bool} (hc : c < f.length) (hj : j < 3)
    (used : v ∈ pair (pack c j d)) : v ∈ (ordinary f).vars := by
  have listed := ordinary_mem.mpr ⟨c,hc,j,hj,d,rfl⟩
  rcases List.mem_pair.mp used with rfl | rfl
  · exact CNF.mem_vars.mpr ⟨_,listed,false,List.mem_cons_self⟩
  · exact CNF.mem_vars.mpr ⟨_,listed,_,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem region_pair {f : CNF Nat} {ns : Support} (listed : ns ∈ regions (ordinary f)) :
    ∃ c < f.length, ∃ j < 3, ∃ d, ∀ v, v ∈ ns ↔ v ∈ pair (pack c j d) := by
  let q := componentQuery (ordinary f)
  have catalogued : ns ∈ Components.catalogue q := Components.discover_mem.mp listed
  obtain ⟨root,active,model⟩ := Blocks.block_cases catalogued
  obtain ⟨r,used,sign,inRow⟩ := CNF.mem_vars.mp
    (CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1)
  obtain ⟨c,hc,j,hj,d,rfl⟩ := ordinary_mem.mp used
  have atRoot : root ∈ pair (pack c j d) := row_var inRow
  refine ⟨c,hc,j,hj,d,fun v => ⟨?_,?_⟩⟩
  · intro seen
    have follows {w : Nat} (chain : Relation.ReflTransGen (Components.hop q) root w) :
        w ∈ pair (pack c j d) := by
      induction chain with
      | refl => exact atRoot
      | tail _ hop before =>
        obtain ⟨_,r,used,⟨sx,hx⟩,⟨sy,hy⟩⟩ := hop
        obtain ⟨c',_,j',_,d',rfl⟩ := ordinary_mem.mp used
        have same := pair_overlap before (row_var hx)
        exact same.symm ▸ row_var hy
    exact follows (Components.block_walk active model seen)
  · intro inPair
    have started : root ∈ ns := model ▸ Components.seed_hit active
    have hits : ordinaryRow f c j d ∈ TwoTerminal.localRows (ordinary f) ns :=
      mem_local.mpr ⟨ordinary_mem.mpr ⟨c,hc,j,hj,d,rfl⟩,(root,sign),inRow,started⟩
    rcases List.mem_pair.mp inPair with rfl | rfl
    · exact region_closed listed hits (l := (_,false)) List.mem_cons_self
    · exact region_closed listed hits (l := (_, (literalAt f c j).2))
        (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem twin_apart (c j : Nat) (d : Bool) : pack c j d ≠ pack c j (!d) := by
  cases d <;> simp only [pack,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem exposed_preserves {f : CNF Nat} {a : Nat → Bool} (before : (board f).Holds a) :
    (exposed f).Holds a :=
  (AffineRows.project_exact (board f) (AffineAbsorption.hidden (build f,[])) a).mpr
    ⟨a,fun _ _ => rfl,before⟩

private theorem exposed_extends {f : CNF Nat} {a : Nat → Bool} (after : (exposed f).Holds a) :
    ∃ b, (board f).Holds b ∧ ∀ v ∈ (ordinary f).vars, b v = a v := by
  obtain ⟨b,agrees,base⟩ := (AffineRows.project_exact (board f) (AffineAbsorption.hidden (build f,[])) a).mp after
  exact ⟨b,base,fun v hv => agrees v (by simp [AffineAbsorption.hidden,build,hv])⟩

theorem exposed_profiles {f : CNF Nat} {c j : Nat} (hj : j < 3) (d x y : Bool) :
    ∃ a, (exposed f).Holds a ∧ a (selector (pack c j d)) = x ∧ a (datum (pack c j d)) = y := by
  let pick := if x then j else if j = 0 then 1 else 0
  have valid : pick < 3 := by
    by_cases chosen : x = true <;> by_cases zero : j = 0 <;> simp [pick,chosen,zero,hj]
  refine ⟨values f (fun _ => y) (fun _ => pick),
    exposed_preserves (values_hold _ _ _ (fun _ _ => valid)),?_⟩
  rw [values_select _ _ _ _ _ _ hj,values_datum _ _ _ _ _ _ hj]
  refine ⟨?_,rfl⟩
  cases x
  · by_cases zero : j = 0
    · simp [pick,zero]
    · simp [pick,zero]
  · simp [pick]

private theorem exposed_twin {f : CNF Nat} {c j : Nat} {a : Nat → Bool} (hc : c < f.length)
    (hj : j < 3) (d : Bool) (holds : (exposed f).Holds a) :
    a (selector (pack c j d)) = a (selector (pack c j (!d))) ∧
      a (datum (pack c j d)) = a (datum (pack c j (!d))) := by
  obtain ⟨b,fit,fixed⟩ := exposed_extends holds
  have values (d' : Bool) : b (selector (pack c j d')) = a (selector (pack c j d')) ∧
      b (datum (pack c j d')) = a (datum (pack c j d')) :=
    ⟨fixed _ (pair_visible hc hj (List.mem_cons_self)),fixed _ (pair_visible hc hj (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  obtain ⟨_,rule⟩ := (board_exact f b).mp fit c hc
  obtain ⟨eq,zero,one⟩ := rule j hj
  rw [(values false).1,(values true).1] at eq
  rw [(values false).2] at zero
  rw [(values true).2] at one
  cases d
  · exact ⟨eq,zero.trans one.symm⟩
  · exact ⟨eq.symm,one.trans zero.symm⟩

theorem patch_pair_exact {f : CNF Nat} {c j : Nat} {d : Bool} {ns : Support} {a b : Nat → Bool}
    (hc : c < f.length) (hj : j < 3) (scope : ∀ v, v ∈ ns ↔ v ∈ pair (pack c j d))
    (base : (exposed f).Holds a) : (exposed f).Holds (patch ns a b) ↔
      a (selector (pack c j d)) = b (selector (pack c j d)) ∧ a (datum (pack c j d)) = b (datum (pack c j d)) := by
  have inside {v : Nat} (used : v ∈ pair (pack c j d)) : patch ns a b v = b v :=
    ite_eq_left (List.contains_iff_mem.mpr ((scope v).mpr used))
  have outside {v : Nat} (used : v ∈ pair (pack c j (!d))) : patch ns a b v = a v :=
    ite_eq_right (fun yes => twin_apart c j d (pair_overlap ((scope v).mp (List.contains_iff_mem.mp yes)) used))
  constructor
  · intro fit
    have ⟨oldSel,oldVal⟩ := exposed_twin hc hj d base
    have ⟨newSel,newVal⟩ := exposed_twin hc hj d fit
    rw [inside List.mem_cons_self,outside List.mem_cons_self] at newSel
    rw [inside (List.mem_cons_of_mem _ List.mem_cons_self),outside (List.mem_cons_of_mem _ List.mem_cons_self)] at newVal
    exact ⟨oldSel.trans newSel.symm,oldVal.trans newVal.symm⟩
  · rintro ⟨agreeSel,agreeVal⟩
    have unchanged : patch ns a b = a := by
      funext v
      by_cases on : v ∈ ns
      · have own := (scope v).mp on
        rw [inside own]
        exact (List.mem_pair.mp own).elim (fun h => h.symm ▸ agreeSel.symm) (fun h => h.symm ▸ agreeVal.symm)
      · exact ite_eq_right (fun h => on (List.contains_iff_mem.mp h))
    rwa [unchanged]

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint
