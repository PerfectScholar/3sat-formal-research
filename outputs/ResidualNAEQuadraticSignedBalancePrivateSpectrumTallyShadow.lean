import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyShadow

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 2200000

def tag (v : Vector) (a : Nat→Bool) : Bool := AffineProjection.odd ((TallyAffine.parityCore v).countP (Literal.eval a))

theorem tag_exact (v : Vector) (a : Nat→Bool) (b : Bool) : (TallyAffine.equation v b).Holds a↔tag v a=b := by
  unfold TallyAffine.equation tag
  rw [WidePortObstruction.ParityRow.Bank.equation_exact,WidePortObstruction.ParityRow.Bank.odd_target]

def possible (cap : Nat) (r : TallyRow) (b : Bool) : Bool :=
  (TallyProject.reachable cap r.1).any fun z=>r.2.contains z && TallyAffine.residue r.1 b z

def rowShadow (cap : Nat) (r : TallyRow) : Equations :=
  (if possible cap r false then [] else [TallyAffine.equation r.1 true])++
    (if possible cap r true then [] else [TallyAffine.equation r.1 false])

/-- The two equations capture exactly the parity image of the feasible tally set. -/
theorem row_shadow_exact (cap : Nat) (r : TallyRow) (a : Nat→Bool) :
    (rowShadow cap r).Holds a↔possible cap r (tag r.1 a)=true := by
  cases b : tag r.1 a <;> cases p : possible cap r false <;> cases q : possible cap r true <;>
    simp [rowShadow,p,q,AffineSystem.Holds,tag_exact,b]

theorem row_possible (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (a : Nat→Bool)
    (fit : Direction.Holds a r) : possible cap r (tag r.1 a)=true := by
  have live := (TallyProject.reachable_exact cap r.1 valid.1 valid.2 _).mpr ⟨a,rfl⟩
  have residue := (TallyAffine.residue_exact r.1 (tag r.1 a) a).mpr ((tag_exact r.1 a _).mpr rfl)
  unfold possible
  exact List.any_eq_true.mpr ⟨Gram.read a r.1,live,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr fit,residue⟩⟩

def shadow (cap : Nat) (s : TallyState) : Equations := s.1++s.2.flatMap (rowShadow cap)

theorem shadow_exact (cap : Nat) (s : TallyState) (a : Nat→Bool) :
    (shadow cap s).Holds a↔s.1.Holds a ∧ ∀ r∈s.2,possible cap r (tag r.1 a)=true := by
  constructor
  · intro fit
    refine ⟨fun e em=>fit e (List.mem_append_left _ em),?_⟩
    intro r rm
    exact (row_shadow_exact cap r a).mp (fun e em=>fit e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,rm,em⟩)))
  · rintro ⟨linear,rows⟩ e em
    rcases List.mem_append.mp em with old|new
    · exact linear e old
    · obtain ⟨r,rm,hit⟩ := List.mem_flatMap.mp new
      exact (row_shadow_exact cap r a).mpr (rows r rm) e hit

theorem shadow_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Direction.Models s a) : (shadow cap s).Holds a :=
  (shadow_exact cap s a).mpr ⟨fit.1,fun r rm=>row_possible cap r (valid r rm) a (fit.2 r rm)⟩

def allowed (g : Equations) (v : Vector) (b : Bool) : Bool := XORSAT.solve (TallyAffine.equation v b::g)

theorem allowed_of_model (g : Equations) (v : Vector) (a : Nat→Bool) (fit : g.Holds a) : allowed g v (tag v a)=true := by
  unfold allowed
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨a,?_⟩
  intro e em
  rcases List.mem_cons.mp em with same|old
  · rw [same]; exact (tag_exact v a _).mpr rfl
  · exact fit e old

def admitted (g : Equations) (v : Vector) (z : Int) : Bool :=
  (allowed g v false && TallyAffine.residue v false z) || (allowed g v true && TallyAffine.residue v true z)

theorem admitted_of_tag (g : Equations) (v : Vector) (a : Nat→Bool) (z : Int) (fit : g.Holds a)
    (residue : TallyAffine.residue v (tag v a) z=true) : admitted g v z=true := by
  have h := allowed_of_model g v a fit
  cases b : tag v a <;> simp [admitted,b] at h residue ⊢ <;> simp [h,residue]

theorem admitted_of_model (g : Equations) (v : Vector) (a : Nat→Bool) (fit : g.Holds a) :
    admitted g v (Gram.read a v)=true :=
  admitted_of_tag g v a _ fit ((TallyAffine.residue_exact v (tag v a) a).mpr ((tag_exact v a _).mpr rfl))

def universal (cap : Nat) (g : Equations) (r : TallyRow) : Bool :=
  (TallyProject.reachable cap r.1).all fun z=> !admitted g r.1 z || r.2.contains z

def shrink (cap : Nat) (g : Equations) (r : TallyRow) : TallyRow :=
  (r.1,(TallyProject.reachable cap r.1).filter fun z=>r.2.contains z && admitted g r.1 z)

theorem universal_sound (cap : Nat) (g : Equations) (r : TallyRow) (valid : TallyProject.Valid cap r)
    (a : Nat→Bool) (fit : g.Holds a) (full : universal cap g r=true) : Direction.Holds a r := by
  have live := (TallyProject.reachable_exact cap r.1 valid.1 valid.2 _).mpr ⟨a,rfl⟩
  have works := List.all_eq_true.mp full _ live
  have admitted := admitted_of_model g r.1 a fit
  simp [admitted] at works
  exact works

theorem shrink_exact (cap : Nat) (g : Equations) (r : TallyRow) (valid : TallyProject.Valid cap r) (a : Nat→Bool)
    (fit : g.Holds a) : Direction.Holds a (shrink cap g r)↔Direction.Holds a r := by
  have live := (TallyProject.reachable_exact cap r.1 valid.1 valid.2 _).mpr ⟨a,rfl⟩
  have yes := admitted_of_model g r.1 a fit
  change Gram.read a r.1∈(TallyProject.reachable cap r.1).filter (fun z=>r.2.contains z && admitted g r.1 z)↔_
  simp [live,yes,Direction.Holds]

def kept (cap : Nat) (g : Equations) (rs : TallyRows) : TallyRows := rs.filter fun r=> !universal cap g r

def prune (cap : Nat) (s : TallyState) : TallyState :=
  let g := shadow cap s
  (g,(kept cap g s.2).map (shrink cap g))

theorem prune_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models (prune cap s) a↔Direction.Models s a := by
  let g := shadow cap s
  constructor
  · intro fit
    have linear : g.Holds a := fit.1
    refine ⟨(shadow_exact cap s a).mp linear |>.1,?_⟩
    intro r rm
    by_cases full : universal cap g r=true
    · exact universal_sound cap g r (valid r rm) a linear full
    · have present : r∈kept cap g s.2 := List.mem_filter.mpr ⟨rm,by simp [full]⟩
      exact (shrink_exact cap g r (valid r rm) a linear).mp (fit.2 _ (List.mem_map_of_mem present))
  · intro fit
    have linear := shadow_sound cap s valid a fit
    refine ⟨linear,?_⟩
    intro q qm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
    exact (shrink_exact cap g r (valid r (List.mem_filter.mp rm).1) a linear).mpr (fit.2 r (List.mem_filter.mp rm).1)

theorem prune_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (prune cap s) := by
  intro r rm
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  exact valid q (List.mem_filter.mp qm).1

/-- Reconstructing the parity envelope after pruning does not give any stronger
    affine system. Every affine-compatible parity witness survived the pruning. -/
theorem shadow_idempotent (cap : Nat) (s : TallyState) (a : Nat→Bool) :
    (shadow cap (prune cap s)).Holds a↔(shadow cap s).Holds a := by
  let g := shadow cap s
  constructor
  · intro fit
    exact ((shadow_exact cap (prune cap s) a).mp fit).1
  · intro fit
    refine (shadow_exact cap (prune cap s) a).mpr ⟨fit,?_⟩
    intro q qm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
    have live := ((shadow_exact cap s a).mp fit).2 r (List.mem_filter.mp rm).1
    obtain ⟨z,zm,works⟩ := List.any_eq_true.mp live
    obtain ⟨inside,residue⟩ := Bool.and_eq_true_iff.mp works
    have keep := admitted_of_tag g r.1 a z fit residue
    apply List.any_eq_true.mpr
    refine ⟨z,zm,Bool.and_eq_true_iff.mpr ⟨?_,residue⟩⟩
    apply List.contains_iff_mem.mpr
    exact List.mem_filter.mpr ⟨zm,Bool.and_eq_true_iff.mpr ⟨inside,keep⟩⟩

def solve (cap : Nat) (s : TallyState) : Option Bool := TallyAffine.decideAffine (prune cap s)

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  (TallyAffine.decide_affine_exact _ b hit).trans (exists_congr (prune_exact cap s valid))

#print axioms row_shadow_exact
#print axioms shadow_exact
#print axioms prune_exact
#print axioms shadow_idempotent
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyShadow
