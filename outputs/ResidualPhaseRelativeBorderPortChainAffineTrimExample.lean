import ResidualPhaseRelativeBorderPortChainAffineFrame

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.BitString

private def ternary : Constraint Table Nat :=
  ⟨⟨3,[[false,false,false],[false,true,true],[true,false,true],[true,true,false]]⟩,[0,1,2]⟩
private def eqPair : Constraint Table Nat := ⟨⟨2,[[false,false],[true,true]]⟩,[1,2]⟩
private def orPair : Constraint Table Nat := ⟨⟨2,[[false,true],[true,false],[true,true]]⟩,[0,3]⟩

def mixed : Tables := [ternary,eqPair,orPair]

private def choice (b : Bool) (v : Nat) : Bool :=
  if v=1 ∨ v=2 then b else v==3

private theorem mixed_model (b : Bool) : mixed.eval Table.sem (choice b)=true := by
  cases b <;> decide

theorem mixed_zero_from_equations {a : Nat → Bool} (model : (board mixed).Holds a) : a 0=false := by
  have first := model ⟨[0,1,2],false⟩ (by decide)
  have same := model ⟨[1,2],false⟩ (by decide)
  change ([a 0,a 1,a 2] : List Bool).sum=false at first
  change ([a 1,a 2] : List Bool).sum=false at same
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [h0,h1,h2,Bool.add_eq_xor] at first same ⊢

private theorem keep_model (c : Constraint Table Nat) (b : Bool) :
    keep (board mixed) c (c.scope.map (choice b))=true := by
  apply (viable_exact _ _).mpr
  refine ⟨choice b,board_sound (mixed_model b),?_⟩
  have paired (ns : List Nat) :
      ns.zip (ns.map (choice b))=ns.map (fun v => (v,choice b v)) := by
    induction ns with
    | nil => rfl
    | cons _ tail ih => simp [ih]
  rw [paired]
  intro l used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  rfl

private theorem reject_one {c : Constraint Table Nat} {w : List Bool} (fixed : (0,true)∈c.scope.zip w) :
    keep (board mixed) c w=false := by
  apply Bool.eq_false_iff.mpr
  intro kept
  obtain ⟨a,model,u⟩ := (viable_exact (board mixed) (c.scope.zip w)).mp kept
  exact Bool.false_ne_true ((mixed_zero_from_equations model).symm.trans (u (0,true) fixed))

attribute [local irreducible] keep

private def ternaryTrim : Constraint Table Nat := ⟨⟨3,[[false,false,false],[false,true,true]]⟩,[0,1,2]⟩
private def orTrim : Constraint Table Nat := ⟨⟨2,[[false,true]]⟩,[0,3]⟩
def mixedTrim : Tables := [ternaryTrim,eqPair,orTrim]

theorem mixed_trimmed : trim (board mixed) mixed=mixedTrim := by
  have a0 : keep (board mixed) ternary [false,false,false]=true := keep_model ternary false
  have a1 : keep (board mixed) ternary [false,true,true]=true := keep_model ternary true
  have a2 : keep (board mixed) ternary [true,false,true]=false := reject_one (by decide)
  have a3 : keep (board mixed) ternary [true,true,false]=false := reject_one (by decide)
  have b0 : keep (board mixed) eqPair [false,false]=true := keep_model eqPair false
  have b1 : keep (board mixed) eqPair [true,true]=true := keep_model eqPair true
  have c0 : keep (board mixed) orPair [false,true]=true := keep_model orPair false
  have c1 : keep (board mixed) orPair [true,false]=false := reject_one (by decide)
  have c2 : keep (board mixed) orPair [true,true]=false := reject_one (by decide)
  have t0 : trimTable (board mixed) ternary=ternaryTrim := by
    change (⟨⟨3,[[false,false,false],[false,true,true],[true,false,true],[true,true,false]].filter
      (keep (board mixed) ternary)⟩,[0,1,2]⟩ : Constraint Table Nat)=ternaryTrim
    simp [a0,a1,a2,a3,ternaryTrim]
  have t1 : trimTable (board mixed) eqPair=eqPair := by
    change (⟨⟨2,[[false,false],[true,true]].filter (keep (board mixed) eqPair)⟩,
      [1,2]⟩ : Constraint Table Nat)=eqPair
    simp [b0,b1]
    rfl
  have t2 : trimTable (board mixed) orPair=orTrim := by
    change (⟨⟨2,[[false,true],[true,false],[true,true]].filter (keep (board mixed) orPair)⟩,
      [0,3]⟩ : Constraint Table Nat)=orTrim
    simp [c0,c1,c2,orTrim]
  change [trimTable (board mixed) ternary,trimTable (board mixed) eqPair,
    trimTable (board mixed) orPair]=mixedTrim
  rw [t0,t1,t2]
  rfl

theorem mixed_untrimmed_declines : screen mixed=none := by
  have pass := (XORSAT.solve_eq_true_iff _).mpr ⟨_,board_sound (mixed_model false)⟩
  have failure : ready mixed=false := by decide
  simp [screen,pass,failure]

theorem mixed_affine_after_trim : ready (trim (board mixed) mixed)=true := by
  rw [mixed_trimmed]
  decide

theorem mixed_accepted : direct mixed=some true := by
  obtain ⟨b,hit⟩ := direct_ready_after_trim mixed_affine_after_trim
  have shape : ∀ c∈mixed, c.scope.length≤3 ∧ c.rel.wellFormed=true := by
    intro c hc
    simp only [mixed,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have yes := (direct_sound (fun c hc => (shape c hc).1) (fun c hc => (shape c hc).2) hit).mpr
    ⟨_,mixed_model false⟩
  rwa [yes] at hit

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame
