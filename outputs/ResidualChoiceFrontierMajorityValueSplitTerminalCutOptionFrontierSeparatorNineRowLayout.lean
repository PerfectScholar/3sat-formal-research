import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorNineRowLocal

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.NineRow

open Merge (Walk connected connected_exact)

set_option maxHeartbeats 1550000
set_option maxRecDepth 2400
attribute [local irreducible] connected

def layout (pass : Bool) : Shared.Layout := (pins,candidates,[],[costly,supporting pass])

private def gen (pass : Bool) : Query := conditioned (exampleQuery pass) candidates (Shared.zeroWord candidates)

private def hardRegion : List Nat := [6,7,6,8,6,7,8,8,8,8]

private def supportRegion : List Nat := [9,9,9,9,9,9,9]

private theorem graph_exact (pass : Bool) :
    Ports.interiorGraph (gen pass).1 (gen pass).2 = [(7,8),(6,8),(6,7)] := by
  cases pass <;> rfl

private theorem names_exact (pass : Bool) :
    Ports.interiorNames (gen pass).1 (gen pass).2 = hardRegion ++ supportRegion := by
  cases pass <;> rfl

private def near (x y : Nat) : Bool :=
  x == y || ([6,7,8].contains x && [6,7,8].contains y)

private theorem connected_exact_small (x y : Nat) :
    connected [(7,8),(6,8),(6,7)] x y = near x y := by
  let g : Merge.Edges := [(7,8),(6,8),(6,7)]
  let region : List Nat := [6,7,8]
  have endpoints {a b : Nat} (step : Merge.Arc g a b) : a ∈ region ∧ b ∈ region := by
    rcases step with forward | reverse
    · simp only [g,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at forward
      rcases forward with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · simp only [g,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at reverse
      rcases reverse with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have path {a b : Nat} (p : Walk g a b) : a = b ∨ a ∈ region ∧ b ∈ region := by
    induction p with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      rcases ih with rfl | inside
      · exact Or.inr (endpoints step)
      · exact Or.inr ⟨inside.1,(endpoints step).2⟩
  apply Bool.eq_iff_iff.mpr
  change connected g x y = true ↔ (x == y || (region.contains x && region.contains y)) = true
  rw [connected_exact,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.contains_iff_mem]
  refine ⟨fun p => path p,?_⟩
  rintro (rfl | ⟨a,b⟩)
  · exact .refl
  simp only [region,List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
    first | exact .refl | exact .single (Or.inl (by decide)) | exact .single (Or.inr (by decide))

theorem detected_layout (pass : Bool) :
    Shared.layout (exampleQuery pass) (boundaryNames (exampleQuery pass) candidates) = layout pass := by
  have selected : boundaryNames (exampleQuery pass) candidates = candidates := by cases pass <;> rfl
  rw [selected]
  have regions : Shared.scopes (exampleQuery pass) candidates = [hardRegion,supportRegion] := by
    change Ports.parts (gen pass).1 (gen pass).2 = _
    unfold Ports.parts
    rw [graph_exact,names_exact]
    have flood (x : Nat) :
        Ports.flood [(7,8),(6,8),(6,7)] (hardRegion ++ supportRegion) x =
          (hardRegion ++ supportRegion).filter (near x) := by
      unfold Ports.flood
      exact congrArg (fun f : Nat → Bool => (hardRegion ++ supportRegion).filter f)
        (funext (connected_exact_small x))
    change ((hardRegion ++ supportRegion).map
      (Ports.flood [(7,8),(6,8),(6,7)] (hardRegion ++ supportRegion))).dedup = _
    rw [show Ports.flood [(7,8),(6,8),(6,7)] (hardRegion ++ supportRegion) =
      (fun x => (hardRegion ++ supportRegion).filter (near x)) from funext flood]
    rfl
  unfold Shared.layout layout
  rw [regions]
  cases pass <;> rfl

theorem wide_pieces (pass : Bool) : GuardedContext.wideBodies (layout pass) = [costly,supporting pass] := by
  cases pass <;> rfl

theorem ordered_jobs (pass : Bool) :
    SharedSchedules.jobs (layout pass) = [(candidates,costly),(candidates,supporting pass)] := by
  cases pass <;> rfl

def base : Cslib.Logic.PL.CNF Nat := [[(0,true)],[(1,false)]]

theorem seed_exact (pass : Bool) : GuardedContext.seed 1 (layout pass) = some base := by
  cases pass <;> rfl

def exampleModel (pass : Bool) (v : Nat) : Bool :=
  if v == 2 || v == 9 then !pass else (v != 1 && v != 3 && v != 4)

theorem example_pinned_model (pass : Bool) :
    SignedSharing.Source (exampleQuery pass).1 (exampleModel pass) ∧
      exampleModel pass 0 = true ∧ exampleModel pass 1 = false := by
  refine ⟨?_,by cases pass <;> rfl,by cases pass <;> rfl⟩
  intro r used
  cases pass <;>
    (simp only [exampleQuery,costly,supporting,ite_true,ite_false,Bool.false_eq_true,List.cons_append,
       List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
     rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.NineRow
