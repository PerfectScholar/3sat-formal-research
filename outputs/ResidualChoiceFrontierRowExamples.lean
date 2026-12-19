import ResidualChoiceFrontierRowEliminateNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection.Examples

private def restricted (x y : Nat) : Table :=
  ([x,y],[[none,none],[none,some false],[some false,none]])

private def equality (x y : Nat) : Table := ([x,y],palette.map fun a => [a,a])

private def triangle (f : Nat → Nat → Table) : Network := [f 0 1,f 1 2,f 2 0]

theorem irreducible_inputs_split_after_pivot :
    productCheck (restricted 0 1) [0] = false ∧
    (SemanticScope.emit 3 (triangle restricted) 0).1.length = 2 ∧
    fitsParts 1 (pieces 3 1 (triangle restricted) 0) = true ∧
    SemanticScope.decideEliminate 3 1 (triangle restricted) = none ∧
    decideFactor 3 1 (triangle restricted) = some true ∧
    decideFactor 3 1 (([],[])::triangle restricted) = some false := by
  decide +kernel

theorem equality_controls :
    (triangle restricted).map Prod.fst = (triangle equality).map Prod.fst ∧
    productCheck (SemanticScope.emit 3 (triangle equality) 0) [1] = false ∧
    decideFactor 3 1 (triangle equality) = none ∧
    decideFactor 3 2 (triangle equality) = some true := by
  decide +kernel

private def parity : Table := ([0,1,2],[
  [none,none,none],[none,some true,some true],[some true,none,some true],[some true,some true,none]])

private def productTable : Table :=
  ([0,1,2],([none,some true] : List Value).flatMap fun a =>
    ([none,some true] : List Value).flatMap fun b =>
      ([none,some true] : List Value).map fun c => [a,b,c])

theorem identical_pairwise_marginals_different_factors :
    (project parity [0,1]).2.toFinset = (project productTable [0,1]).2.toFinset ∧
    (project parity [0,2]).2.toFinset = (project productTable [0,2]).2.toFinset ∧
    (project parity [1,2]).2.toFinset = (project productTable [1,2]).2.toFinset ∧
    (blocks 1 parity).map List.length = [3] ∧
    fitsParts 1 (factorize 1 productTable) = true := by
  decide +kernel

private def fixedRow (n : Nat) : Table := (List.range n,[List.replicate n (some true)])

theorem one_row_arbitrary_arity (n : Nat) : ∀ f ∈ factorize 1 (fixedRow n),f.1.length ≤ 1 := by
  apply (factorize_thin_iff 1 (fixedRow n)).mpr
  intro v hv
  refine ⟨[v],fun _ h => (List.mem_singleton.mp h).symm ▸ hv,Nat.le_refl 1,List.mem_singleton_self v,?_⟩
  intro a b yes no
  have ea : (List.range n).map a = List.replicate n (some true) :=
    List.mem_singleton.mp (List.contains_iff_mem.mp yes)
  have eb : (List.range n).map b = List.replicate n (some true) :=
    List.mem_singleton.mp (List.contains_iff_mem.mp no)
  have same := List.map_inj_left.mp (ea.trans eb.symm)
  exact (eval_congr (fun u hu => by
    by_cases atName : u = v <;> simp [mix,atName,same u hu])).trans yes

private def repeatedColumns : Table := ([0,0,1],[[none,some true,some false],[some true,some true,none],[]])

theorem malformed_rows_ignored :
    rows repeatedColumns = [[some true,some true,none]] ∧
    (compact repeatedColumns).1 = [0,1] ∧
    fitsParts 1 (factorize 1 repeatedColumns) = true := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection.Examples
