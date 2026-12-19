import ResidualColourEdgeCutFactorNative

namespace CanonicalResidual.ColourApexFold.EdgeCutFactor.Controls

def chain : Graph :=
  (List.range 6,[(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(4,5)])

def triangles : List (List Nat) := [[0,1,2],[1,2,3],[2,3,4],[3,4,5]]

theorem chain_one_cut_misses : CutFactor.locate chain = none := by decide +kernel

theorem chain_first_cut : locate chain = some ((1,2),[0]) := by decide +kernel

theorem chain_factor : factor chain = triangles := by decide +kernel

theorem chain_solver : solveGraph chain = some true := by
  change CutFactor.solvePieces (CutFactor.prepare chain) (factor chain) = some true
  rw [chain_factor]
  apply CutFactor.solve_pieces_accepts
  intro xs used
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> decide +kernel

def discord : Graph :=
  (List.range 7,[(0,2),(0,3),(1,2),(1,3),(2,3),(0,5),(0,6),(4,5),(4,6),(5,6),(1,4)])

def discordCut : Cut := ((0,1),[2,3])

theorem discord_enclosed : TwoPortProjection.Enclosed discord discordCut.1 discordCut.2 := by
  have checked : TwoPortProjection.closedCheck (discord,discordCut) = true := by decide +kernel
  exact (TwoPortProjection.closedCheck_exact (discord,discordCut)).mp checked

theorem discord_gate : atPair discord discordCut.1 = none := by decide +kernel

private theorem proper_from_edges (g : Graph) (paint : Nat → Fin 3)
    (checks : g.2.all (fun e => paint e.1 != paint e.2) = true) : Proper g paint := by
  intro x _ y _ link
  rcases adjacent_iff.mp link with h | h
  · exact bne_iff_ne.mp (List.all_eq_true.mp checks (x,y) h)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp checks (y,x) h)).symm

theorem discord_separate_models :
    Colourable (induce discord (left discord discordCut)) 3 ∧
      Colourable (induce discord (right discord discordCut)) 3 := by
  let a (v : Nat) : Fin 3 := if v = 2 then 1 else if v = 3 then 2 else 0
  let b (v : Nat) : Fin 3 := if v = 1 ∨ v = 5 then 1 else if v = 6 then 2 else 0
  exact ⟨⟨a,proper_from_edges _ a (by decide +kernel)⟩,
    ⟨b,proper_from_edges _ b (by decide +kernel)⟩⟩

private theorem diamond {a b x y : Fin 3} :
    a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → a = b := by
  have check : ∀ a b x y : Fin 3,a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → a = b := by decide +kernel
  exact check a b x y

theorem discord_not_colourable : ¬ Colourable discord 3 := by
  rintro ⟨paint,fit⟩
  have ne (x y : Nat) (hx : x ∈ discord.1) (hy : y ∈ discord.1) (edges : (x,y) ∈ discord.2) :
      paint x ≠ paint y := fit x hx y hy (adjacent_iff.mpr (.inl edges))
  have equal01 : paint 0 = paint 1 := diamond (ne 0 2 (by decide) (by decide) (by decide))
    (ne 0 3 (by decide) (by decide) (by decide)) (ne 1 2 (by decide) (by decide) (by decide))
    (ne 1 3 (by decide) (by decide) (by decide)) (ne 2 3 (by decide) (by decide) (by decide))
  have equal04 : paint 0 = paint 4 := diamond (ne 0 5 (by decide) (by decide) (by decide))
    (ne 0 6 (by decide) (by decide) (by decide)) (ne 4 5 (by decide) (by decide) (by decide))
    (ne 4 6 (by decide) (by decide) (by decide)) (ne 5 6 (by decide) (by decide) (by decide))
  exact ne 1 4 (by decide) (by decide) (by decide) (equal01.symm.trans equal04)

end CanonicalResidual.ColourApexFold.EdgeCutFactor.Controls
