import ResidualColourPairRigidContextDecision
import ResidualAffineBinaryAbsorptionNative

/-! Keep the Boolean values of residual affine rows and enforce their joint realizability. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

abbrev Supports := List (List Nat)

def supports (qs : ChoicesList) : Supports := (pool qs).map AffineEquation.vars

def original (v : Nat) : Nat := 2 * v

def query (ss : Supports) (vs : List Nat) : Nat := 2 * ss.idxOf vs + 1

def rename (e : Eqn) : Eqn := ⟨e.vars.map original,e.rhs⟩

def link (ss : Supports) (vs : List Nat) : Eqn :=
  ⟨vs.map original ++ [query ss vs],false⟩

def valueLiteral (ss : Supports) (e : Eqn) : Literal Nat := (query ss e.vars,e.rhs)

def pairClauses (ss : Supports) (q : Choices) : CNF Nat :=
  q.1.flatMap fun e => q.2.map fun f => [valueLiteral ss e,valueLiteral ss f]

def clauses (ss : Supports) (qs : ChoicesList) : CNF Nat :=
  qs.flatMap (pairClauses ss)

def compile (s : State) : AffineAbsorption.State :=
  let ss := supports s.2
  (s.1.map rename ++ ss.map (link ss),clauses ss s.2)

def Reads (ss : Supports) (b a : Nat → Bool) : Prop :=
  ∀ vs ∈ ss, b (query ss vs) = (vs.map a).sum

private theorem support_of_left {qs : ChoicesList} {q : Choices} (present : q ∈ qs)
    {e : Eqn} (used : e ∈ q.1) : e.vars ∈ supports qs :=
  List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q,present,List.mem_append_left _ used⟩)

private theorem support_of_right {qs : ChoicesList} {q : Choices} (present : q ∈ qs)
    {e : Eqn} (used : e ∈ q.2) : e.vars ∈ supports qs :=
  List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q,present,List.mem_append_right _ used⟩)

private theorem rename_exact (e : Eqn) (b : Nat → Bool) :
    (rename e).Holds b ↔ e.Holds (b ∘ original) := by
  simp [rename,AffineEquation.Holds,List.map_map]

theorem link_exact (ss : Supports) (vs : List Nat) (b : Nat → Bool) :
    (link ss vs).Holds b ↔ b (query ss vs) = (vs.map (b ∘ original)).sum := by
  simp only [link,AffineEquation.Holds,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  generalize (List.map (b ∘ original) vs).sum = x
  generalize b (query ss vs) = y
  cases x <;> cases y <;> decide

private theorem distribute (F G : Equations) (a : Nat → Bool) :
    (F.Holds a ∨ G.Holds a) ↔ ∀ e ∈ F, ∀ f ∈ G, e.Holds a ∨ f.Holds a := by
  constructor
  · rintro (yes | yes) e he f hf
    · exact .inl (yes e he)
    · exact .inr (yes f hf)
  · intro all
    by_cases left : F.Holds a
    · exact .inl left
    · classical
      unfold AffineSystem.Holds at left
      push Not at left
      obtain ⟨e,used,rejected⟩ := left
      exact .inr (fun f hf => (all e used f hf).resolve_left rejected)

private theorem clause_exact {ss : Supports} {b a : Nat → Bool}
    (fit : Reads ss b a) {e f : Eqn} (left : e.vars ∈ ss) (right : f.vars ∈ ss) :
    Clause.eval b [valueLiteral ss e,valueLiteral ss f] = true ↔ e.Holds a ∨ f.Holds a := by
  rw [Clause.eval_eq_true_iff]
  simp [valueLiteral,AffineEquation.Holds,fit _ left,fit _ right]

theorem clauses_exact {qs : ChoicesList} {b a : Nat → Bool}
    (fit : Reads (supports qs) b a) :
    (clauses (supports qs) qs).eval b = true ↔ Models qs a := by
  simp only [clauses,pairClauses,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map,
    Models,HoldsEither,distribute]
  exact forall_congr' fun q => forall_congr' fun h => forall_congr' fun e => forall_congr' fun he =>
    forall_congr' fun f => forall_congr' fun hf => clause_exact fit (support_of_left h he)
      (support_of_right h hf)

theorem clauses_width (ss : Supports) (qs : ChoicesList) :
    ∀ r ∈ clauses ss qs, r.length ≤ 2 := by
  intro r present
  obtain ⟨q,_,inPair⟩ := List.mem_flatMap.mp present
  obtain ⟨e,_,inSide⟩ := List.mem_flatMap.mp inPair
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp inSide
  exact le_rfl

def extend (ss : Supports) (a : Nat → Bool) (n : Nat) : Bool :=
  if n % 2 = 0 then a (n / 2) else ((ss[n / 2]?.getD []).map a).sum

private theorem extend_original (ss : Supports) (a : Nat → Bool) :
    extend ss a ∘ original = a := by
  funext v
  have even : original v % 2 = 0 := by unfold original; omega
  have index : original v / 2 = v := by unfold original; omega
  simp [extend,even,index]

private theorem extend_reads (ss : Supports) (a : Nat → Bool) : Reads ss (extend ss a) a := by
  intro vs present
  have odd : query ss vs % 2 ≠ 0 := by unfold query; omega
  have index : query ss vs / 2 = ss.idxOf vs := by unfold query; omega
  simp [extend,odd,index,List.getElem?_idxOf present]

theorem compile_sat (s : State) :
    PhaseJoin.AffineClauseVolume.Satisfiable (compile s) ↔ ∃ a,Satisfies s a := by
  constructor
  · rintro ⟨b,rows,check⟩
    let a := b ∘ original
    have reads : Reads (supports s.2) b a := fun vs used =>
      (link_exact ..).mp (rows _ (List.mem_append_right _ (List.mem_map_of_mem used)))
    refine ⟨a,fun e used => (rename_exact e b).mp
      (rows _ (List.mem_append_left _ (List.mem_map_of_mem used))),?_⟩
    exact (clauses_exact reads).mp check
  · rintro ⟨a,guard,model⟩
    let ss := supports s.2
    let b := extend ss a
    have lookup := extend_reads ss a
    refine ⟨b,?_,(clauses_exact lookup).mpr model⟩
    intro r present
    rcases List.mem_append.mp present with inGuard | inLinks
    · obtain ⟨e,used,rfl⟩ := List.mem_map.mp inGuard
      apply (rename_exact e b).mpr
      rw [extend_original]
      exact guard e used
    · obtain ⟨vs,used,rfl⟩ := List.mem_map.mp inLinks
      apply (link_exact ..).mpr
      rw [extend_original]
      exact lookup vs used

def image (s : State) : Equations := (AffineAbsorption.project (compile s,[])).1

theorem image_exact (s : State) (b : Nat → Bool) :
    (image s).Holds b ↔ ∃ a,s.1.Holds a ∧ ∀ vs ∈ supports s.2,
      query (supports s.2) vs ∈ (compile s).2.vars →
      b (query (supports s.2) vs) = (vs.map a).sum := by
  let rows := (compile s).1
  let visible := (compile s).2.vars
  have hidden_eq : image s = Affine.exportRows rows visible := by
    simp [image,AffineAbsorption.project,AffineAbsorption.hidden,Affine.exportRows,Affine.hidden,rows,visible]
  have scope : XORSAT.labels rows ⊆ XORSAT.labels rows := fun _ h => h
  rw [hidden_eq,Affine.export_exact scope]
  constructor
  · rintro ⟨d,model,agree⟩
    refine ⟨d ∘ original,fun e used => (rename_exact e d).mp
      (model _ (List.mem_append_left _ (List.mem_map_of_mem used))),?_⟩
    intro vs used occurs
    have rowUsed : link (supports s.2) vs ∈ rows :=
      List.mem_append_right _ (List.mem_map_of_mem used)
    have label : query (supports s.2) vs ∈ XORSAT.labels rows :=
      XORSAT.mem_labels.mpr ⟨_,rowUsed,by simp [link]⟩
    exact (agree _ label occurs).symm.trans ((link_exact ..).mp (model _ rowUsed))
  · rintro ⟨a,guard,reads⟩
    refine ⟨extend (supports s.2) a,?_,?_⟩
    · intro r present
      rcases List.mem_append.mp present with inGuard | inLinks
      · obtain ⟨e,used,rfl⟩ := List.mem_map.mp inGuard
        exact (rename_exact ..).mpr (by simpa only [extend_original] using guard e used)
      · obtain ⟨vs,used,rfl⟩ := List.mem_map.mp inLinks
        exact (link_exact ..).mpr (by simpa only [extend_original] using extend_reads (supports s.2) a vs used)
    · intro v _ occurs
      obtain ⟨r,hr,t,hl⟩ := CNF.mem_vars.mp occurs
      obtain ⟨q,hq,inPair⟩ := List.mem_flatMap.mp hr
      obtain ⟨e,he,inSide⟩ := List.mem_flatMap.mp inPair
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp inSide
      have agree (vs : List Nat) (used : vs ∈ supports s.2)
          (eq : v = query (supports s.2) vs) : extend (supports s.2) a v = b v := by
        subst v
        exact (extend_reads (supports s.2) a vs used).trans (reads vs used occurs).symm
      rcases List.mem_pair.mp hl with left | right
      · exact agree e.vars (support_of_left hq he) (congrArg Prod.fst left)
      · exact agree f.vars (support_of_right hq hf) (congrArg Prod.fst right)

def solveState (s : State) : Option Bool :=
  (Contextual.decideState s).orElse fun _ => AffineBinaryAbsorption.solveBinary (compile s)

theorem solve_state_exact {s : State} {b : Bool} (result : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases found : Contextual.decideState s with
  | none => exact (AffineBinaryAbsorption.solveBinary_exact
      (by simpa [solveState,found] using result)).trans (compile_sat s)
  | some k => exact Contextual.decide_state_exact (by simpa [solveState,found] using result)

def solveBoard (qs : ChoicesList) : Option Bool := solveState (close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool} (before : Contextual.solveBoard qs = some b) :
    solveBoard qs = some b := by
  simp [solveBoard,solveState,show decideState (close qs) = some b from before]

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues
