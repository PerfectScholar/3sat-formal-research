import ResidualHornPairNative
import ResidualGuardedParityDelayedSyndromeCNFPrivateWitnessUniform

/-! A ternary CNF product can have all binary marginals full and an exponential cut. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

open Cslib.Logic.PL

abbrev Cell := Fin 3 × Fin 3

def baseRow (line : Fin 3) (vertical bit : Bool) : Clause Cell :=
  (List.finRange 3).map fun k => (if vertical then (k,line) else (line,k),bit)

def lines : List (Fin 3 × Bool × Bool) :=
  (List.finRange 3).flatMap fun i => [(i,false,false),(i,false,true),(i,true,false),(i,true,true)]

def baseCNF : CNF Cell := lines.map fun (i,vert,b) => baseRow i vert b

def pin : Cell := (0,0)

def pattern (r c : Fin 3) (flip : Bool) (p : Cell) : Bool :=
  ((p.1 == r) ^^ (p.2 == c)) ^^ flip

theorem pattern_good : ∀ (r c : Fin 3) (b : Bool), baseCNF.eval (pattern r c b) = true := by decide

theorem pattern_pair : ∀ p q : Cell, p ≠ q → ∀ b c : Bool,
    ∃ (r col : Fin 3) (flip : Bool), pattern r col flip p = b ∧ pattern r col flip q = c := by decide

def localSuffix (b : Bool) : Cell → Bool := pattern 0 0 b

def localJoin (head b : Bool) (p : Cell) : Bool :=
  if p = pin then head else localSuffix b p

theorem one_prefix (head b : Bool) : baseCNF.eval (localJoin head b) = true ↔ head = b := by
  cases head <;> cases b <;> decide

def name (i : Nat) (p : Cell) : Nat := 9*i + 3*p.1.val + p.2.val

theorem name_injective {i j : Nat} {p q : Cell} (eq : name i p = name j q) : i = j ∧ p = q := by
  simp only [name] at eq
  have ip := p.1.isLt
  have iq := q.1.isLt
  have jp := p.2.isLt
  have jq := q.2.isLt
  refine ⟨by omega,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;> omega

def namedRow (i : Nat) (row : Clause Cell) : Clause Nat :=
  row.map fun l => (name i l.1,l.2)

def block (i : Nat) : CNF Nat := baseCNF.map (namedRow i)

def gridCNF (n : Nat) : CNF Nat := (List.range n).flatMap block

private theorem block_eval (i : Nat) (a : Nat → Bool) :
    (block i).eval a = true ↔ baseCNF.eval (fun p => a (name i p)) = true := by
  have row_eq (r : Clause Cell) :
      (namedRow i r).eval a = r.eval (fun p => a (name i p)) := by
    simp only [namedRow,Clause.eval,List.any_map,Function.comp_def]
    rfl
  simp only [block,CNF.eval,List.all_map,Function.comp_def,row_eq]

theorem grid_eval (n : Nat) (a : Nat → Bool) :
    (gridCNF n).eval a = true ↔ ∀ i < n, baseCNF.eval (fun p => a (name i p)) = true := by
  constructor
  · intro yes i low
    exact (block_eval i a).mp ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr low,hr⟩))
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row inGrid
    obtain ⟨i,inRange,used⟩ := List.mem_flatMap.mp inGrid
    have atBlock := (block_eval i a).mpr (good i (List.mem_range.mp inRange))
    exact (CNF.eval_eq_true_iff ..).mp atBlock row used

theorem grid_width (n : Nat) : ∀ r ∈ gridCNF n, r.length = 3 := by
  intro row used
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨r,inBase,rfl⟩ := List.mem_map.mp inside
  obtain ⟨⟨l,vert,b⟩,_,rfl⟩ := List.mem_map.mp inBase
  simp [namedRow,baseRow]

private theorem used_cell {n x : Nat} (used : x ∈ (gridCNF n).vars) :
    ∃ i < n, ∃ p : Cell, x = name i p := by
  obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp used
  obtain ⟨i,inRange,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp inside
  obtain ⟨l,_,eq⟩ := List.mem_map.mp hit
  exact ⟨i,List.mem_range.mp inRange,l.1,(congrArg Prod.fst eq).symm⟩

private theorem namedRow_mem {n i : Nat} (low : i < n) (line : Fin 3) (vert b : Bool) :
    namedRow i (baseRow line vert b) ∈ gridCNF n := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr low,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  exact List.mem_map.mpr ⟨(line,vert,b),List.mem_flatMap.mpr
    ⟨line,List.mem_finRange line,by cases vert <;> cases b <;> simp⟩,rfl⟩

theorem grid_uniform (n : Nat) : ∀ r ∈ gridCNF n, ∃ b : Bool, ∀ l ∈ r, l.2 = b := by
  intro r used
  obtain ⟨i,_,inBlock⟩ := List.mem_flatMap.mp used
  obtain ⟨row,inBase,rfl⟩ := List.mem_map.mp inBlock
  obtain ⟨⟨t,vert,b⟩,_,rfl⟩ := List.mem_map.mp inBase
  refine ⟨b,?_⟩
  intro l lit
  obtain ⟨old,prior,rfl⟩ := List.mem_map.mp lit
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp prior
  rfl

private theorem touches_namedRow (x i : Nat) (line : Fin 3) (vert b : Bool) :
    PrivateWitness.touches x (namedRow i (baseRow line vert b)) = true ↔
      ∃ k : Fin 3, name i (if vert then (k,line) else (line,k)) = x := by
  rw [PrivateWitness.touches_iff]
  constructor
  · rintro ⟨l,lit,rfl⟩
    obtain ⟨prior,used,rfl⟩ := List.mem_map.mp lit
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,rfl⟩,rfl⟩

theorem grid_private_sweep_fixed (n : Nat) : PrivateWitness.sweep (gridCNF n) = gridCNF n := by
  apply PrivateWitness.sweep_eq_if_no_certificate
  intro x used
  obtain ⟨i,low,p,rfl⟩ := used_cell used
  rintro ⟨y,flip⟩ success
  obtain ⟨_,apart,common⟩ := (PrivateWitness.checked_uniform_iff (grid_uniform n) used).mp success
  have row := common _ (namedRow_mem low p.1 false true)
    ((touches_namedRow _ _ _ _ _).mpr ⟨p.2,rfl⟩)
  have col := common _ (namedRow_mem low p.2 true true)
    ((touches_namedRow _ _ _ _ _).mpr ⟨p.1,rfl⟩)
  obtain ⟨c,eqRow⟩ := (touches_namedRow _ _ _ _ _).mp row
  obtain ⟨r,eqCol⟩ := (touches_namedRow _ _ _ _ _).mp col
  have cells : (p.1,c) = (r,p.2) := (name_injective (eqRow.trans eqCol.symm)).2
  have second : c = p.2 := congrArg Prod.snd cells
  have rowCell : (p.1,c) = p := Prod.ext rfl second
  exact apart (eqRow.symm.trans (congrArg (name i) rowCell))

def assignBlocks (a : Nat → Cell → Bool) (k : Nat) : Bool :=
  a (k/9) (⟨(k%9)/3,by omega⟩,⟨k%3,Nat.mod_lt _ (by decide)⟩)

@[simp] theorem assignBlocks_name (a : Nat → Cell → Bool) (i : Nat) (p : Cell) :
    assignBlocks a (name i p) = a i p := by
  obtain ⟨⟨r,hr⟩,⟨c,hc⟩⟩ := p
  unfold assignBlocks name
  have ix : (9*i + 3*r + c)/9 = i := by omega
  have row : (9*i + 3*r + c)%9/3 = r := by omega
  have col : (9*i + 3*r + c)%3 = c := by omega
  exact congrArg₂ a ix (Prod.ext (Fin.ext row) (Fin.ext col))

private theorem one_cell (p : Cell) (b : Bool) :
    ∃ (r c : Fin 3) (flip : Bool), pattern r c flip p = b := by
  exact ⟨p.1,p.2,b,by simp [pattern]⟩

theorem grid_pair_marginal {n x y : Nat} (hx : x ∈ (gridCNF n).vars) (hy : y ∈ (gridCNF n).vars)
    (different : x ≠ y) (b c : Bool) :
    ∃ a : Nat → Bool, (gridCNF n).eval a = true ∧ a x = b ∧ a y = c := by
  obtain ⟨i,_,p,rfl⟩ := used_cell hx
  obtain ⟨j,_,q,rfl⟩ := used_cell hy
  by_cases same : i = j
  · subst j
    obtain ⟨r,s,z,hp,hq⟩ := pattern_pair p q (fun eq => different (congrArg (name i) eq)) b c
    exact ⟨assignBlocks (fun _ => pattern r s z),(grid_eval n _).mpr
      (fun _ _ => by simpa using pattern_good r s z),by simpa using hp,by simpa using hq⟩
  · obtain ⟨r,s,z,hp⟩ := one_cell p b
    obtain ⟨u,v,w,hq⟩ := one_cell q c
    let a := assignBlocks fun k => if k = i then pattern r s z else pattern u v w
    refine ⟨a,(grid_eval n a).mpr ?_,by simpa [a] using hp,by simpa [a,Ne.symm same] using hq⟩
    intro k _
    by_cases eq : k = i
    · simp [a,eq,pattern_good]
    · simp [a,eq,pattern_good]

theorem grid_hornPair_evidence_empty (n : Nat) : HornPair.evidence (gridCNF n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨x,y,k⟩ seen
  obtain ⟨hx,hy,lt⟩ := HornPair.evidence_live seen
  obtain ⟨a,model,xPin,yPin⟩ := grid_pair_marginal hx hy (Nat.ne_of_lt lt) false (!k)
  have relation := HornPair.evidence_models model (x,y,k) seen
  change (a x ^^ a y) = k at relation
  rw [xPin,yPin] at relation
  cases k <;> exact Bool.noConfusion relation

def stitched (a b : Fin n → Bool) : Nat → Bool :=
  assignBlocks fun i => if low : i < n then localJoin (a ⟨i,low⟩) (b ⟨i,low⟩) else fun _ => false

theorem grid_cut_exact (n : Nat) (a b : Fin n → Bool) :
    (gridCNF n).eval (stitched a b) = true ↔ a = b := by
  rw [grid_eval]
  constructor
  · intro model
    funext i
    simpa [stitched,i.isLt,one_prefix] using model i.val i.isLt
  · rintro rfl i low
    simp [stitched,low,one_prefix]

theorem grid_suffix_cover_lower (n : Nat) (histories : List (Fin n → Bool))
    (covers : ∀ a b : Fin n → Bool, (gridCNF n).eval (stitched a b) = true →
      ∃ h ∈ histories, (gridCNF n).eval (stitched h b) = true) :
    2^n ≤ histories.length := by
  classical
  have every (b : Fin n → Bool) : b ∈ histories := by
    obtain ⟨h,mem,good⟩ := covers b b ((grid_cut_exact n b b).mpr rfl)
    exact (grid_cut_exact n h b).mp good ▸ mem
  have bound := List.toFinset_card_le histories
  have all : histories.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr
    (fun a => List.mem_toFinset.mpr (every a))
  simpa [all] using bound

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.grid_pair_marginal
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.grid_private_sweep_fixed
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.FreePairGrid.grid_suffix_cover_lower
