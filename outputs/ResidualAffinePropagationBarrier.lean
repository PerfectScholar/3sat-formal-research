import ResidualAffineUnitPropagation
import GuardedAffineResearch

/-! Selector triples encode 3-SAT on instances where affine unit propagation cannot start. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineDenialFusion (Query)
open AffineCollectiveFusion (active)
open AffineClauseLearning (pin)

def original (v : Nat) : Nat := 4*v+4

def selector (i k : Nat) : Nat := 4*i+k+1

def pickLiteral (c : Clause Nat) (i : Nat) : Literal Nat := c.getD i (c.headD (0,true))

def lifted (l : Literal Nat) : Literal Nat := (original l.1,l.2)

def row (i : Nat) : Eqn := ⟨[selector i 0,selector i 1,selector i 2],true⟩

def link (p : Clause Nat × Nat) (k : Nat) : Clause Nat := [(selector p.2 k,false),lifted (pickLiteral p.1 k)]

def links (p : Clause Nat × Nat) : CNF Nat := [link p 0,link p 1,link p 2]

def encode (f : CNF Nat) : Query := (f.zipIdx.map fun p => row p.2,f.zipIdx.flatMap links)

theorem pick_exact (a : Assignment) {c : Clause Nat} (h₀ : 0 < c.length) (h₃ : c.length ≤ 3) :
    c.eval a = ((pickLiteral c 0).eval a || (pickLiteral c 1).eval a || (pickLiteral c 2).eval a) := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨l,ls⟩⟩⟩⟩
  · simp at h₀
  · simp [pickLiteral,Clause.eval_cons,Clause.eval_nil]
  · simp [pickLiteral,Clause.eval_cons,Clause.eval_nil]
    tauto
  · simp [pickLiteral,Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]
  · simp at h₃
    omega

theorem row_eval (a : Assignment) (i : Nat) : (row i).Holds a ↔
    ((a (selector i 0) ^^ a (selector i 1)) ^^ a (selector i 2)) = true := by
  simp [row,AffineEquation.Holds,Bool.add_eq_xor]

theorem link_eval (a : Assignment) (p : Clause Nat × Nat) (k : Nat) : (link p k).eval a = true ↔
    a (selector p.2 k) = true → (pickLiteral p.1 k).eval (a ∘ original) = true := by
  cases hs : a (selector p.2 k) <;> simp [link,lifted,Clause.eval_cons,Literal.eval,hs,Function.comp_apply]

private theorem links_eval (a : Assignment) (p : Clause Nat × Nat) : (links p).eval a = true ↔
    (a (selector p.2 0) = true → (pickLiteral p.1 0).eval (a ∘ original) = true) ∧
    (a (selector p.2 1) = true → (pickLiteral p.1 1).eval (a ∘ original) = true) ∧
    (a (selector p.2 2) = true → (pickLiteral p.1 2).eval (a ∘ original) = true) := by
  simp [links,CNF.eval_cons,link_eval]

private theorem indexed_of_mem {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) : ∃ i, (c,i) ∈ f.zipIdx := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have slot : i < f.zipIdx.length := by simpa using hi
  exact ⟨i,by simpa using (List.getElem_mem slot)⟩

private theorem full_links {f : CNF Nat} {a : Assignment} : (encode f).2.eval a = true ↔
    ∀ p ∈ f.zipIdx, (links p).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all p hp
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc => all c (List.mem_flatMap.mpr ⟨p,hp,hc⟩)
  · intro all c hc
    obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (all p hp) c inside

private def chosen (c : Clause Nat) (a : Assignment) : Bool × Bool × Bool :=
  Research.select ((pickLiteral c 0).eval a) ((pickLiteral c 1).eval a) ((pickLiteral c 2).eval a)

def extend (f : CNF Nat) (a : Assignment) : Assignment := fun v =>
  match v % 4 with
  | 0 => a (v/4-1)
  | 1 => (chosen (f.getD (v/4) []) a).1
  | 2 => (chosen (f.getD (v/4) []) a).2.1
  | _ => (chosen (f.getD (v/4) []) a).2.2

private theorem extend_original (f : CNF Nat) (a : Assignment) : extend f a ∘ original = a := by
  funext v
  have hmod : original v % 4 = 0 := by unfold original; omega
  have hdiv : original v / 4 - 1 = v := by unfold original; omega
  simp [Function.comp_apply,extend,hmod,hdiv]

private theorem extend_selectors {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) (a : Assignment) :
    (extend f a (selector p.2 0),extend f a (selector p.2 1),extend f a (selector p.2 2)) = chosen p.1 a := by
  obtain ⟨c,i⟩ := p
  obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
  have get : f.getD i [] = c := (List.getD_eq_getElem _ _ hi).trans eq.symm
  have h₀ : selector i 0 % 4 = 1 := by unfold selector; omega
  have h₁ : selector i 1 % 4 = 2 := by unfold selector; omega
  have h₂ : selector i 2 % 4 = 3 := by unfold selector; omega
  have div (j : Nat) (hj : j ≤ 2) : selector i j / 4 = i := by unfold selector; omega
  simp only [extend,h₀,h₁,h₂,div 0 (by decide),div 1 (by decide),div 2 (by decide),get]

theorem pointwise (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (a : Assignment) :
    (∃ b : Assignment, b ∘ original = a ∧ AffineUnitPropagation.Holds (encode f) b) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,rfl,board,formula⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨i,hi⟩ := indexed_of_mem hc
    have parity := (row_eval b i).mp (board (row i) (List.mem_map_of_mem hi))
    have implies := (links_eval b (c,i)).mp (full_links.mp formula (c,i) hi)
    have any := (Research.clauseProjection _ _ _).mp
      ⟨b (selector i 0),b (selector i 1),b (selector i 2),parity,implies⟩
    rw [pick_exact _ (valid c hc).1 (valid c hc).2]
    simpa only [Bool.or_eq_true,or_assoc] using any
  · intro formula
    let b := extend f a
    have picked (p : Clause Nat × Nat) (hp : p ∈ f.zipIdx) :
        Research.SelectorConstraints ((pickLiteral p.1 0).eval a) ((pickLiteral p.1 1).eval a) ((pickLiteral p.1 2).eval a)
          (b (selector p.2 0)) (b (selector p.2 1)) (b (selector p.2 2)) := by
      have hc : p.1 ∈ f := by
        obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
        rw [eq]
        exact List.getElem_mem hi
      have sat := (CNF.eval_eq_true_iff ..).mp formula p.1 hc
      rw [pick_exact _ (valid _ hc).1 (valid _ hc).2] at sat
      have sel := Research.selectCorrect _ _ _ (by simpa only [Bool.or_eq_true,or_assoc] using sat)
      have eq := extend_selectors hp a
      dsimp only [b]
      rw [show extend f a (selector p.2 0) = (chosen p.1 a).1 from congrArg Prod.fst eq,
        show extend f a (selector p.2 1) = (chosen p.1 a).2.1 from congrArg (fun s => s.2.1) eq,
        show extend f a (selector p.2 2) = (chosen p.1 a).2.2 from congrArg (fun s => s.2.2) eq]
      exact sel
    refine ⟨b,extend_original f a,?_,?_⟩
    · intro e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact (row_eval _ _).mpr (picked p hp).1
    · apply full_links.mpr
      intro p hp
      exact (links_eval _ _).mpr (by rw [extend_original]; exact (picked p hp).2)

theorem sat_iff (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    AffineClauseVolume.Satisfiable (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,board,formula⟩
    exact ⟨b ∘ original,(pointwise f valid _).mp ⟨b,rfl,board,formula⟩⟩
  · rintro ⟨a,formula⟩
    obtain ⟨b,_,board,mixed⟩ := (pointwise f valid a).mpr formula
    exact ⟨b,board,mixed⟩

private def boardModel (choice : Nat) (bit : Bool) (v : Nat) : Bool :=
  if v % 4 = 0 then bit else decide (v % 4 = choice+1)

private theorem boardModel_original (k : Nat) (b : Bool) (v : Nat) : boardModel k b (original v) = b := by
  have h : original v % 4 = 0 := by unfold original; omega
  simp [boardModel,h]

private theorem boardModel_selector (choice : Nat) (b : Bool) (i k : Nat) (cap : k ≤ 2) :
    boardModel choice b (selector i k) = decide (k = choice) := by
  have hmod : selector i k % 4 = k+1 := by unfold selector; omega
  simp [boardModel,hmod]

private theorem boardModel_holds (f : CNF Nat) {k : Nat} (cap : k ≤ 2) (b : Bool) :
    (encode f).1.Holds (boardModel k b) := by
  intro e he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  apply (row_eval _ _).mpr
  rw [boardModel_selector _ _ _ 0 (by decide),boardModel_selector _ _ _ 1 (by decide),
    boardModel_selector _ _ _ 2 (by decide)]
  have which : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases which with rfl | rfl | rfl <;> decide

theorem board_satisfiable (f : CNF Nat) : XORSAT.Satisfiable (encode f).1 := ⟨_,boardModel_holds f (k := 0) (by decide) false⟩

theorem selector_original_square (f : CNF Nat) (i k v : Nat) (small : k ≤ 2) (x y : Bool) :
    ∃ a : Assignment, (encode f).1.Holds a ∧ a (selector i k) = x ∧ a (original v) = y := by
  cases x with
  | true => exact ⟨boardModel k y,boardModel_holds f small y,by simp [boardModel_selector _ _ _ _ small],boardModel_original _ _ _⟩
  | false =>
    let j := if k = 0 then 1 else 0
    have cap : j ≤ 2 := by unfold j; split <;> omega
    have distinct : k ≠ j := by unfold j; split <;> omega
    exact ⟨boardModel j y,boardModel_holds f cap y,by simp [boardModel_selector _ _ _ _ small,distinct],boardModel_original _ _ _⟩

private theorem survive {F : Equations} {l : Literal Nat} {a : Assignment}
    (board : F.Holds a) (hit : l.eval a = true) :
    (!AffineWidthTwo.implies (F,pin (AffineClauseVolume.opposite l))) = true := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro rule
  have yes := (AffineWidthTwo.implies_exact _ _).mp rule a board
  have opposite := (AffineClauseVolume.literal_false l a).mpr ((AffineClauseVolume.pin_holds _ _).mp yes)
  exact Bool.noConfusion (opposite.symm.trans hit)

theorem live_link (f : CNF Nat) (p : Clause Nat × Nat) (k : Nat) (small : k ≤ 2) :
    active ((encode f).1,link p k) = link p k := by
  have choose : ∃ i ≤ 2, k ≠ i := ⟨if k = 0 then 1 else 0,by split <;> omega,by split <;> omega⟩
  obtain ⟨i,inside,diff⟩ := choose
  have selectOff : (boardModel i false) (selector p.2 k) = false := by simp [boardModel_selector _ _ _ _ small,diff]
  have live₁ := survive (boardModel_holds f inside false) (l := (selector p.2 k,false)) (by simp [Literal.eval,selectOff])
  let l := pickLiteral p.1 k
  have live₂ := survive (boardModel_holds f (k := 0) (by decide) l.2) (l := lifted l)
    (by simp [Literal.eval,lifted,boardModel_original])
  exact List.filter_eq_self.mpr (by
    intro l hl
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact live₁
    · exact live₂)

theorem widths_and_live (f : CNF Nat) : (∀ e ∈ (encode f).1, e.vars.length = 3) ∧
    ∀ c ∈ (encode f).2, c.length = 2 ∧ active ((encode f).1,c) = c := by
  constructor
  · intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    rfl
  · intro c hc
    obtain ⟨p,_,member⟩ := List.mem_flatMap.mp hc
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact ⟨rfl,live_link f p _ (by decide)⟩

theorem fixed_of_no_units {q : Query} (wide : ∀ c ∈ q.2, 2 ≤ (active (q.1,c)).length) :
    AffineUnitPropagation.step q = q := by
  have no c (hc : c ∈ q.2) : AffineUnitPropagation.ready (q.1,c) = false := by
    unfold AffineUnitPropagation.ready
    have h := wide c hc
    simp [show ¬ (active (q.1,c)).length ≤ 1 from by omega]
  have keeps : AffineUnitPropagation.pending q = q.2 := List.filter_eq_self.mpr (fun c hc => by simp [no c hc])
  have drops : AffineUnitPropagation.extracted q = [] := by
    have none : (q.2.filter fun c => AffineUnitPropagation.ready (q.1,c)) = [] :=
      List.filter_eq_nil_iff.mpr (fun c hc => by simp [no c hc])
    simp [AffineUnitPropagation.extracted,none]
  simp [AffineUnitPropagation.step,drops,keeps]

theorem encode_fixed (f : CNF Nat) : AffineUnitPropagation.step (encode f) = encode f :=
  fixed_of_no_units (fun c hc => by
    obtain ⟨size,eq⟩ := (widths_and_live f).2 c hc
    rw [eq,size])

theorem counts (f : CNF Nat) : (encode f).1.length = f.length ∧ (encode f).2.length = 3*f.length := by
  have out (ps : List (Clause Nat × Nat)) : (ps.flatMap links).length = 3*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,ih,links,List.length_cons,List.length_nil,Nat.mul_succ]
      omega
  simpa only [encode,List.length_map,List.length_zipIdx,out] using And.intro (Eq.refl f.length) (Eq.refl (3*f.length))

theorem rows_disjoint {i j : Nat} (different : i ≠ j) : ∀ v ∈ (row i).vars, v ∉ (row j).vars := by
  intro v left right
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at left right
  rcases left with eq | eq | eq <;> rcases right with eq' | eq' | eq' <;> unfold selector at eq eq' <;> omega

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.pointwise
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.encode_fixed
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.rows_disjoint
