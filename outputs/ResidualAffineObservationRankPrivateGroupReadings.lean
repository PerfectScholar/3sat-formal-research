import ResidualAffineObservationRankPrivateGroupProjectionNative

/-! Read a family of affine exclusions as clauses on shared parity signals.
    Signal labels are fresh, and their values are determined by the old readings. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Satisfiable)
open AffineRelativeBasis (holds_append select)
open PrivateGroupProjection (Problem Blocks HasBlock obstruction image image_support obstruction_rank_strict)

set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

abbrev Bank := List (List Nat)

def reduced (p : Problem) : List Equations :=
  (p.2.filter (fun O => XORSAT.solve (O ++ p.1))).map (select p.1)

def bank (pieces : List Equations) : Bank := (pieces.flatten.map AffineEquation.vars).dedup

def old (v : Nat) : Nat := 2*v

def fresh (keys : Bank) (vs : List Nat) : Nat := 2*keys.idxOf vs+1

def move (e : Eqn) : Eqn := ⟨e.vars.map old,e.rhs⟩

def binding (keys : Bank) (vs : List Nat) : Eqn := ⟨fresh keys vs :: vs.map old,false⟩

def row (keys : Bank) (O : Equations) : Clause Nat :=
  O.map (fun e => (fresh keys e.vars,!e.rhs))

def assemble (T : Equations) (pieces : List Equations) : Query :=
  let keys := bank pieces
  (T.map move ++ keys.map (binding keys),pieces.map (row keys))

def compile (p : Problem) : Query := assemble p.1 (reduced p)

def readOld (a : Assignment) : Assignment := fun v => a (old v)

def extend (keys : Bank) (a : Assignment) : Assignment := fun v =>
  if v % 2 = 0 then a (v/2) else ((keys.getD (v/2) []).map a).sum

private theorem extend_old (keys : Bank) (a : Assignment) (v : Nat) :
    extend keys a (old v) = a v := by
  have b : (2*v) % 2 = 0 := by omega
  have i : (2*v)/2 = v := by omega
  simp [extend,old,b,i]

private theorem extend_fresh {keys : Bank} {vs : List Nat} (used : vs ∈ keys) (a : Assignment) :
    extend keys a (fresh keys vs) = (vs.map a).sum := by
  have b : (2*keys.idxOf vs+1) % 2 ≠ 0 := by omega
  have i : (2*keys.idxOf vs+1)/2 = keys.idxOf vs := by omega
  simp only [extend,fresh,ite_eq_right b,i,List.getD_idxOf used]

private theorem values_congr {a b : Assignment} {vs : List Nat} (h : ∀ v ∈ vs, a v = b v) :
    (vs.map a).sum = (vs.map b).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem move_exact (e : Eqn) (a : Assignment) :
    (move e).Holds a ↔ e.Holds (readOld a) := by
  simp only [move,AffineEquation.Holds,List.map_map,Function.comp_def]
  rfl

private theorem binding_exact (keys : Bank) (vs : List Nat) (a : Assignment) :
    (binding keys vs).Holds a ↔ a (fresh keys vs) = (vs.map (readOld a)).sum := by
  simp only [binding,AffineEquation.Holds,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
  change a (fresh keys vs) + (vs.map fun v => a (old v)).sum = false ↔
    a (fresh keys vs) = (vs.map fun v => a (old v)).sum
  cases a (fresh keys vs) <;> cases (vs.map fun v => a (old v)).sum <;> decide

theorem in_bank {pieces : List Equations} {O : Equations} {e : Eqn} (hO : O ∈ pieces) (he : e ∈ O) :
    e.vars ∈ bank pieces := by
  apply List.mem_dedup.mpr
  exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨O,hO,he⟩)

theorem read_bank {T : Equations} {pieces : List Equations} {a : Assignment}
    (ha : (assemble T pieces).1.Holds a) {vs : List Nat} (used : vs ∈ bank pieces) :
    a (fresh (bank pieces) vs) = (vs.map (readOld a)).sum :=
  (binding_exact ..).mp (((holds_append ..).mp ha).2 _ (List.mem_map_of_mem used))

theorem assemble_board {T : Equations} {pieces : List Equations} {a : Assignment}
    (ha : T.Holds a) : (assemble T pieces).1.Holds (extend (bank pieces) a) := by
  apply (holds_append ..).mpr
  constructor
  · intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    apply (move_exact ..).mpr
    have input : readOld (extend (bank pieces) a) = a := funext (extend_old _ _)
    exact input.symm ▸ ha r hr
  · intro e he
    obtain ⟨vs,used,rfl⟩ := List.mem_map.mp he
    apply (binding_exact ..).mpr
    have input : readOld (extend (bank pieces) a) = a := funext (extend_old _ _)
    rw [input]
    exact extend_fresh used a

theorem read_board {T : Equations} {pieces : List Equations} {a : Assignment}
    (ha : (assemble T pieces).1.Holds a) : T.Holds (readOld a) := by
  intro e he
  exact (move_exact e a).mp (((holds_append ..).mp ha).1 _ (List.mem_map_of_mem he))

theorem row_exact {T : Equations} {pieces : List Equations} {O : Equations} {a : Assignment}
    (ha : (assemble T pieces).1.Holds a) (used : O ∈ pieces) :
    (row (bank pieces) O).eval a = true ↔ ¬ O.Holds (readOld a) := by
  rw [Clause.eval_eq_true_iff]
  have sign (e : Eqn) (he : e ∈ O) : a (fresh (bank pieces) e.vars) = !e.rhs ↔
      ¬ e.Holds (readOld a) := by
    rw [read_bank ha (in_bank used he)]
    change ((e.vars.map (readOld a)).sum = !e.rhs) ↔ (e.vars.map (readOld a)).sum ≠ e.rhs
    cases e.rhs <;> cases (e.vars.map (readOld a)).sum <;> decide
  constructor
  · rintro ⟨l,hl,value⟩ all
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hl
    exact (sign e he).mp value (all e he)
  · intro no
    classical
    have failed : ∃ e ∈ O, ¬ e.Holds (readOld a) := by
      by_contra empty
      exact no (fun e he => by by_contra bad; exact empty ⟨e,he,bad⟩)
    obtain ⟨e,he,violated⟩ := failed
    exact ⟨_,List.mem_map_of_mem he,(sign e he).mpr violated⟩

theorem assemble_pointwise {T : Equations} {pieces : List Equations} {a : Assignment}
    (ha : (assemble T pieces).1.Holds a) :
    (assemble T pieces).2.eval a = true ↔ ∀ O ∈ pieces, ¬ O.Holds (readOld a) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h O he
    exact (row_exact ha he).mp (h _ (List.mem_map_of_mem he))
  · intro h c hc
    obtain ⟨O,used,rfl⟩ := List.mem_map.mp hc
    exact (row_exact ha used).mpr (h O used)

private theorem reduced_exact {p : Problem} {a : Assignment} (ha : p.1.Holds a) :
    (∀ O ∈ reduced p, ¬ O.Holds a) ↔ ∀ O ∈ p.2, ¬ O.Holds a := by
  constructor
  · intro h O seen holds
    have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr ⟨holds,ha⟩⟩
    have rowUsed : select p.1 O ∈ reduced p :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,live⟩)
    exact h _ rowUsed ((AffineRelativeBasis.select_exact p.1 O a ha).mpr holds)
  · intro h O seen
    obtain ⟨R,used,rfl⟩ := List.mem_map.mp seen
    exact fun aux => h R (List.mem_filter.mp used).1 ((AffineRelativeBasis.select_exact p.1 R a ha).mp aux)

theorem compile_exact (p : Problem) : Satisfiable (compile p) ↔ HasBlock p := by
  constructor
  · rintro ⟨a,board,body⟩
    have oldBase := read_board board
    exact ⟨readOld a,oldBase,(reduced_exact oldBase).mp ((assemble_pointwise board).mp body)⟩
  · rintro ⟨a,base,block⟩
    let b := extend (bank (reduced p)) a
    have board : (compile p).1.Holds b := assemble_board (pieces := reduced p) base
    have same : readOld b = a := funext (extend_old _ _)
    have avoided : ∀ O ∈ reduced p, ¬ O.Holds (readOld b) := by
      rw [same]
      exact (reduced_exact base).mpr block
    exact ⟨b,board,(assemble_pointwise board).mpr avoided⟩

theorem binding_count (p : Problem) :
    (compile p).1.length = p.1.length + (bank (reduced p)).length := by
  simp [compile,assemble]

theorem clause_width {p : Problem} {c : Clause Nat} (used : c ∈ (compile p).2) :
    ∃ O ∈ p.2, c.length = (select p.1 O).length := by
  obtain ⟨E,he,rfl⟩ := List.mem_map.mp used
  obtain ⟨O,hO,rfl⟩ := List.mem_map.mp he
  exact ⟨O,(List.mem_filter.mp hO).1,List.length_map _⟩

theorem observation_rank_bound {p : Problem} {outside : List Nat} (live : XORSAT.Satisfiable p.1)
    (support : ∀ O ∈ p.2, ∀ e ∈ O, e.vars ⊆ outside) :
    observationRank (compile p) ≤ rank p.1 outside := by
  obtain ⟨seed,base⟩ := live
  let q := compile p
  let keys := bank (reduced p)
  let cut := cutBasis p.1 outside
  have boardLive : XORSAT.Satisfiable q.1 := ⟨extend keys seed,assemble_board base⟩
  have length : (cut.map old).length = rank p.1 outside := List.length_map _
  rw [← length]
  apply cutBasis_minimal boardLive q.2.distinctVars (cut.map old)
  intro a b ha hb agree v vis
  have same : ∀ i ∈ outside, readOld a i = readOld b i := by
    apply cutBasis_determines (cut := outside) (read_board ha) (read_board hb)
    intro i hi
    exact agree _ (List.mem_map_of_mem hi)
  obtain ⟨c,hc,sgn,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp vis)
  obtain ⟨O,hO,rfl⟩ := List.mem_map.mp hc
  obtain ⟨e,he,lit⟩ := List.mem_map.mp hl
  have name : fresh keys e.vars = v := congrArg Prod.fst lit
  have footprint : e.vars ⊆ outside := by
    obtain ⟨original,filtered,rfl⟩ := List.mem_map.mp hO
    have inOriginal := List.mem_reverse.mp ((AffineRelativeBasis.select_sublist p.1 original).subset he)
    exact support original (List.mem_filter.mp filtered).1 e inOriginal
  have counted : e.vars ∈ keys := in_bank hO he
  rw [← name,read_bank ha counted,read_bank hb counted]
  exact values_congr (fun i hi => same i (footprint hi))

theorem obstruction_observation_rank_strict {F : Equations} {outside whole : List Nat} {g : CNF Nat}
    (live : XORSAT.Satisfiable (obstruction F outside g).1) (sub : outside ⊆ whole)
    (changePrivate : PrivateDirection.Varies F whole outside) :
    observationRank (compile (obstruction F outside g)) < rank F whole := by
  apply (observation_rank_bound live ?_).trans_lt (obstruction_rank_strict live sub changePrivate)
  intro O seen e he
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp seen
  exact image_support _ _ e he

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings

