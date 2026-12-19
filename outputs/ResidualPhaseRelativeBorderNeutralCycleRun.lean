import ResidualPhaseRelativeBorderNeutralCycle

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def shapeCheck (ring : List Gate) : Bool :=
  !ring.isEmpty && ((inside ring).dedup.length == (inside ring).length) &&
    (ring.map right == (inside ring).drop 1 ++ (inside ring).take 1) &&
    (ports ring).all (fun p => !(inside ring).contains p)

theorem shapeCheck_iff {ring : List Gate} : shapeCheck ring=true ↔ Shape ring := by
  simp only [shapeCheck,Shape,Bool.and_eq_true,Bool.not_eq_true',ne_eq,List.isEmpty_iff,
    beq_iff_eq,List.nodup_iff_length_dedup_eq,List.all_eq_true,Bool.eq_false_iff,
    List.contains_iff_mem,and_assoc]

def contained (q r : Clause Nat) : Bool := q.all r.contains

theorem contained_iff {q r : Clause Nat} : contained q r=true ↔ q ⊆ r := by
  exact WidthThreeProjection.subsumes_exact

def covered (f : CNF Nat) (ring : List Gate) : Bool :=
  (TwoTerminal.localRows f (inside ring)).all fun r => (rows ring).any fun q => contained q r

theorem covered_iff {f : CNF Nat} {ring : List Gate} : covered f ring=true ↔
    ∀ r∈TwoTerminal.localRows f (inside ring), ∃ q∈rows ring, q ⊆ r := by
  simp only [covered,List.all_eq_true,List.any_eq_true,contained_iff]

def live (f : CNF Nat) (ring : List Gate) : Bool :=
  (inside ring).any f.distinctVars.contains

def accepts (f : CNF Nat) (ring : List Gate) : Bool :=
  shapeCheck ring && live f ring && covered f ring

def tryErase (f : CNF Nat) (ring : List Gate) : Option (CNF Nat) :=
  if accepts f ring then some (TwoTerminal.outsideRows f (inside ring)) else none

theorem outside_exact {f : CNF Nat} {ring : List Gate} (shape : Shape ring) (cover : covered f ring=true)
    (a : Nat → Bool) : (TwoTerminal.outsideRows f (inside ring)).eval a=true ↔
      ∃ b : Nat → Bool, (∀ v∉inside ring, b v=a v) ∧ f.eval b=true := by
  constructor
  · intro outer
    obtain ⟨b,agrees,localModel⟩ := exterior_extends shape a
    refine ⟨b,agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases touches : TwoTerminal.touches (inside ring) r
    · have used : r∈TwoTerminal.outsideRows f (inside ring) := List.mem_filter.mpr ⟨hr,by simp [touches]⟩
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp outer _ used)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees _ ((TwoTerminal.mem_outside.mp used).2 l hl)).trans yes⟩
    · have used : r∈TwoTerminal.localRows f (inside ring) := List.mem_filter.mpr ⟨hr,touches⟩
      obtain ⟨q,hq,sub⟩ := covered_iff.mp cover r used
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp localModel _ hq)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,yes⟩
  · rintro ⟨b,agrees,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨before,off⟩ := TwoTerminal.mem_outside.mp hr
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r before)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees _ (off l hl)).symm.trans yes⟩

theorem erase_spec {f g : CNF Nat} {ring : List Gate} (hit : tryErase f ring=some g) :
    g=TwoTerminal.outsideRows f (inside ring) ∧ accepts f ring=true := by
  unfold tryErase at hit
  split at hit
  · next yes => exact ⟨(Option.some.inj hit).symm,yes⟩
  · contradiction

theorem erase_exact {f g : CNF Nat} {ring : List Gate} (hit : tryErase f ring=some g) (a : Nat → Bool) :
    g.eval a=true ↔ ∃ b : Nat → Bool, (∀ v∉inside ring, b v=a v) ∧ f.eval b=true := by
  obtain ⟨rfl,yes⟩ := erase_spec hit
  obtain ⟨shape,_,covers⟩ : shapeCheck ring=true ∧ live f ring=true ∧ covered f ring=true := by
    simpa only [accepts,Bool.and_eq_true,and_assoc] using yes
  exact outside_exact (shapeCheck_iff.mp shape) covers a

theorem erase_sat {f g : CNF Nat} {ring : List Gate} (hit : tryErase f ring=some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (erase_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(erase_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem erase_sublist {f g : CNF Nat} {ring : List Gate} (hit : tryErase f ring=some g) :
    g.Sublist f := by
  rw [(erase_spec hit).1]
  exact List.filter_sublist

theorem erase_strict {f g : CNF Nat} {ring : List Gate} (hit : tryErase f ring=some g) :
    Minimum.bits g<Minimum.bits f := by
  apply Learn.sublist_bits_strict BatchBinary.encRow (erase_sublist hit)
  intro same
  have detected := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (erase_spec hit).2).1).2
  obtain ⟨v,insideRing,active⟩ := List.any_eq_true.mp detected
  have activeIn : v∈g.distinctVars := same.symm ▸ List.contains_iff_mem.mp active
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp activeIn)
  rw [(erase_spec hit).1] at hr
  exact (TwoTerminal.mem_outside.mp hr).2 (v,b) used insideRing

def positiveTriple (r : Clause Nat) : Bool := (r.length == 3) && r.all Prod.snd

def readGate (r : Clause Nat) : Gate :=
  ((r.getD 0 (0,false)).1,(r.getD 1 (0,false)).1,(r.getD 2 (0,false)).1)

def ordered (f : CNF Nat) : List Gate := (f.filter positiveTriple).map readGate

theorem ordered_rows (ring : List Gate) : ordered (rows ring)=ring := by
  induction ring with
  | nil => rfl
  | cons g rest ih =>
    change (((gateRows g ++ rows rest).filter positiveTriple).map readGate)=g::rest
    rw [List.filter_append,List.map_append]
    change ordered (gateRows g) ++ ordered (rows rest)=g::rest
    rw [ih]
    rfl

def prepare (f : CNF Nat) : CNF Nat := (tryErase f (ordered f)).getD f

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  unfold prepare
  cases hit : tryErase f (ordered f)
  · rfl
  · exact erase_sat hit

def solve (f : CNF Nat) : Option Bool := NeutralPivot.solve (prepare f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f=some b) : b=true ↔ f.Satisfiable :=
  (NeutralPivot.solve_exact hit).trans (prepare_sat f)

theorem prepare_rows {ring : List Gate} (shape : Shape ring) : prepare (rows ring)=[] := by
  have hasName : live (rows ring) ring=true := by
    cases ring with
    | nil => exact (shape.1 rfl).elim
    | cons g rest =>
      have active : left g∈(rows (g::rest)).distinctVars := CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨signed g true,List.mem_flatMap.mpr ⟨g,List.mem_cons_self,List.mem_cons_self⟩,
          true,List.mem_cons_self⟩)
      exact List.any_eq_true.mpr ⟨left g,List.mem_cons_self,List.contains_iff_mem.mpr active⟩
  have cover : covered (rows ring) ring=true :=
    covered_iff.mpr fun r hr => ⟨r,(TwoTerminal.mem_local.mp hr).1,List.Subset.refl r⟩
  have yes : accepts (rows ring) ring=true := by simp [accepts,shapeCheck_iff.mpr shape,hasName,cover]
  have empty : TwoTerminal.outsideRows (rows ring) (inside ring)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨used,off⟩ := TwoTerminal.mem_outside.mp hr
    obtain ⟨g,hg,found⟩ := List.mem_flatMap.mp used
    have active : left g∈inside ring := List.mem_map_of_mem hg
    simp only [gateRows,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl
    · exact off _ List.mem_cons_self active
    · exact off _ List.mem_cons_self active
  simp [prepare,ordered_rows,tryErase,yes,empty]

theorem solve_rows {ring : List Gate} (shape : Shape ring) : solve (rows ring)=some true := by
  rw [solve,prepare_rows shape]
  rfl

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle
