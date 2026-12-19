import ResidualCommonBoundaryPacketOrientation
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.GlobalOrientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PacketSharing (Input Packet Independent Shared Binary)
open PacketOrientation (indices lookup orient shifted forbid)

def Safe (p : Input) (w : Nat → Bool) : Prop :=
  ∀ a, Independent p a → Shared (shifted p w) a

def Admits (p : Input) : Prop := ∃ w : Nat → Bool, Safe p w

def Recognition : Set Input := {p | Admits p}

theorem safe_iff_pointwise (p : Input) (w : Nat → Bool) :
    Safe p w ↔ ∀ a, Independent p a ↔ Shared (shifted p w) a := by
  constructor
  · exact fun safe a => ⟨safe a,fun paid => (PacketOrientation.shifted_independent p w a).mp
      (PacketSharing.shared_sound paid)⟩
  · exact fun exactOn a => (exactOn a).mp

abbrev PairChoice := (Nat × Nat) × (Bool × Bool)

private def bits : List Bool := [false,true]

def candidates (p : Input) : List PairChoice :=
  (List.product (indices p) (indices p)).product (bits.product bits)

def row (c : PairChoice) : Clause Nat := forbid c.1.1 c.1.2 c.2.1 c.2.2

def left (p : Input) (c : PairChoice) : Packet := orient (lookup p c.1.1) c.2.1
def right (p : Input) (c : PairChoice) : Packet := orient (lookup p c.1.2) c.2.2

def Witness (p : Input) (c : PairChoice) (a : Nat → Bool) : Prop :=
  Independent p a ∧ PacketSharing.Disagreement p.1 (left p c) (right p c) a

noncomputable def chart (p : Input) : CNF Nat := by
  classical
  exact ((candidates p).filter fun c => decide (∃ a, Witness p c a)).map row

private theorem lookup_mem {p : Input} {i : Nat} (used : i ∈ indices p) : lookup p i ∈ p.2 := by
  have h : i < p.2.length := List.mem_range.mp used
  simp [lookup,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

private theorem cand_mem (p : Input) (i j : Nat) (a b : Bool) :
    ((i,j),(a,b)) ∈ candidates p ↔ i ∈ indices p ∧ j ∈ indices p := by
  have flags (d : Bool) : d ∈ bits := by cases d <;> decide
  simp [candidates,flags]

theorem candidates_length (p : Input) : (candidates p).length = 4 * p.2.length^2 := by
  change ((indices p ×ˢ indices p) ×ˢ (bits ×ˢ bits)).length = _
  rw [List.length_product,List.length_product,List.length_product]
  simp [bits,indices,pow_two,Nat.mul_comm]

private theorem panel_eval (p : Input) (w a : Nat → Bool) (bit : Bool) :
    (PacketSharing.panel (shifted p w) bit).eval a = true ↔
      p.1.eval a = true ∧ ∀ i ∈ indices p,
        (if bit then (orient (lookup p i) (w i)).2 else (orient (lookup p i) (w i)).1).eval a = true := by
  rw [PacketSharing.panel_eval]
  simp only [shifted,List.forall_mem_map]

theorem blocked_iff {p : Input} {w a : Nat → Bool} (valid : Independent p a) :
    ¬ Shared (shifted p w) a ↔ ∃ i ∈ indices p, ∃ j ∈ indices p,
      Witness p ((i,j),(w i,w j)) a := by
  classical
  constructor
  · intro dead
    have off0 : ¬ ∀ i ∈ indices p, (orient (lookup p i) (w i)).1.eval a = true := fun all =>
      dead ⟨false,(panel_eval p w a false).mpr ⟨valid.1,all⟩⟩
    have off1 : ¬ ∀ j ∈ indices p, (orient (lookup p j) (w j)).2.eval a = true := fun all =>
      dead ⟨true,(panel_eval p w a true).mpr ⟨valid.1,all⟩⟩
    push Not at off0 off1
    obtain ⟨i,hi,i0⟩ := off0
    obtain ⟨j,hj,j1⟩ := off1
    have shiftedModel := (PacketOrientation.shifted_independent p w a).mpr valid
    have g := shiftedModel.2 _ (List.mem_map_of_mem hi)
    have h := shiftedModel.2 _ (List.mem_map_of_mem hj)
    exact ⟨i,hi,j,hj,valid,valid.1,g.resolve_left i0,h.resolve_right j1,i0,j1⟩
  · rintro ⟨i,hi,j,hj,_,_,_,_,off0,off1⟩ ⟨bit,model⟩
    have all := ((panel_eval p w a bit).mp model).2
    cases bit
    · exact off0 (all i hi)
    · exact off1 (all j hj)

private theorem row_eval (w : Nat → Bool) (c : PairChoice) :
    (row c).eval w = true ↔ w c.1.1 ≠ c.2.1 ∨ w c.1.2 ≠ c.2.2 := by
  rcases c with ⟨⟨i,j⟩,b,d⟩
  cases b <;> cases d <;> simp [row,forbid,Literal.eval,Bool.or_eq_true]

theorem chart_exact (p : Input) (w : Nat → Bool) :
    (chart p).eval w = true ↔ Safe p w := by
  classical
  simp only [chart,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro all a valid
    by_contra dead
    obtain ⟨i,hi,j,hj,witness⟩ := (blocked_iff valid).mp dead
    have seen := (cand_mem p i j (w i) (w j)).mpr ⟨hi,hj⟩
    exact ((row_eval w _).mp (all _ ⟨seen,a,witness⟩)).elim (fun no => no rfl) (fun no => no rfl)
  · rintro safe ⟨⟨i,j⟩,l,r⟩ ⟨hc,a,witness⟩
    apply (row_eval ..).mpr
    by_cases wi : w i = l
    · refine .inr (fun wj => ?_)
      have both := (cand_mem p i j l r).mp hc
      have split : ¬ Shared (shifted p w) a :=
        (blocked_iff witness.1).mpr ⟨i,both.1,j,both.2,by simpa [wi,wj] using witness⟩
      exact split (safe a witness.1)
    · exact .inl wi

theorem chart_binary (p : Input) : Binary (chart p) := by
  classical
  intro r used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  simp [row,forbid]

theorem orientation_iff (p : Input) :
    TwoSAT.solve (chart p) = true ↔ Admits p := by
  rw [TwoSAT.solve_eq_true_iff]
  exact ⟨fun ⟨_,w,good⟩ => ⟨w,(chart_exact p w).mp good⟩,
    fun ⟨w,safe⟩ => ⟨chart_binary p,w,(chart_exact p w).mpr safe⟩⟩

theorem finite_obstruction (p : Input) : ¬ Admits p ↔
    ∃ edges : List PairChoice, edges.length ≤ 4 * p.2.length^2 ∧
      (∀ c ∈ edges, c ∈ candidates p ∧ ∃ a, Witness p c a) ∧
      ¬ CNF.Satisfiable (edges.map row) := by
  classical
  constructor
  · intro no
    let edges := (candidates p).filter fun c => decide (∃ a, Witness p c a)
    refine ⟨edges,?_,?_,?_⟩
    · rw [← candidates_length]
      exact List.length_filter_le _ _
    · intro c hc
      simpa only [edges,List.mem_filter,decide_eq_true_eq] using hc
    · rintro ⟨w,model⟩
      exact no ⟨w,(chart_exact p w).mp model⟩
  · rintro ⟨edges,_,valid,no⟩ ⟨w,safe⟩
    apply no
    refine ⟨w,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have model := (chart_exact p w).mpr safe
    have edge : row c ∈ chart p := List.mem_map.mpr
      ⟨c,List.mem_filter.mpr ⟨(valid c hc).1,decide_eq_true ((valid c hc).2)⟩,rfl⟩
    exact (CNF.eval_eq_true_iff ..).mp model _ edge

private def rename (l : Literal Nat) : Literal Nat := (l.1 + 3,l.2)

private def clausePacket (r : Clause Nat) : Packet :=
  ([[(0,true)] ++ (r.take 1).map rename],[(r.drop 1).map rename])

private def dummy (v : Nat) : Packet := ([[(0,true),(v,true)]],[[(v,false)]])

def challenge (f : CNF Nat) : Input := ([],dummy 1 :: dummy 2 :: f.map clausePacket)

private theorem dummy_eval (a : Nat → Bool) (v : Nat) :
    ((dummy v).1.eval a = true ↔ a 0 = true ∨ a v = true) ∧
    ((dummy v).2.eval a = true ↔ a v = false) := by
  simp [dummy,Literal.eval]

private theorem first_when_open (a : Nat → Bool) (r : Clause Nat) (on : a 0 = true) :
    (clausePacket r).1.eval a = true := by
  simp [clausePacket,Literal.eval,on]

private theorem clause_packet_eval (a : Nat → Bool) (r : Clause Nat) :
    ((clausePacket r).1.eval a = true ∨ (clausePacket r).2.eval a = true) ↔
      a 0 = true ∨ r.eval (fun v => a (v+3)) = true := by
  have map_eval (s : Clause Nat) :
      Clause.eval a (s.map rename) = s.eval (fun v => a (v+3)) := by
    simp only [Clause.eval,List.any_map]
    rfl
  have split : r.eval (fun v => a (v+3)) =
      (Clause.eval (fun v => a (v+3)) (r.take 1) || Clause.eval (fun v => a (v+3)) (r.drop 1)) := by
    conv_lhs => rw [← List.take_append_drop 1 r]
    simp only [Clause.eval,List.any_append]
  simp only [clausePacket,List.singleton_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    Clause.eval_cons,Literal.eval,beq_iff_eq,map_eval,split,Bool.or_eq_true]
  tauto

theorem challenge_model (f : CNF Nat) (a : Nat → Bool) :
    Independent (challenge f) a ↔ a 0 = true ∨ f.eval (fun v => a (v+3)) = true := by
  constructor
  · intro model
    by_cases openGate : a 0 = true
    · exact .inl openGate
    · right
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      have paid := model.2 (clausePacket r) (by
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used)))
      exact ((clause_packet_eval a r).mp paid).resolve_left openGate
  · intro model
    refine ⟨rfl,?_⟩
    intro g used
    simp only [challenge,List.mem_cons] at used
    have dummy_paid (v : Nat) : (dummy v).1.eval a = true ∨ (dummy v).2.eval a = true := by
      cases flag : a v
      · exact .inr ((dummy_eval a v).2.mpr flag)
      · exact .inl ((dummy_eval a v).1.mpr (.inr flag))
    rcases used with rfl | rfl | rest
    · exact dummy_paid 1
    · exact dummy_paid 2
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
      exact (clause_packet_eval a r).mpr
        (model.imp_right (fun yes => (CNF.eval_eq_true_iff ..).mp yes r hr))

private theorem default_shared {f : CNF Nat} (a : Nat → Bool) (on : a 0 = true) :
    Shared (shifted (challenge f) (fun _ => false)) a := by
  refine ⟨false,(panel_eval ..).mpr ⟨rfl,?_⟩⟩
  intro i hi
  have used := lookup_mem hi
  change (lookup (challenge f) i).1.eval a = true
  simp only [challenge,List.mem_cons] at used
  unfold challenge
  rcases used with eq | eq | rest
  · rw [eq]
    exact (dummy_eval a 1).1.mpr (.inl on)
  · rw [eq]
    exact (dummy_eval a 2).1.mpr (.inl on)
  · obtain ⟨r,_,eq⟩ := List.mem_map.mp rest
    rw [← eq]
    exact first_when_open a r on

theorem challenge_always_live (f : CNF Nat) : ∃ a, Independent (challenge f) a :=
  ⟨fun _ => true,(challenge_model ..).mpr (.inl rfl)⟩

private def lift (a : Nat → Bool) (x y : Bool) (v : Nat) : Bool :=
  if v = 0 then false else if v = 1 then x else if v = 2 then y else a (v-3)

theorem challenge_admits_iff (f : CNF Nat) : Admits (challenge f) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro ⟨w,safe⟩ ⟨a,model⟩
    let b := lift a (w 0) (!w 1)
    have frame : (fun v => b (v+3)) = a := by
      funext v
      have h1 : v+3 ≠ 1 := by omega
      have h2 : v+3 ≠ 2 := by omega
      simp [b,lift,h1,h2]
    have valid := (challenge_model f b).mpr (.inr (frame.symm ▸ model))
    have off : Witness (challenge f) ((0,1),(w 0,w 1)) b := by
      refine ⟨valid,?_⟩
      change PacketSharing.Disagreement [] (orient (dummy 1) (w 0)) (orient (dummy 2) (w 1)) b
      cases wi : w 0 <;> cases wj : w 1 <;>
        simp [PacketSharing.Disagreement,orient,dummy,b,lift,wi,wj,Literal.eval]
    have rejected := (blocked_iff valid).mpr
      ⟨0,by simp [indices,challenge],1,by simp [indices,challenge],off⟩
    exact rejected (safe b valid)
  · intro no
    refine ⟨fun _ => false,fun a model => default_shared a ?_⟩
    exact ((challenge_model f a).mp model).resolve_right (fun yes => no ⟨_,yes⟩)

theorem challenge_fits {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3) :
    PacketSharing.fits (challenge f) = true := by
  refine (PacketSharing.fits_iff ..).mpr ⟨by simp [Binary,challenge],?_⟩
  intro g used
  simp only [challenge,List.mem_cons] at used
  rcases used with rfl | rfl | rest
  · simp [dummy,Binary]
  · simp [dummy,Binary]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
    have width := small r hr
    simp [clausePacket,Binary]
    omega

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev G := encPair C C
private abbrev GS := encList G
private abbrev I := PacketSharing.encInput

attribute [local irreducible] ComputableInPolyTime

private theorem rename_poly : ComputableInPolyTime rename L L :=
  (binary_add' (fst N B) (const 3)).prod (snd N B)

private theorem clausePacket_poly : ComputableInPolyTime clausePacket R G := by
  let one := const (encIn := R) (encOut := U) 1
  let front := (map rename_poly).comp (listTakeWithInput id' one)
  let back := (map rename_poly).comp (listDropWithInput id' one)
  let guarded := cons' (const (encOut := L) (0,true)) front
  exact (cons' guarded (const [])).prod (cons' back (const []))

theorem challenge_poly : ComputableInPolyTime challenge encCNF PacketSharing.encInput :=
  (const (encOut := C) []).prod
    (cons' (const (encOut := G) (dummy 1)) (cons' (const (encOut := G) (dummy 2)) (map clausePacket_poly)))

def compile (f : CNF Nat) : Input :=
  if EUThreeSAT.syntaxCheck f then challenge f else ([],[])

theorem compile_poly : ComputableInPolyTime compile encCNF PacketSharing.encInput :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite challenge_poly (const _)

private theorem empty_accepts : Admits ([],[]) := by
  exact ⟨fun _ => false,fun a _ => ⟨false,by simp [PacketSharing.panel,shifted,indices]⟩⟩

theorem compile_mem_iff (f : CNF Nat) : compile f ∈ Recognition ↔ f ∉ EUThreeSAT := by
  change Admits (compile f) ↔ ¬ (f.IsExactThreeDistinct ∧ f.Satisfiable)
  by_cases check : EUThreeSAT.syntaxCheck f = true
  · have good := (EUThreeSAT.syntaxCheck_iff f).mp check
    simp [compile,check,challenge_admits_iff,good]
  · have bad : ¬ f.IsExactThreeDistinct := fun yes => check ((EUThreeSAT.syntaxCheck_iff f).mpr yes)
    simp [compile,check,empty_accepts,bad]

theorem compile_promise (f : CNF Nat) :
    (compile f).1 = [] ∧ PacketSharing.fits (compile f) = true ∧ ∃ a, Independent (compile f) a := by
  by_cases check : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp check
    have small (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 3 := by
      obtain ⟨l,m,n,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r hr)
      simp
    simpa [compile,check,challenge] using
      And.intro (rfl : (challenge f).1 = []) ⟨challenge_fits small,challenge_always_live f⟩
  · refine ⟨by simp [compile,check],by simp [compile,check,PacketSharing.fits,PacketSharing.thin],?_⟩
    exact ⟨fun _ => false,by simp [compile,check,Independent]⟩

theorem recognition_coNPHard : coNPHard PacketSharing.encInput Recognition := by
  have reduction : PolyTimeReducible encCNF PacketSharing.encInput EUThreeSATᶜ Recognition :=
    ⟨compile,compile_poly,fun f => (compile_mem_iff f).symm⟩
  exact EUThreeSAT_npHard.compl.trans reduction

theorem promised_recognizer_implies_P_eq_NP (d : Input → Bool)
    (poly : ComputableInPolyTime d PacketSharing.encInput encBool)
    (correct : ∀ p, p.1 = [] → PacketSharing.fits p = true → (∃ a, Independent p a) →
      (d p = true ↔ Admits p))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have inP : EUThreeSATᶜ ∈ P encCNF := by
    refine ⟨d ∘ compile,poly.comp compile_poly,fun f => ?_⟩
    obtain ⟨b,fit,live⟩ := compile_promise f
    exact (compile_mem_iff f).symm.trans (correct _ b fit live).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P (by simpa using compl_mem_P inP) enc

def unionPacket (p : Packet) : CNF Nat :=
  p.1.flatMap fun l => p.2.map fun r => l ++ r

def baseline (p : Input) : CNF Nat := p.1 ++ p.2.flatMap unionPacket

private theorem missing_row {f : CNF Nat} {a : Nat → Bool} (off : f.eval a ≠ true) :
    ∃ r ∈ f, r.eval a ≠ true := by
  classical
  by_contra none
  exact off ((CNF.eval_eq_true_iff ..).mpr (fun r hr => by
    by_contra rejected
    exact none ⟨r,hr,rejected⟩))

theorem union_eval (p : Packet) (a : Nat → Bool) :
    (unionPacket p).eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true := by
  have line (l r : Clause Nat) : Clause.eval a (l ++ r) = true ↔
      l.eval a = true ∨ r.eval a = true := by
    simp only [Clause.eval,List.any_append,Bool.or_eq_true]
  simp only [unionPacket,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map,line]
  constructor
  · intro all
    by_cases wins : p.1.eval a = true
    · exact .inl ((CNF.eval_eq_true_iff ..).mp wins)
    · obtain ⟨r,hr,off⟩ := missing_row wins
      exact .inr fun s hs => (all r hr s hs).resolve_left off
  · rintro (l | r) c hc d hd
    · exact .inl (l c hc)
    · exact .inr (r d hd)

theorem baseline_eval (p : Input) (a : Nat → Bool) :
    (baseline p).eval a = true ↔ Independent p a := by
  have rows : CNF.eval a (p.2.flatMap unionPacket) = true ↔
      ∀ g ∈ p.2, (unionPacket g).eval a = true := by
    simp only [CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  simp only [baseline,CNF.eval_append,Bool.and_eq_true,rows,union_eval,Independent]

open BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice (deny)

private theorem deny_eval (r : Clause Nat) (a : Nat → Bool) :
    (deny r).eval a = true ↔ r.eval a ≠ true := by
  change (deny r).eval a = true ↔ ¬ r.eval a = true
  rw [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [deny,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval,beq_iff_eq]
  constructor
  · rintro all ⟨l,hl,yes⟩
    have off := all l hl
    rw [yes] at off
    cases val : l.2 <;> simp [val] at off
  · intro off l hl
    have diff : a l.1 ≠ l.2 := fun yes => off ⟨l,hl,yes⟩
    cases sign : l.2 <;> cases val : a l.1 <;> simp_all

def counterexample (p : Input) (c : PairChoice) (l r : Clause Nat) : CNF Nat :=
  baseline p ++ PacketSharing.query p.1 (left p c) (right p c) l r

theorem query_witness (p : Input) (c : PairChoice) :
    (∃ l ∈ (left p c).1, ∃ r ∈ (right p c).2, (counterexample p c l r).Satisfiable) ↔
      ∃ a, Witness p c a := by
  simp only [CNF.Satisfiable,counterexample,PacketSharing.query,CNF.eval_append,
    Bool.and_eq_true,baseline_eval,deny_eval]
  constructor
  · rintro ⟨l,hl,r,hr,a,model,⟨⟨⟨base,g⟩,h⟩,lo⟩,ro⟩
    exact ⟨a,model,base,g,h,fun yes => lo ((CNF.eval_eq_true_iff ..).mp yes l hl),
      fun yes => ro ((CNF.eval_eq_true_iff ..).mp yes r hr)⟩
  · rintro ⟨a,model,base,g,h,offL,offR⟩
    obtain ⟨l,hl,lo⟩ := missing_row offL
    obtain ⟨r,hr,ro⟩ := missing_row offR
    exact ⟨l,hl,r,hr,a,model,⟨⟨⟨base,g⟩,h⟩,lo⟩,ro⟩

abbrev Job := Clause Nat × CNF Nat

def tasks (p : Input) (c : PairChoice) : List Job :=
  (left p c).1.flatMap fun l =>
    (right p c).2.map fun r => (row c,counterexample p c l r)

def jobs (p : Input) : List Job := (candidates p).flatMap (tasks p)

def assemble : List Job → List Bool → CNF Nat
  | task :: rest, answer :: answers =>
    if answer then task.1 :: assemble rest answers else assemble rest answers
  | _, _ => []

private theorem assemble_mono {answers upper : List Bool} (bound : List.Forall₂ (· ≤ ·) answers upper)
    (js : List Job) : assemble js answers ⊆ assemble js upper := by
  induction bound generalizing js with
  | nil => cases js <;> simp [assemble]
  | @cons a b as bs le tail ih =>
    cases js with
    | nil => simp [assemble]
    | cons j js =>
      cases a <;> cases b
      · exact ih js
      · exact fun r seen => List.mem_cons_of_mem _ (ih js seen)
      · exact False.elim ((show ¬ ((true : Bool) ≤ false) by decide) le)
      · intro r hit
        exact (List.mem_cons.mp hit).elim (fun eq => eq ▸ List.mem_cons_self)
          (fun rest => List.mem_cons_of_mem _ (ih js rest))

open scoped Classical in
private theorem assemble_filter (js : List Job) :
    assemble js (js.map fun j => decide j.2.Satisfiable) =
      (js.filter fun j => decide j.2.Satisfiable).map Prod.fst := by
  classical
  induction js with
  | nil => rfl
  | cons j rest ih => by_cases good : j.2.Satisfiable <;> simp [assemble,good,ih]

private theorem selected_iff (p : Input) (r : Clause Nat) :
    r ∈ assemble (jobs p) ((jobs p).map fun j => by classical exact decide j.2.Satisfiable) ↔ r ∈ chart p := by
  classical
  rw [assemble_filter]
  simp only [jobs,chart,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨⟨c,hc,seen⟩,sat⟩,eq⟩
    obtain ⟨l,hl,rest⟩ := List.mem_flatMap.mp seen
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp rest
    exact ⟨c,⟨hc,(query_witness p c).mp ⟨l,hl,s,hs,sat⟩⟩,eq⟩
  · rintro ⟨c,⟨hc,witness⟩,eq⟩
    obtain ⟨l,hl,s,hs,sat⟩ := (query_witness p c).mpr witness
    exact ⟨(row c,counterexample p c l s),⟨⟨c,hc,List.mem_flatMap.mpr
      ⟨l,hl,List.mem_map_of_mem hs⟩⟩,sat⟩,eq⟩

def queryCount (p : Input) : Nat := (jobs p).length

def indexedQuery (p : Input × Nat) : CNF Nat := ((jobs p.1).getD p.2 ([],[])).2

def reject (p : Input × List Bool) : Bool := !TwoSAT.solve (assemble (jobs p.1) p.2)

private theorem assembled_binary (js : List Job)
    (small : ∀ j ∈ js, j.1.length ≤ 2) (answers : List Bool) : Binary (assemble js answers) := by
  induction js generalizing answers with
  | nil => cases answers <;> simp [assemble,Binary]
  | cons j js ih =>
    have rest := ih (fun k hk => small k (List.mem_cons_of_mem _ hk))
    rcases answers with _ | ⟨bit,bs⟩
    · simp [assemble,Binary]
    · cases bit
      · exact rest bs
      · intro r hr
        exact (List.mem_cons.mp hr).elim (fun eq => eq ▸ small j (List.mem_cons_self ..)) (rest bs r)

private theorem tasks_binary (p : Input) {j : Job} (used : j ∈ jobs p) : j.1.length ≤ 2 := by
  obtain ⟨c,_,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨l,_,rest⟩ := List.mem_flatMap.mp seen
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp rest
  simp [row,forbid]

theorem reject_monotone (p : Input) (a b : List Bool) (le : List.Forall₂ (· ≤ ·) a b) :
    reject (p,a) ≤ reject (p,b) := by
  cases check : reject (p,a)
  · exact Bool.false_le _
  · have infeasible : TwoSAT.solve (assemble (jobs p) a) ≠ true := by
      simpa [reject] using check
    have right : TwoSAT.solve (assemble (jobs p) b) ≠ true := by
      intro yes
      obtain ⟨_,w,model⟩ := (TwoSAT.solve_eq_true_iff ..).mp yes
      apply infeasible
      refine (TwoSAT.solve_eq_true_iff ..).mpr ⟨assembled_binary _ (fun _ => tasks_binary p) _,w,?_⟩
      exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r (assemble_mono le _ hr))
    simp [reject,Bool.eq_false_iff.mpr right]

theorem reject_exact (p : Input) :
    p ∈ Recognitionᶜ ↔ reject (p,truthTableAnswers (indexedQuery ⁻¹' SAT) queryCount p) = true := by
  classical
  have answers : truthTableAnswers (indexedQuery ⁻¹' SAT) queryCount p =
      (jobs p).map (fun j => decide j.2.Satisfiable) := by
    rw [truthTableAnswers_eq_map_range]
    apply List.ext_getElem
    · simp [queryCount]
    · intro i hi hj
      simp [queryCount,indexedQuery,SAT,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < (jobs p).length by simpa using hj)]
  rw [answers]
  change ¬ Admits p ↔ _
  rw [← orientation_iff, reject,Bool.not_eq_true',← Bool.not_eq_true]
  simp only [TwoSAT.solve_eq_true_iff]
  have sat : (assemble (jobs p) ((jobs p).map fun j => decide j.2.Satisfiable)).Satisfiable ↔
      (chart p).Satisfiable := by
    change (∃ a, CNF.eval a (assemble (jobs p) _) = true) ↔ ∃ a, (chart p).eval a = true
    simp only [CNF.eval_eq_true_iff,selected_iff]
  exact not_congr
    ((and_iff_right (chart_binary p)).trans
      (sat.symm.trans (and_iff_right (assembled_binary _ (fun _ => tasks_binary p) _)).symm))

private abbrev K := encPair (encPair U U) (encPair B B)
private abbrev IK := encPair I K
private abbrev IKL := encPair IK R
private abbrev IKLR := encPair IKL R
private abbrev J := encPair R C
private abbrev JS := encList J

private theorem indices_poly : ComputableInPolyTime indices I (encList U) :=
  unary_range' ((length_list G).comp (snd C GS))

private theorem product_poly {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) :
    ComputableInPolyTime (fun q : List α × List β => q.1.product q.2)
      (encPair (encList ea) (encList eb)) (encList (encPair ea eb)) := by
  let P := encPair (encList ea) (encList eb)
  let ctx := fst P ea
  let pair := (fst (encPair P ea) eb).snd'.prod (snd (encPair P ea) eb)
  have inner := mapWithInput (f := fun (q : (List α × List β) × α) b => (q.2,b)) ctx.snd' pair
  exact flatMapWithInput (fst (encList ea) (encList eb)) inner

private theorem candidates_poly : ComputableInPolyTime candidates I (encList K) := by
  let idx := product_poly U U |>.comp (indices_poly.prod indices_poly)
  exact (product_poly (encPair U U) (encPair B B)).comp
    (idx.prod (const (encOut := encList (encPair B B)) (bits.product bits)))

private theorem lookup_poly :
    ComputableInPolyTime (fun q : Input × Nat => lookup q.1 q.2) (encPair I U) G :=
  listGetDWithInput (fst I U).snd' (snd I U) ([],[])

private theorem orient_poly :
    ComputableInPolyTime (fun q : Packet × Bool => orient q.1 q.2) (encPair G B) G := by
  let orig := fst G B
  exact (snd G B).ite (orig.snd'.prod orig.fst') orig

private theorem left_poly : ComputableInPolyTime (fun q : Input × PairChoice => left q.1 q.2) IK G := by
  let i := snd I K
  let pkt := lookup_poly.comp ((fst I K).prod i.fst'.fst')
  exact orient_poly.comp (pkt.prod i.snd'.fst')

private theorem right_poly : ComputableInPolyTime (fun q : Input × PairChoice => right q.1 q.2) IK G := by
  let i := snd I K
  let pkt := lookup_poly.comp ((fst I K).prod i.fst'.snd')
  exact orient_poly.comp (pkt.prod i.snd'.snd')

private theorem row_poly : ComputableInPolyTime row K R := by
  let names := fst (encPair U U) (encPair B B)
  let flags := snd (encPair U U) (encPair B B)
  let l := (unary_to_binary.comp names.fst').prod (bool_not.comp flags.fst')
  let r := (unary_to_binary.comp names.snd').prod (bool_not.comp flags.snd')
  exact cons' l (cons' r (const []))

private theorem union_poly : ComputableInPolyTime unionPacket G C := by
  let data := fst G R
  let q := fst (encPair G R) R
  let append := listAppend' q.snd' (snd (encPair G R) R)
  have inner := mapWithInput
    (f := fun (p : Packet × Clause Nat) r => p.2 ++ r) data.snd' append
  exact flatMapWithInput (fst C C) inner

private theorem baseline_poly : ComputableInPolyTime baseline I C := by
  let step := union_poly.comp (snd I G)
  have flat := flatMapWithInput (f := fun (_ : Input) g => unionPacket g) (snd C GS) step
  exact listAppend' (fst C GS) flat

private theorem deny_poly : ComputableInPolyTime deny R C :=
  map (cons' ((fst N B).prod (bool_not.comp (snd N B))) (const []))

private theorem counterexample_poly :
    ComputableInPolyTime (fun q : ((Input × PairChoice) × Clause Nat) × Clause Nat =>
      counterexample q.1.1.1 q.1.1.2 q.1.2 q.2) IKLR C := by
  let front := fst IKL R
  let ctx := front.fst'
  let inP := ctx.fst'
  let g := left_poly.comp ctx
  let h := right_poly.comp ctx
  let body := listAppend' (listAppend' inP.fst' g.snd') h.fst'
  let restricted := listAppend' (listAppend' body (deny_poly.comp front.snd'))
    (deny_poly.comp (snd IKL R))
  exact listAppend' (baseline_poly.comp inP) restricted

private theorem tasks_poly :
    ComputableInPolyTime (fun q : Input × PairChoice => tasks q.1 q.2) IK JS := by
  let ctx := fst IKL R
  let form := row_poly.comp ctx.fst'.snd'
  have each := mapWithInput (f := fun (q : (Input × PairChoice) × Clause Nat) r =>
    (row q.1.2,counterexample q.1.1 q.1.2 q.2 r)) (right_poly.comp (fst IK R)).snd'
    (form.prod counterexample_poly)
  exact flatMapWithInput left_poly.fst' each

theorem jobs_poly : ComputableInPolyTime jobs I JS :=
  flatMapWithInput candidates_poly tasks_poly

theorem queryCount_poly : ComputableInPolyTime queryCount I U :=
  (length_list J).comp jobs_poly

theorem indexedQuery_poly : ComputableInPolyTime indexedQuery (encPair I U) C :=
  (listGetDWithInput (jobs_poly.comp (fst I U)) (snd I U) ([],[])).snd'

private theorem zip_assemble (xs : List Job) (ans : List Bool) :
    (xs.zip ans).flatMap (fun j => if j.2 then [j.1.1] else []) = assemble xs ans := by
  induction xs generalizing ans with
  | nil => cases ans <;> rfl
  | cons j rest ih =>
    rcases ans with _ | ⟨flag,bs⟩
    · rfl
    · cases flag <;> simp [assemble,ih]

theorem reject_poly : ComputableInPolyTime reject (encPair I encBits) B := by
  let Z := encPair J B
  let pair := (jobs_poly.comp (fst I encBits)).prod (bitsToList.comp (snd I encBits))
  let aligned := (zip J B).comp pair
  let emit : ComputableInPolyTime (fun j : Job × Bool => if j.2 then [j.1.1] else []) Z C :=
    (snd J B).ite (cons' (fst J B).fst' (const [])) (const [])
  have flattening := flatMapWithInput
    (f := fun (_ : Input × List Bool) (j : Job × Bool) => if j.2 then [j.1.1] else [])
    aligned (emit.comp (snd (encPair I encBits) Z))
  have showRows : ComputableInPolyTime (fun p : Input × List Bool => assemble (jobs p.1) p.2)
      (encPair I encBits) C := flattening.of_enc_eq (fun _ => congrArg C (zip_assemble ..).symm)
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp showRows)

theorem rejection_positive_reduction :
    PolyTimePTTReducible PacketSharing.encInput encCNF Recognitionᶜ SAT :=
  ⟨queryCount,indexedQuery,reject,
    ⟨queryCount_poly,indexedQuery_poly,reject_poly,reject_monotone⟩,reject_exact⟩

theorem recognition_mem_coNP : Recognition ∈ coNP PacketSharing.encInput :=
  rejection_positive_reduction.mem_NP SAT.mem_NP

theorem recognition_coNPComplete : coNPComplete PacketSharing.encInput Recognition :=
  ⟨recognition_mem_coNP,recognition_coNPHard⟩

private def bitPacket (v : Nat) : Packet := ([[(v,true)]],[[(v,false)]])

private def bothEqual : CNF Nat := [[(0,false),(1,true)],[(0,true),(1,false)]]

private def rescued : Input := ([],[bitPacket 0,bitPacket 1,(bothEqual,bothEqual)])

private theorem bothEqual_eval (a : Nat → Bool) : bothEqual.eval a = true ↔ a 0 = a 1 := by
  cases x : a 0 <;> cases y : a 1 <;> simp [bothEqual,x,y,Literal.eval]

theorem globally_safe_after_local_rejection :
    Admits rescued ∧ TwoSAT.solve (PacketOrientation.chart rescued) = false := by
  constructor
  · refine ⟨fun _ => false,?_⟩
    intro a model
    have equal := (model.2 (bothEqual,bothEqual) (by simp [rescued])).elim id id
    have same := (bothEqual_eval a).mp equal
    change Shared rescued a
    cases x : a 0
    · have y := same.symm.trans x
      refine ⟨true,(PacketSharing.panel_eval ..).mpr ⟨rfl,?_⟩⟩
      simp [rescued,bitPacket,x,y,equal,Literal.eval]
    · have y := same.symm.trans x
      refine ⟨false,(PacketSharing.panel_eval ..).mpr ⟨rfl,?_⟩⟩
      simp [rescued,bitPacket,x,y,equal,Literal.eval]
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨w,ok⟩ := (PacketOrientation.chart_solve_iff rescued).mp yes
    have small : PacketSharing.fits rescued = true := by decide
    have test := (PacketSharing.compatible_iff (PacketOrientation.shifted_fits small w)).mp ok
    let a (v : Nat) := if v = 0 then w 0 else !w 1
    have g : orient (bitPacket 0) (w 0) ∈ (shifted rescued w).2 := by
      exact List.mem_map_of_mem (show 0 ∈ indices rescued by decide)
    have h : orient (bitPacket 1) (w 1) ∈ (shifted rescued w).2 := by
      exact List.mem_map_of_mem (show 1 ∈ indices rescued by decide)
    apply test _ g _ h a
    change PacketSharing.Disagreement [] (orient (bitPacket 0) (w 0)) (orient (bitPacket 1) (w 1)) a
    cases x : w 0 <;> cases y : w 1 <;>
      simp [PacketSharing.Disagreement,a,orient,bitPacket,x,y,Literal.eval]

#print axioms chart_exact
#print axioms safe_iff_pointwise
#print axioms orientation_iff
#print axioms finite_obstruction
#print axioms challenge_admits_iff
#print axioms compile_promise
#print axioms compile_poly
#print axioms recognition_coNPHard
#print axioms promised_recognizer_implies_P_eq_NP
#print axioms query_witness
#print axioms reject_exact
#print axioms reject_monotone
#print axioms rejection_positive_reduction
#print axioms recognition_coNPComplete
#print axioms globally_safe_after_local_rejection

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.GlobalOrientation
