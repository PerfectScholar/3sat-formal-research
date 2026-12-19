import ResidualAffinePhaseMaskSeedBinaryLocal
import ResidualAffinePhaseMaskJointFactors

/-! Compile ordinary clauses through a single shared affine readout. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open SignedAffineStamps (Stamp Stamps analyze stamp stamps certificate)

abbrev Catalog := Names × Stamps

def visible (v : Nat) : Eqn := ⟨[v,v],false⟩

def extend (q : Query) : Equations := q.1 ++ q.2.distinctVars.map visible

theorem extend_holds (q : Query) (a : Assignment) : (extend q).Holds a ↔ q.1.Holds a := by
  rw [extend,AffineRelativeBasis.holds_append]
  refine ⟨And.left,fun ha => ⟨ha,?_⟩⟩
  intro e he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  change a v + (a v + 0) = false
  cases a v <;> rfl

theorem ordinary_named {q : Query} {r : Row} (used : r ∈ q.2) {l : Literal Nat} (there : l ∈ r) :
    l.1 ∈ XORSAT.labels (extend q) := by
  have known : l.1 ∈ q.2.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,there⟩)
  exact XORSAT.mem_labels.mpr ⟨visible l.1,List.mem_append_right _ (List.mem_map_of_mem known),by simp [visible]⟩

def data (F : Equations) : Catalog := (XORSAT.labels F,(analyze F).2)

def read (d : Catalog) (l : Literal Nat) : Eqn :=
  match d.2.find? (fun entry => entry.1 == l.1) with
  | none => ⟨[l.1],!l.2⟩
  | some entry => ⟨Readout.support d.1 entry.2.coeffs,entry.2.rhs + !l.2⟩

theorem read_nodup (F : Equations) (l : Literal Nat) : (read (data F) l).vars.Nodup := by
  unfold read
  split
  · simp
  · exact (Readout.support_sublist ..).nodup (XORSAT.nodup_labels F)

private theorem find_stamp (F : Equations) {v : Nat} (known : v ∈ XORSAT.labels F) :
    (data F).2.find? (fun entry => entry.1 == v) = some (stamp (certificate F).1 (XORSAT.labels F) v) := by
  let target := stamp (certificate F).1 (XORSAT.labels F) v
  have there : target ∈ (data F).2 := List.mem_map_of_mem known
  cases hit : (data F).2.find? (fun entry => entry.1 == v) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp hit) _ there (by simp [target,stamp]))
  | some result =>
    have nameMatches : (result.1 == v) = true :=
      (List.find?_eq_some_iff_append (p := fun entry : Stamp => entry.1 == v)).mp hit |>.1
    have atName : result.1 = v := beq_iff_eq.mp nameMatches
    have listed : result ∈ stamps F (certificate F).1 := List.mem_of_find?_eq_some hit
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp listed
    change w = v at atName
    subst w
    rfl

def Reads (F : Equations) (seed model : Assignment) : Prop :=
  ∀ v ∈ XORSAT.labels F,
    AffineSharedElimination.residual (stamp (certificate F).1 (XORSAT.labels F) v).2
      ((XORSAT.labels F).map seed) = model v

theorem read_exact {F : Equations} {seed model : Assignment} (agrees : Reads F seed model)
    (l : Literal Nat) (known : l.1 ∈ XORSAT.labels F) :
    (read (data F) l).Holds seed ↔ l.eval model = false := by
  let s := stamp (certificate F).1 (XORSAT.labels F) l.1
  unfold read
  rw [find_stamp F known]
  have bit := agrees l.1 known
  change AffineSharedElimination.residual s.2 ((XORSAT.labels F).map seed) = model l.1 at bit
  rw [AffineSharedElimination.residual,Readout.dot_support] at bit
  change ((Readout.support (XORSAT.labels F) s.2.coeffs).map seed).sum = s.2.rhs + !l.2 ↔
    l.eval model = false
  rw [Literal.eval,← bit]
  generalize (List.map seed (Readout.support (XORSAT.labels F) s.2.coeffs)).sum = x
  generalize s.2.rhs = y
  generalize l.2 = z
  cases x <;> cases y <;> cases z <;> decide

theorem denial_exact {F : Equations} {seed model : Assignment} (agrees : Reads F seed model)
    (r : Row) (known : ∀ l ∈ r, l.1 ∈ XORSAT.labels F) :
    AffineSystem.Holds (r.map (read (data F))) seed ↔ r.eval model = false := by
  rw [← Bool.not_eq_true,Clause.eval_eq_true_iff]
  simp only [AffineSystem.Holds,List.forall_mem_map,not_exists,not_and]
  constructor
  · intro h l hl yes
    have no := (read_exact agrees l (known l hl)).mp (h l hl)
    exact Bool.false_ne_true (no.symm.trans (beq_iff_eq.mpr yes))
  · intro h l hl
    exact (read_exact agrees l (known l hl)).mpr (Bool.eq_false_iff.mpr (fun yes => h l hl (beq_iff_eq.mp yes)))

def gather (results : List (Option (CNF Nat))) : Option (CNF Nat) :=
  if results.all Option.isSome then some (results.flatMap (fun f => f.getD [])) else none

def translate (f : CNF Nat) (d : Catalog) : Option (CNF Nat) :=
  gather (f.map fun r => encode (r.map (read d)))

theorem translate_each {f out : CNF Nat} {d : Catalog} (hit : translate f d = some out) :
    (∀ r ∈ f, ∃ compiled, encode (r.map (read d)) = some compiled) ∧
      out = f.flatMap (fun r => (encode (r.map (read d))).getD []) := by
  unfold translate gather at hit
  split at hit
  · rename_i done
    have each (r : Row) (hr : r ∈ f) :
        (encode (r.map (read d))).isSome = true := List.all_eq_true.mp done _ (List.mem_map_of_mem hr)
    refine ⟨fun r hr => ?_,?_⟩
    · cases eq : encode (r.map (read d)) with
      | none =>
        have impossible := each r hr
        simp [eq] at impossible
      | some g => exact ⟨g,rfl⟩
    · simpa only [List.flatMap_map,Function.comp_apply] using (Option.some.inj hit).symm
  · cases hit

theorem translate_exact {f out : CNF Nat} {F : Equations}
    (got : translate f (data F) = some out) {seed model : Assignment} (agrees : Reads F seed model)
    (named : ∀ r ∈ f, ∀ l ∈ r, l.1 ∈ XORSAT.labels F) :
    out.eval seed = true ↔ f.eval model = true := by
  obtain ⟨each,eq⟩ := translate_each got
  rw [eq,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [List.forall_mem_flatMap]
  have block (r : Row) (hr : r ∈ f) :
      ((encode (r.map (read (data F)))).getD []).eval seed = true ↔ r.eval model = true := by
    obtain ⟨g,produced⟩ := each r hr
    rw [produced,Option.getD_some,encode_exact produced,denial_exact agrees r (named r hr)]
    cases r.eval model <;> decide
  exact ⟨fun valid r hr => (block r hr).mp ((CNF.eval_eq_true_iff ..).mpr (valid r hr)),
    fun valid r hr => (CNF.eval_eq_true_iff ..).mp ((block r hr).mpr (valid r hr))⟩

theorem translate_width {f out : CNF Nat} {d : Catalog} (got : translate f d = some out) :
    ∀ r ∈ out, r.length ≤ 2 := by
  obtain ⟨each,eq⟩ := translate_each got
  intro r hr
  rw [eq] at hr
  obtain ⟨input,listed,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨output,found⟩ := each input listed
  rw [found,Option.getD_some] at inside
  exact encode_width found r inside

theorem translate_complete (F : Equations) (f : CNF Nat) :
    (∃ out, translate f (data F) = some out) ↔
      ∀ r ∈ f, ∃ g : CNF Nat, (∀ l ∈ g, l.length ≤ 2) ∧
        ∀ a : Assignment, g.eval a = true ↔ ¬ AffineSystem.Holds (r.map (read (data F))) a := by
  constructor
  · rintro ⟨out,found⟩ r hr
    obtain ⟨g,compiled⟩ := (translate_each found).1 r hr
    exact ⟨g,encode_width compiled,encode_exact compiled⟩
  · intro exactness
    have all : (f.map fun r => encode (r.map (read (data F)))).all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro result inList
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inList
      obtain ⟨g,small,correct⟩ := exactness r hr
      have nodup (e : Eqn) (used : e ∈ r.map (read (data F))) : e.vars.Nodup := by
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
        exact read_nodup F l
      obtain ⟨out,found⟩ := encode_complete nodup small correct
      simp only [found,Option.isSome_some]
    refine ⟨(f.map fun r => encode (r.map (read (data F)))).flatMap (fun g => g.getD []),?_⟩
    unfold translate gather
    rw [ite_eq_left all]

theorem translate_count {f out : CNF Nat} {d : Catalog} (got : translate f d = some out) :
    out.length ≤ 4 * f.length := by
  obtain ⟨each,eq⟩ := translate_each got
  rw [eq]
  have bound (rs : CNF Nat) (sub : rs ⊆ f) :
      (rs.flatMap (fun r => (encode (r.map (read d))).getD [])).length ≤ 4 * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨g,found⟩ := each r (sub List.mem_cons_self)
      have head := encode_count found
      have tail := ih (fun t ht => sub (List.mem_cons_of_mem _ ht))
      rw [List.flatMap_cons,List.length_append,found,Option.getD_some,List.length_cons]
      omega
  exact bound f (fun _ h => h)

def compile (q : Query) : Option (CNF Nat) :=
  let F := extend q
  let d := analyze F
  if d.1 then translate q.2 (XORSAT.labels F,d.2) else some [[]]

theorem compile_exact {q : Query} {out : CNF Nat} (got : compile q = some out) :
    out.Satisfiable ↔ Satisfiable q := by
  let F := extend q
  change (if (analyze F).1 then translate q.2 (data F) else some [[]]) = some out at got
  split at got
  · rename_i live
    have tape : (certificate F).2 = true := live
    constructor
    · rintro ⟨seed,accepted⟩
      have width : ((XORSAT.labels F).map seed).length = (XORSAT.labels F).length := List.length_map _
      obtain ⟨model,board,agrees⟩ := SignedAffineStamps.seed_model F tape width
      exact ⟨model,(extend_holds ..).mp board,(translate_exact got agrees (fun _ hr _ hl =>
        ordinary_named hr hl)).mp accepted⟩
    · rintro ⟨model,board,accepted⟩
      have valid : F.Holds model := (extend_holds ..).mpr board
      have reads : Reads F model model := fun _ hv => SignedAffineStamps.stamp_value F valid hv
      exact ⟨model,(translate_exact got reads (fun _ hr _ hl => ordinary_named hr hl)).mpr accepted⟩
  · rename_i absent
    obtain rfl := Option.some.inj got
    constructor
    · rintro ⟨a,ha⟩
      simp [CNF.eval_cons,Clause.eval_nil] at ha
    · rintro ⟨a,ha,_⟩
      exact (absent ((SignedAffineStamps.analyze_live F).mpr ⟨a,(extend_holds ..).mpr ha⟩)).elim

theorem compile_width {q : Query} {out : CNF Nat} (got : compile q = some out) :
    ∀ r ∈ out, r.length ≤ 2 := by
  change (if (analyze (extend q)).1 then translate q.2 (data (extend q)) else some [[]]) = some out at got
  split at got
  · exact translate_width got
  · obtain rfl := Option.some.inj got
    simp

def solve (q : Query) : Option Bool :=
  match compile q with
  | some out => some (TwoSAT.solve out)
  | none => Separator.solve 2 q

theorem solve_exact {q : Query} {b : Bool} (found : solve q = some b) :
    b = true ↔ Satisfiable q := by
  cases got : compile q with
  | none => exact Separator.solve_exact (by simpa only [solve,got] using found)
  | some out =>
    have eq : TwoSAT.solve out = b := by simpa only [solve,got,Option.some.injEq] using found
    rw [← eq,TwoSAT.solve_eq_true_iff]
    exact (and_iff_right (compile_width got)).trans (compile_exact got)

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (found : tryMask p = some b) :
    b = true ↔ HasMask p := (solve_exact found).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i test
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp test)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary
