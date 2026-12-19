import ResidualSignedIncidenceComponents

/-! Exact projection of every detected signed-incidence component of an input formula. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib.Logic.PL
open PhaseJoin
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel)

set_option maxHeartbeats 1100000

private theorem rows_link {f : CNF Nat} {b : Names} (owners : ConsistentOwners f b)
    {r s : Row} (hr : r ∈ f) (hs : s ∈ f) {v : Nat} (inside : v ∈ b)
    (atR : ∃ sign : Bool,(v,sign) ∈ r) (atS : ∃ sign : Bool,(v,sign) ∈ s) :
    Relation.ReflTransGen (Component.link f b) r s := by
  by_cases same : r = s
  · subst s
    exact .refl
  obtain ⟨left,hleft⟩ := atR
  obtain ⟨right,hright⟩ := atS
  have apart : left ≠ right := fun eq => same (owners (v,left) inside r hr s hs hleft (eq.symm ▸ hright))
  have flip : left = !right := by cases left <;> cases right <;> simp_all
  exact .single ⟨hr,hs,(v,right),hright,inside,by rw [← flip]; exact hleft⟩

private theorem link_reverse {f : CNF Nat} {b : Names} {r s : Row} (forward : Component.link f b r s) :
    Component.link f b s r := by
  obtain ⟨hr,hs,l,hl,inside,used⟩ := forward
  refine ⟨hs,hr,(l.1,!l.2),used,inside,?_⟩
  simp [hl]

private theorem walk_reverse {f : CNF Nat} {b : Names} {r s : Row}
    (forward : Relation.ReflTransGen (Component.link f b) r s) :
    Relation.ReflTransGen (Component.link f b) s r := by
  induction forward with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (link_reverse edge)).trans ih

theorem scoped_block_owners {q : Trim.Query} (scope : q.2 ⊆ inside q.1)
    {b : Names} (used : b ∈ catalogue q) : ConsistentOwners (localRows q.1 b) b := by
  intro l hl r hr s hs hR hS
  have inQuery : l.1 ∈ inside q.1 := scope (Blocks.mem_active.mp (Blocks.block_scope used hl)).2
  exact owners_of_subset (fun _ h => (mem_local.mp h).1) l inQuery r hr s hs hR hS

theorem block_owners {f : CNF Nat} {b : Names} (used : b ∈ catalogue (query f)) :
    ConsistentOwners (localRows f b) b :=
  scoped_block_owners (fun _ seen => seen) used

theorem scoped_block_connected {q : Trim.Query} (scope : q.2 ⊆ inside q.1)
    {b : Names} (used : b ∈ catalogue q) : Component.Connected (localRows q.1 b) b := by
  let f := q.1
  obtain ⟨seed,seedLive,label⟩ := Blocks.block_cases used
  have eq : atSeed q seed = b := label
  have closed := catalogue_closed used
  have inB : seed ∈ b := eq ▸ seed_hit seedLive
  obtain ⟨root,rootOn,rootSign,rootLit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp seedLive).1)
  have localRoot : root ∈ localRows f b := mem_local.mpr ⟨rootOn,(seed,rootSign),rootLit,inB⟩
  have travels {z : Nat} (steps : Relation.ReflTransGen (hop q) seed z) :
      z ∈ b ∧ ∀ r ∈ localRows f b, (∃ bit : Bool,(z,bit) ∈ r) →
        Relation.ReflTransGen (Component.link (localRows f b) b) root r := by
    induction steps with
    | refl =>
      exact ⟨inB,fun _ hr hit => rows_link (scoped_block_owners scope used) localRoot hr inB ⟨rootSign,rootLit⟩ hit⟩
    | tail _ edge ih =>
      obtain ⟨live,row,hw,⟨first,insideFirst⟩,⟨last,insideLast⟩⟩ := edge
      have localRow : row ∈ localRows f b := mem_local.mpr ⟨hw,_,insideFirst,ih.1⟩
      have here := closed row localRow _ insideLast (Blocks.mem_active.mp live).2
      exact ⟨here,fun _ hr hit => (ih.2 row localRow ⟨first,insideFirst⟩).trans
        (rows_link (scoped_block_owners scope used) localRow hr here ⟨last,insideLast⟩ hit)⟩
  have toRow (r : Row) (hr : r ∈ localRows f b) :
      Relation.ReflTransGen (Component.link (localRows f b) b) root r := by
    obtain ⟨_,l,atRow,atB⟩ := mem_local.mp hr
    have route := block_walk seedLive eq atB
    exact (travels route).2 r hr ⟨l.2,by simpa using atRow⟩
  intro p hp q hq
  exact (walk_reverse (toRow p hp)).trans (toRow q hq)

theorem block_connected {f : CNF Nat} {b : Names} (used : b ∈ catalogue (query f)) :
    Component.Connected (localRows f b) b :=
  scoped_block_connected (fun _ seen => seen) used

def pieces (q : Trim.Query) : CNF Nat :=
  (discover q).flatMap (fun b => Component.project (localRows q.1 b) b)

def compile (f : CNF Nat) : CNF Nat :=
  let q := query f
  Trim.header q ++ pieces q

def compileWith (q : Trim.Query) : CNF Nat := Trim.header q ++ pieces q

private theorem eval_pieces (q : Trim.Query) (a : Nat → Bool) :
    (pieces q).eval a = true ↔
      ∀ b ∈ discover q, (Component.project (localRows q.1 b) b).eval a = true := by
  simp only [pieces,CNF.eval_eq_true_iff,List.mem_flatMap]
  exact ⟨fun checked b hb r hr => checked r ⟨b,hb,hr⟩,
    fun checked r ⟨b,hb,hr⟩ => checked b hb r hr⟩

private theorem project_nil (p : Predicate) (a : Assignment) : Cofactor.project p [] a = p a := by
  apply Bool.eq_iff_iff.mpr
  rw [project_exact]
  constructor
  · rintro ⟨b,agrees,yes⟩
    exact (funext fun v => agrees v List.not_mem_nil) ▸ yes
  · exact fun yes => ⟨a,fun _ _ => rfl,yes⟩

theorem compile_with_exact {q : Trim.Query} (scope : q.2 ⊆ inside q.1) (a : Nat → Bool) :
    (compileWith q).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ q.2,b v = a v) ∧ q.1.eval b = true := by
  have independent := Blocks.plan_private (catalogue_ready q)
  have meaning := Blocks.plan_project (fuel q) q a
  rw [project_components independent] at meaning
  have projectEval : (compileWith q).eval a = true ↔ ((Blocks.plan (fuel q) q).all (fun p => Cofactor.project p.1 p.2 a)) = true := by
    change (Trim.header q ++ pieces q).eval a = true ↔ _
    rw [CNF.eval_append,Bool.and_eq_true,eval_pieces]
    simp only [Blocks.plan,List.all_eq_true,List.forall_mem_cons,List.forall_mem_map,Blocks.piece]
    apply and_congr
    · rw [project_nil]
    · constructor
      · intro left b hb
        have known : b ∈ catalogue q := hb
        rw [project_exact]
        exact (Component.project_exact (scoped_block_owners scope known) (scoped_block_connected scope known) a).mp
          (left b (discover_mem.mpr known))
      · intro right b hb
        have known := discover_mem.mp hb
        apply (Component.project_exact (scoped_block_owners scope known) (scoped_block_connected scope known) a).mpr
        exact (Cofactor.project_exact (localRows q.1 b).eval b a).mp (right b known)
  rw [meaning] at projectEval
  exact projectEval.trans (Cofactor.project_exact q.1.eval q.2 a)

theorem compile_exact (f : CNF Nat) (a : Nat → Bool) :
    (compile f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ inside f,b v = a v) ∧ f.eval b = true :=
  compile_with_exact (q := query f) (fun _ seen => seen) a

theorem compile_sat (f : CNF Nat) : (compile f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (compile_exact f a).mp h
    exact ⟨b,yes⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(compile_exact f a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

theorem compile_with_exterior {q : Trim.Query} {r : Row} (hr : r ∈ compileWith q)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ∉ q.2 := by
  rcases List.mem_append.mp hr with header | attached
  · exact (mem_outside.mp header).2 l hl
  · obtain ⟨b,used,inProj⟩ := List.mem_flatMap.mp attached
    have off := Component.project_exterior inProj hl
    unfold Component.project at inProj
    split at inProj
    · exact (List.not_mem_nil inProj).elim
    · have same := List.mem_singleton.mp inProj
      subst r
      obtain ⟨r,localRow,inRow⟩ := List.mem_flatten.mp ((List.mem_filter.mp (List.mem_dedup.mp hl)).1)
      exact fun hit => off (catalogue_closed (discover_mem.mp used) r localRow l inRow hit)

theorem compile_exterior {f : CNF Nat} {r : Row} (hr : r ∈ compile f)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ∉ inside f :=
  compile_with_exterior (q := query f) hr hl

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
