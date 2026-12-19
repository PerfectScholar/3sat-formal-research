import ResidualBinaryTorsoScopedFlipsSingleScope

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Guards

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open TwoTerminal (touches touches_iff localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover discover_mem seed_hit seed_catalogued block_walk hop atSeed)

def screen (p : Pins) (different : Bool) : CNF Nat :=
  [[(p.1,true),(p.2,different)],[(p.1,false),(p.2,!different)]]

def attach (q : Query) (different : Bool) : Query := (q.1 ++ screen q.2 different,q.2)

theorem screen_exact (p : Pins) (different : Bool) (a : Nat → Bool) :
    (screen p different).eval a = true ↔ (a p.1 ^^ a p.2) = different := by
  cases different <;> cases x : a p.1 <;> cases y : a p.2 <;>
    simp [screen,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y]

theorem screen_assignment {p : Pins} (sep : p.1 ≠ p.2) (different : Bool) (b : Bits) :
    (screen p different).eval (assignment p b) = true ↔ (b.1 ^^ b.2) = different := by
  rw [screen_exact]
  simp [assignment,Ne.symm sep]

theorem attach_admits (q : Query) (different : Bool) (b : Bits) :
    admits (attach q different) b ↔ admits q b ∧ (b.1 ^^ b.2) = different := by
  constructor
  · rintro ⟨a,h,x,y⟩
    have both := Bool.and_eq_true_iff.mp (by simpa only [attach,CNF.eval_append] using h :
      (q.1.eval a && (screen q.2 different).eval a) = true)
    change a q.2.1 = b.1 at x
    change a q.2.2 = b.2 at y
    exact ⟨⟨a,both.1,x,y⟩,by simpa only [x,y] using (screen_exact ..).mp both.2⟩
  · rintro ⟨⟨a,good,x,y⟩,ok⟩
    exact ⟨a,by simp only [attach,CNF.eval_append,Bool.and_eq_true]; exact
      ⟨good,(screen_exact ..).mpr (by simpa only [x,y] using ok)⟩,x,y⟩

theorem attach_sat (q : Query) (different : Bool) :
    (attach q different).1.Satisfiable ↔ ∃ b : Bits, (b.1 ^^ b.2) = different ∧ admits q b := by
  constructor
  · rintro ⟨a,good⟩
    let b : Bits := (a q.2.1,a q.2.2)
    have hit := (attach_admits q different b).mp ⟨a,good,rfl,rfl⟩
    exact ⟨b,hit.2,hit.1⟩
  · rintro ⟨b,ok,adm⟩
    obtain ⟨a,good,_,_⟩ := (attach_admits q different b).mpr ⟨adm,ok⟩
    exact ⟨a,good⟩

theorem screen_scope {p : Pins} {different : Bool} {r : Clause Nat} (hr : r ∈ screen p different)
    {l : Literal Nat} (hl : l ∈ r) : l.1 = p.1 ∨ l.1 = p.2 := by
  simp only [screen,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl <;> simp

private theorem misses {p : Pins} {different : Bool} {s : List Nat}
    (off₁ : p.1 ∉ s) (off₂ : p.2 ∉ s) {r : Clause Nat} (hr : r ∈ screen p different) : touches s r = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,hl,inS⟩ := (touches_iff s r).mp hit
  rcases screen_scope hr hl with h | h
  · exact off₁ (h ▸ inS)
  · exact off₂ (h ▸ inS)

theorem hidden_same (q : Query) (different : Bool) (v : Nat) :
    v ∈ (hidden (attach q different)).2 ↔ v ∈ (hidden q).2 := by
  rw [hidden_exact,hidden_exact]
  change (v ∈ (q.1 ++ screen q.2 different).distinctVars ∧ v ≠ q.2.1 ∧ v ≠ q.2.2) ↔ _
  simp only [CNF.mem_distinctVars,CNF.vars_append,List.mem_append]
  constructor
  · rintro ⟨hit,x,y⟩
    rcases hit with base | other
    · exact ⟨base,x,y⟩
    · obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp other
      exact ((screen_scope hr hs).elim x y).elim
  · exact fun ⟨live,x,y⟩ => ⟨.inl live,x,y⟩

theorem active_same (q : Query) (different : Bool) (v : Nat) :
    v ∈ Blocks.active (hidden (attach q different)) ↔ v ∈ Blocks.active (hidden q) := by
  have both (r : Query) : v ∈ Blocks.active (hidden r) ↔ v ∈ (hidden r).2 := by
    exact ⟨fun h => (Blocks.mem_active.mp h).2,fun h => Blocks.mem_active.mpr ⟨((hidden_exact ..).mp h).1,h⟩⟩
  exact (both _).trans ((hidden_same q different v).trans (both _).symm)

theorem hop_same (q : Query) (different : Bool) (v w : Nat) :
    hop (hidden (attach q different)) v w ↔ hop (hidden q) v w := by
  change (w ∈ Blocks.active (hidden (attach q different)) ∧
    ∃ r ∈ q.1 ++ screen q.2 different, (∃ bit : Bool,(v,bit) ∈ r) ∧ (∃ bit : Bool,(w,bit) ∈ r)) ↔ _
  rw [active_same]
  constructor
  · rintro ⟨active,r,hr,here,⟨bit,hit⟩⟩
    rcases List.mem_append.mp hr with base | guard
    · exact ⟨active,r,base,here,⟨bit,hit⟩⟩
    · have off := (hidden_exact q w).mp (Blocks.mem_active.mp active).2
      exact ((screen_scope guard hit).elim off.2.1 off.2.2).elim
  · rintro ⟨active,r,hr,x,y⟩
    exact ⟨active,r,List.mem_append_left _ hr,x,y⟩

private theorem hop_subset {q : Trim.Query} {s : List Nat} (closed : Blocks.Closed q s)
    {x y : Nat} (walk : Relation.ReflTransGen (hop q) x y) (start : x ∈ s) : y ∈ s := by
  induction walk with
  | refl => exact start
  | @tail v _ _ next seen =>
    obtain ⟨live,r,hr,⟨u,hu⟩,⟨b,hb⟩⟩ := next
    exact closed r (mem_local.mpr ⟨hr,(v,u),hu,seen⟩) (_,b) hb (Blocks.mem_active.mp live).2

theorem corresponding_at_seed (q : Query) (different : Bool) (root : Nat)
    (h : root ∈ Blocks.active (hidden q)) (v : Nat) :
    v ∈ atSeed (hidden (attach q different)) root ↔ v ∈ atSeed (hidden q) root := by
  have h' := (active_same q different root).mpr h
  constructor
  · intro seen
    have walk := block_walk h' rfl seen
    exact hop_subset (TwoTerminal.SignedIncidence.Components.catalogue_closed (seed_catalogued h))
      (Relation.ReflTransGen.mono (fun x y h => (hop_same q different x y).mp h) root v walk) (seed_hit h)
  · intro seen
    have walk := block_walk h rfl seen
    exact hop_subset (TwoTerminal.SignedIncidence.Components.catalogue_closed (seed_catalogued h'))
      (Relation.ReflTransGen.mono (fun x y h => (hop_same q different x y).mpr h) root v walk) (seed_hit h')

theorem regions_same (q : Query) (different : Bool) (s : List Nat) :
    (∃ t ∈ regions (attach q different), ∀ v, v ∈ t ↔ v ∈ s) ↔
      ∃ t ∈ regions q, ∀ v, v ∈ t ↔ v ∈ s := by
  constructor
  · rintro ⟨t,ht,same⟩
    obtain ⟨root,h,rfl⟩ := Blocks.block_cases (discover_mem.mp ht)
    have live := (active_same q different root).mp h
    exact ⟨atSeed (hidden q) root,discover_mem.mpr (seed_catalogued live),
      fun v => (corresponding_at_seed q different root live v).symm.trans (same v)⟩
  · rintro ⟨t,ht,same⟩
    obtain ⟨root,h,rfl⟩ := Blocks.block_cases (discover_mem.mp ht)
    exact ⟨atSeed (hidden (attach q different)) root,
      discover_mem.mpr (seed_catalogued ((active_same q different root).mpr h)),
      fun v => (corresponding_at_seed q different root h v).trans (same v)⟩

private theorem regions_off {q : Query} {s : List Nat} (h : s ∈ regions q) : q.2.1 ∉ s ∧ q.2.2 ∉ s := by
  refine ⟨fun hit => ?_,fun hit => ?_⟩
  · exact ((hidden_exact ..).mp (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp h) hit)).2).2.1 rfl
  · exact ((hidden_exact ..).mp (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp h) hit)).2).2.2 rfl

private theorem touches_same {s t : List Nat} (same : ∀ v, v ∈ s ↔ v ∈ t) (r : Clause Nat) :
    touches s r = touches t r := by
  apply Bool.eq_iff_iff.mpr
  simp only [touches_iff]
  exact ⟨fun ⟨l,h,seen⟩ => ⟨l,h,(same _).mp seen⟩,fun ⟨l,h,seen⟩ => ⟨l,h,(same _).mpr seen⟩⟩

theorem arm_same (q : Query) (different : Bool) {s t : List Nat} (hs : s ∈ regions (attach q different))
    (same : ∀ v, v ∈ s ↔ v ∈ t) : localRows (attach q different).1 s = localRows q.1 t := by
  have off := regions_off hs
  have empty : (screen q.2 different).filter (touches s) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [misses off.1 off.2 hr])
  simp only [attach,localRows,List.filter_append,empty,List.append_nil]
  exact List.filter_congr fun r _ => touches_same same r

theorem arms_same (q : Query) (different : Bool) (f : CNF Nat) :
    f ∈ arms (attach q different) ↔ f ∈ arms q := by
  constructor
  · rintro found
    obtain ⟨s,used,rfl⟩ := List.mem_map.mp found
    obtain ⟨t,old,same⟩ := (regions_same q different s).mp ⟨s,used,fun _ => Iff.rfl⟩
    exact List.mem_map.mpr ⟨t,old,(arm_same q different used (fun v => (same v).symm)).symm⟩
  · rintro found
    obtain ⟨t,used,rfl⟩ := List.mem_map.mp found
    obtain ⟨s,fresh,same⟩ := (regions_same q different t).mpr ⟨t,used,fun _ => Iff.rfl⟩
    exact List.mem_map.mpr ⟨s,fresh,arm_same q different fresh same⟩

theorem guard_exact (q : Query) (different : Bool) : guard (attach q different) = guard q ++ screen q.2 different := by
  change (q.1 ++ screen q.2 different).filter (fun r => !touches (hidden (attach q different)).2 r) =
    q.1.filter (fun r => !touches (hidden q).2 r) ++ screen q.2 different
  rw [List.filter_append]
  refine congrArg₂ List.append (List.filter_congr fun r _ => congrArg (!·) (touches_same (hidden_same q different) r)) ?_
  apply List.filter_eq_self.mpr
  intro r hr
  have x : q.2.1 ∉ (hidden (attach q different)).2 := fun h => ((hidden_exact ..).mp h).2.1 rfl
  have y : q.2.2 ∉ (hidden (attach q different)).2 := fun h => ((hidden_exact ..).mp h).2.2 rfl
  simp [misses x y hr]

theorem rejected_before_queries {q : Query} (sep : q.2.1 ≠ q.2.2) (different : Bool) (b : Bits)
    (rejected : (b.1 ^^ b.2) ≠ different) : valueAt b (Early.inspect (attach q different)) = some false := by
  rw [Early.inspect,Early.finish,Early.fold_exact]
  have no : (screen q.2 different).eval (assignment q.2 b) = false :=
    Bool.eq_false_iff.mpr fun h => rejected ((screen_assignment sep different b).mp h)
  change (if (guard (attach q different)).eval (assignment q.2 b) then _ else _) = _
  rw [guard_exact,CNF.eval_append,no]
  simp

end CanonicalResidual.BinaryTorsoPath.TwoCut.Guards
