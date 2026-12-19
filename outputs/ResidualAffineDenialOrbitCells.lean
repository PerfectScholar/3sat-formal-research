import ResidualAffineDenialOrbitAlignedNative
import ResidualGuardedParityDelayedSyndromeParallel

/-! Compile overlapping presentations of parallel denials to only the occupied
cells of a relative affine quotient. The full quotient is used in proofs only. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (enumList mem_enumList length_enumList nodup_enum)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials SAT)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

set_option maxRecDepth 16500
set_option maxHeartbeats 4200000

abbrev Word := List Bool
abbrev Table := Equations × List Word

def signature (key : Equations) (a : Assignment) : Word := key.map (reading a)

def addWord (x y : Word) : Word := List.zipWith (· + ·) x y

theorem signature_shift (key : Equations) (a h : Assignment) :
    signature key (moved a h) = addWord (signature key a) (signature key h) := by
  induction key with
  | nil => rfl
  | cons e es ih =>
    simp only [signature,List.map_cons,addWord,List.zipWith_cons_cons] at ih ⊢
    rw [reading_add,ih]

theorem signature_length (key : Equations) (a : Assignment) :
    (signature key a).length = key.length := List.length_map _

private theorem signature_congr {key : Equations} {a b : Assignment}
    (same : ∀ e ∈ key, reading a e = reading b e) : signature key a = signature key b :=
  List.map_congr_left same

private theorem same_read {key : Equations} {a b : Assignment} (same : signature key a = signature key b)
    {e : Eqn} (used : e ∈ key) : reading a e = reading b e := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
  have bit := congrArg (fun w : Word => w[i]?) same
  simpa only [signature,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] using bit

private theorem zero_signature {key : Equations} {h : Assignment} (zero : (zeroRows key).Holds h)
    (a : Assignment) : signature key (moved a h) = signature key a := by
  apply signature_congr
  intro e he
  rw [reading_add,(zeroRows_exact ..).mp zero e he]
  exact add_zero _

private theorem equal_signature {key : Equations} {a b : Assignment} :
    signature key a = signature key b ↔ (zeroRows key).Holds (moved a b) := by
  rw [zeroRows_exact]
  constructor
  · intro same e he
    rw [reading_add,same_read same he]
    cases reading b e <;> rfl
  · intro all
    apply signature_congr
    intro e he
    have zero := all e he
    rw [reading_add] at zero
    exact (by decide : ∀ x y : Bool, x+y = false → x = y) _ _ zero

/-- The basis fold adds a row only when a direction can change its bit
while keeping all previous bits. Thus every resulting word is realized. -/
theorem selected_surjective {base : Equations} (live : XORSAT.Satisfiable base)
    (rows : Equations) :
    ∀ word : Word, word.length = (AffineRelativeBasis.select (zeroRows base) (zeroRows rows)).length →
      ∃ a : Assignment, base.Holds a ∧
        signature (AffineRelativeBasis.select (zeroRows base) (zeroRows rows)) a = word := by
  let full (es : Equations) : Prop := ∀ w : Word, w.length = es.length →
    ∃ a : Assignment, base.Holds a ∧ signature es a = w
  have step (kept : Equations) (zeroKept : ∀ r ∈ kept,r.rhs = false) (prev : full kept)
      (e : Eqn) (zero : e.rhs = false) :
      full (AffineRelativeBasis.step (zeroRows base) kept e) := by
    unfold AffineRelativeBasis.step
    split
    · exact prev
    · rename_i dependent
      have delta : XORSAT.Satisfiable (AffineWidthTwo.negate e :: kept ++ zeroRows base) := by
        apply (XORSAT.solve_eq_true_iff _).mp
        change XORSAT.solve (AffineWidthTwo.negate e :: (kept ++ zeroRows base)) = true
        exact by
          unfold AffineWidthTwo.implies at dependent
          cases s : XORSAT.solve (AffineWidthTwo.negate e :: (kept ++ zeroRows base)) with
          | false => exact (dependent (by rw [s]; rfl)).elim
          | true => rfl
      obtain ⟨h,hHolds⟩ := delta
      have kernel : (zeroRows base).Holds h := by
        intro r hr
        exact hHolds r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
      have activated : reading h e = true := by
        have set : reading h e = !e.rhs := hHolds _ List.mem_cons_self
        simpa only [zero,Bool.not_false] using set
      have frame {w : Word} (shape : w.length = kept.length) :
          ∃ a, base.Holds a ∧ signature kept a = w := prev w shape
      intro w width
      cases w with
      | nil => simp at width
      | cons b w =>
        obtain ⟨a,baseH,code⟩ := frame (Nat.succ.inj width)
        by_cases right : reading a e = b
        · refine ⟨a,baseH,?_⟩
          change reading a e :: signature kept a = b::w
          rw [right,code]
        · have turn : reading (moved a h) e = b := by
            rw [reading_add,activated]
            exact (by decide : ∀ x y : Bool, x ≠ y → x+true = y) _ _ right
          have quiet : (zeroRows kept).Holds h := by
            apply (zeroRows_exact ..).mpr
            intro r hr
            have inBoard := hHolds r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
            change reading h r = r.rhs at inBoard
            exact inBoard.trans (zeroKept r hr)
          refine ⟨moved a h,(zeroRows_preserve kernel a).mpr baseH,?_⟩
          change reading (moved a h) e :: signature kept (moved a h) = b::w
          rw [turn,zero_signature quiet,code]
  have loop (todo kept : Equations) (all0 : ∀ e ∈ todo,e.rhs = false)
      (kept0 : ∀ e ∈ kept,e.rhs = false) (prev : full kept) :
      full (todo.foldl (AffineRelativeBasis.step (zeroRows base)) kept) := by
    induction todo generalizing kept with
    | nil => exact prev
    | cons e es ih =>
      have zero := all0 e List.mem_cons_self
      have next0 : ∀ r ∈ AffineRelativeBasis.step (zeroRows base) kept e,r.rhs = false := by
        unfold AffineRelativeBasis.step
        split
        · exact kept0
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | tail
          · exact zero
          · exact kept0 r tail
      exact ih _ (fun r hr => all0 r (List.mem_cons_of_mem _ hr)) next0 (step kept kept0 prev e zero)
  have start : full [] := by
    intro w size
    have empty : w = [] := List.length_eq_zero_iff.mp size
    obtain ⟨a,fit⟩ := live
    exact ⟨a,fit,empty.symm⟩
  apply loop _ [] _ (by simp) start
  intro e he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  rfl

def liveDenials (q : Query) : Denials := q.2.filter fun d => XORSAT.solve (q.1 ++ d)

theorem live_mem {q : Query} {d : Equations} :
    d ∈ liveDenials q ↔ d ∈ q.2 ∧ XORSAT.Satisfiable (q.1 ++ d) := by
  simp [liveDenials,List.mem_filter,XORSAT.solve_eq_true_iff]

def chart (base : Equations) (ds : Denials) : Equations :=
  AffineRelativeBasis.select (zeroRows base) (zeroRows (ds.headD []))

def detects (base key : Equations) (ds : Denials) : Bool :=
  ds.all fun d => Parallels.parallel (base ++ key) (base ++ d)

def wordOf (key region : Equations) : Word := key.map (Parallels.rightRhs region)

def occupied (base key : Equations) (ds : Denials) : List Word :=
  (ds.map fun d => wordOf key (base ++ d)).dedup

def assemble (base : Equations) (ds : Denials) : Option Table :=
  let key := chart base ds
  if detects base key ds then some (key,occupied base key ds) else none

def compile (q : Query) : Option Table := assemble q.1 (liveDenials q)

theorem shape {q : Query} {key : Equations} {table : List Word}
    (done : compile q = some (key,table)) :
    key = chart q.1 (liveDenials q) ∧ detects q.1 key (liveDenials q) = true ∧
      table = occupied q.1 key (liveDenials q) := by
  unfold compile assemble at done
  dsimp only at done
  split at done
  · rename_i yes
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact ⟨rfl,yes,rfl⟩
  · contradiction

private theorem reframed_word {base key d : Equations}
    (same : Parallels.parallel (base ++ key) (base ++ d) = true)
    (b : Assignment) (bH : (base ++ d).Holds b) :
    signature key b = wordOf key (base ++ d) := by
  have models := (Parallels.reframe_exact (Parallels.parallel_exact .. |>.mp same) ⟨b,bH⟩ b).mpr bH
  apply List.map_congr_left
  intro e he
  have readout := models ⟨e.vars,Parallels.rightRhs (base ++ d) e⟩
    (List.mem_map.mpr ⟨e,List.mem_append_right _ he,rfl⟩)
  exact readout

private theorem cell_exact {base key d : Equations}
    (same : Parallels.parallel (base ++ key) (base ++ d) = true)
    (live : XORSAT.Satisfiable (base ++ d)) {a : Assignment} (baseA : base.Holds a) :
    d.Holds a ↔ signature key a = wordOf key (base ++ d) := by
  obtain ⟨b,bH⟩ := live
  rw [← reframed_word same b bH,equal_signature]
  have baseB := ((holds_append ..).mp bH).1
  have zeroBase : (zeroRows base).Holds (moved a b) := (Parallels.translated base b a baseB).mp baseA
  have sameKernel := (Parallels.parallel_exact ..).mp same (moved a b)
  have append (u v : Equations) :
      (Parallels.directions (u ++ v)).Holds (moved a b) ↔
        (zeroRows u).Holds (moved a b) ∧ (zeroRows v).Holds (moved a b) := by
    unfold Parallels.directions
    rw [List.map_append,holds_append]
    rfl
  rw [append,append] at sameKernel
  have related : (zeroRows key).Holds (moved a b) ↔ (zeroRows d).Holds (moved a b) :=
    ⟨fun on => (sameKernel.mp ⟨zeroBase,on⟩).2,fun on => (sameKernel.mpr ⟨zeroBase,on⟩).2⟩
  exact ((Parallels.translated d b a ((holds_append ..).mp bH).2)).trans related.symm

theorem compile_models {q : Query} {key : Equations} {table : List Word}
    (done : compile q = some (key,table)) {a : Assignment} (baseA : q.1.Holds a) :
    signature key a ∈ table ↔ ∃ d ∈ q.2, d.Holds a := by
  obtain ⟨_,ok,rfl⟩ := shape done
  simp only [occupied,List.mem_dedup]
  constructor
  · intro used
    obtain ⟨d,hd,code⟩ := List.mem_map.mp used
    obtain ⟨input,yes⟩ := live_mem.mp hd
    exact ⟨d,input,(cell_exact (List.all_eq_true.mp ok d hd) yes baseA).mpr code.symm⟩
  · rintro ⟨d,hd,model⟩
    have yes : XORSAT.Satisfiable (q.1 ++ d) := ⟨a,(holds_append ..).mpr ⟨baseA,model⟩⟩
    have current := live_mem.mpr ⟨hd,yes⟩
    exact List.mem_map.mpr ⟨d,current,((cell_exact (List.all_eq_true.mp ok d current) yes baseA).mp model).symm⟩

theorem compile_sparse {q : Query} {key : Equations} {table : List Word}
    (done : compile q = some (key,table)) : table.Nodup ∧ table.length ≤ q.2.length ∧
      ∀ w ∈ table, w.length = key.length := by
  obtain ⟨_,_,rfl⟩ := shape done
  refine ⟨List.nodup_dedup _,?_,?_⟩
  · have less := (List.dedup_sublist ((liveDenials q).map fun d => wordOf key (q.1 ++ d))).length_le
    rw [List.length_map] at less
    exact less.trans (List.length_filter_le ..)
  · intro w used
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact List.length_map _

theorem compile_surjective {q : Query} {key : Equations} {table : List Word}
    (done : compile q = some (key,table)) (live : XORSAT.Satisfiable q.1) {w : Word}
    (width : w.length = key.length) : ∃ a, q.1.Holds a ∧ signature key a = w := by
  obtain ⟨rfl,_,_⟩ := shape done
  exact selected_surjective live _ w width

theorem table_test {q : Query} {key : Equations} {table : List Word}
    (done : compile q = some (key,table)) (live : XORSAT.Satisfiable q.1) :
    table.length < 2^key.length ↔ SAT q := by
  classical
  obtain ⟨unique,_,sizes⟩ := compile_sparse done
  let allCodes := (enumList key.length).toFinset
  have ndup : (enumList key.length).Nodup := (nodup_enum key.length).map List.ofFn_injective
  have card : allCodes.card = 2^key.length := by
    rw [show allCodes = (enumList key.length).toFinset from rfl,List.toFinset_card_of_nodup ndup,length_enumList]
  have blocked : table.toFinset ⊆ allCodes := by
    intro w hw
    exact List.mem_toFinset.mpr (mem_enumList.mpr (sizes w (List.mem_toFinset.mp hw)))
  have tableSize : table.toFinset.card = table.length := List.toFinset_card_of_nodup unique
  constructor
  · intro short
    have strict : table.toFinset ⊂ allCodes := Finset.ssubset_iff_subset_ne.mpr
      ⟨blocked,fun equal => by rw [← tableSize,← card, equal] at short; exact (Nat.lt_irrefl _) short⟩
    obtain ⟨w,wIn,free⟩ := Finset.exists_of_ssubset strict
    obtain ⟨a,baseA,code⟩ := compile_surjective done live (mem_enumList.mp (List.mem_toFinset.mp wIn))
    refine ⟨a,baseA,fun d hd all => free ?_⟩
    exact List.mem_toFinset.mpr (code ▸ ((compile_models done baseA).mpr ⟨d,hd,all⟩))
  · rintro ⟨a,baseA,uncovered⟩
    have wIn : signature key a ∈ allCodes :=
      List.mem_toFinset.mpr (mem_enumList.mpr (signature_length key a))
    have absent : signature key a ∉ table.toFinset := by
      intro hit
      obtain ⟨d,hd,fits⟩ := (compile_models done baseA).mp (List.mem_toFinset.mp hit)
      exact uncovered d hd fits
    have proper : table.toFinset ⊂ allCodes :=
      Finset.ssubset_iff_subset_ne.mpr ⟨blocked,fun h => absent (h.symm ▸ wIn)⟩
    have short := Finset.card_lt_card proper
    simpa only [tableSize,card] using short

def decision (t : Table) : Bool := decide (t.2.length < 2^t.1.length)

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then (compile q).map decision else some false

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q := by
  unfold run at hit
  split at hit
  · rename_i base
    obtain ⟨⟨key,table⟩,data,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (decide_eq_true_iff ..).trans (table_test data ((XORSAT.solve_eq_true_iff _).mp base))
  · rename_i fail
    have no : ¬ SAT q := fun ⟨a,base,_⟩ => fail ((XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩)
    have same := Option.some.inj hit
    subst b
    simp [no]

def clean (t : Table) (h : Assignment) : Bool :=
  let change := signature t.1 h
  !(t.2.any fun w => t.2.contains (addWord w change))

theorem clean_exact {q : Query} {key : Equations} {table : List Word} {h : Assignment}
    (done : compile q = some (key,table)) (live : XORSAT.Satisfiable q.1) (quiet : (zeroRows q.1).Holds h) :
    clean (key,table) h = true ↔ ∀ a, q.1.Holds a →
      ¬ ((∃ d ∈ q.2,d.Holds a) ∧ (∃ e ∈ q.2,e.Holds (moved a h))) := by
  have movedBase (a : Assignment) (yes : q.1.Holds a) := (zeroRows_preserve quiet a).mpr yes
  simp only [clean,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  constructor
  · rintro free a ba ⟨left,right⟩
    apply free
    refine ⟨signature key a,(compile_models done ba).mpr left,List.contains_iff_mem.mpr ?_⟩
    rw [← signature_shift]
    exact (compile_models done (movedBase a ba)).mpr right
  · rintro safe ⟨w,hw,translated⟩
    obtain ⟨a,ba,rfl⟩ := compile_surjective done live ((compile_sparse done).2.2 w hw)
    apply safe a ba
    refine ⟨(compile_models done ba).mp hw,(compile_models done (movedBase a ba)).mp ?_⟩
    rw [signature_shift]
    exact List.contains_iff_mem.mp translated

def chooseSide (t : Table) (a : Assignment) : Bool :=
  t.2.contains (signature t.1 a)

def liftModel (t : Table) (h a : Assignment) : Assignment :=
  if chooseSide t a then moved a h else a

theorem liftModel_exact {q : Query} {key : Equations} {table : List Word} {a h : Assignment}
    (done : compile q = some (key,table)) (quiet : (zeroRows q.1).Holds h)
    (safe : clean (key,table) h = true) (baseA : q.1.Holds a) :
    AffineCoverClosure.Holds q (liftModel (key,table) h a) := by
  unfold liftModel
  cases side : chooseSide (key,table) a with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨baseA,fun d hd bad => ?_⟩
    have code : chooseSide (key,table) a = true :=
      List.contains_iff_mem.mpr ((compile_models done baseA).mpr ⟨d,hd,bad⟩)
    exact Bool.false_ne_true (side.symm.trans code)
  | true =>
    simp only [ite_true]
    have hit : ∃ d ∈ q.2,d.Holds a :=
      (compile_models done baseA).mp (List.contains_iff_mem.mp side)
    have safeBoth := (clean_exact done ⟨a,baseA⟩ quiet).mp safe a baseA
    refine ⟨(zeroRows_preserve quiet a).mpr baseA,fun d hd bad => ?_⟩
    exact safeBoth ⟨hit,⟨d,hd,bad⟩⟩

#print axioms selected_surjective
#print axioms compile_models
#print axioms compile_sparse
#print axioms compile_surjective
#print axioms table_test
#print axioms run_exact
#print axioms clean_exact
#print axioms liftModel_exact

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells
