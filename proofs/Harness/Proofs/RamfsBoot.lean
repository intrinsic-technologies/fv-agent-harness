import Harness.Proofs.RamfsFrames

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

namespace BootFS
variable {m m' : Ram} {lo hi d : Nat} {len : Word}

def ClearABI (r : KernelRun) (root : Word) :=
  ∀ (l : Nat) (ret sp : Word) (i : Slot), Reached r l root 0x206ef0 →
    reg (stage r l) 4 = sp → Contains (r.state l).cpu.external sp ret →
    ret.toNat < 2^32 → reg (stage r l) 7 = node i → reg (stage r l) 6 = 0 →
    reg (stage r l) 2 = 8296 → Direct.Mapped r l root → Tables (r.state l).cpu.external →
    Cell (r.state l).cpu.external (sp-8) →
    ∃ u, SyscallResult r l u root ret sp (node i) (callMask sp (RangeMask (node i) 8296)) ∧
      ∀ (a : Word) (n : Nat), (n = 32 ∨ n = 64) → (node i).toNat ≤ a.toNat → a.toNat + n/8 ≤ (node i).toNat + 8296 →
        memLoad (r.state u).cpu.external a n = 0

def Cold (m : Ram) : Prop :=
  (∀ i : Slot, 0 < i.val → ident m i = 0) ∧
  (∀ i : Slot, 4 ≤ i.val → field m i 24 = 0 ∧ ∀ j < 2048, block m i j = 0) ∧
  (∀ i < 2^24, bitSet m i = false)

def Literals (m : Ram) := ∀ x : Word, 0x20c000 ≤ x.toNat → x.toNat < 0x20c100 → (m[x]?).isSome

theorem literal (s : Segment r k l root P v) (lit : Literals (r.state k).cpu.external)
    (a : Word) (lo : 0x20c000 ≤ a.toNat) (hi : a.toNat < 0x20c100) : Readable v a 1 := by
  refine areaRead ⟨⟨by omega,by unfold ceiling; omega,?_⟩,by omega⟩ rfl
  intro j hj
  rw [show j = 0 by omega,show a + BitVec.ofNat 64 0 = a by simp]
  have hp : Protected a := .inl (by omega)
  rw [←s.model.mem _ hp]
  exact s.flow.live _ hp (lit _ lo hi)

structure Outside (m m' : Ram) (start stop : Nat) : Prop where
  frame : ∀ a : Word, a.toNat < 0x1600000 → a.toNat < start ∨ stop ≤ a.toNat → m'[a]? = m[a]?

theorem Outside.load (f : Outside m m' lo hi) (a : Word) (n : Nat)
    (bd : a.toNat+n/8 ≤ 0x1600000) (away : a.toNat+n/8 ≤ lo ∨ hi ≤ a.toNat) :
    memLoad m' a n = memLoad m a n := by
  apply memLoad_eq_of_bytes
  intro j hj
  have := Pipes.small_add (a := a) (i := j) (by omega)
  exact f.frame _ (by omega) (by omega)

theorem Outside.store {n : Nat} {x : BitVec n} (f : Outside m m' lo hi)
    (left : lo ≤ a.toNat) (right : a.toNat+n/8 ≤ hi) (bd : hi ≤ 0x1600000) :
    Outside m (memStore m' a x) lo hi := by
  constructor
  intro y h off
  rw [memStore_getElem?_of_ne _ _ _ _ (by
    intro i h e
    have a' := Pipes.small_add (a := a) (i := i) (by omega)
    rw [e] at a'; omega)]
  exact f.frame y h off

theorem Outside.refl (m : Ram) (a b : Nat) : Outside m m a b := ⟨fun _ _ _ => rfl⟩

theorem tablesAt (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp) :
    Tables (r.state l).cpu.external := fun x a b => s.flow.live _ (.inl (by omega)) (room.tables x a b)

def initData (m : Ram) (i : Slot) (mode uid parent : U32) : Prop :=
  ident m i = num (i.val+1) ∧ field m i 16 = mode ∧ field m i 20 = uid ∧
  field m i 24 = parent ∧ field m i 28 = 1 ∧ field m i 32 = 0

theorem lowPart (m : Ram) (a : Word) (x : Word) :
    memLoad (memStore m a x) a 32 = x.extractLsb' 0 32 := by
  have h := Refine.extractLsb'_memLoad (memStore m a x) a (n := 64) 0 32
    (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (0/8) = a from BitVec.add_zero _,memLoad_memStore _ _ (by decide) (by decide)] at h
  exact h.symm

theorem highPart (m : Ram) (a : Word) (x : Word) :
    memLoad (memStore m a x) (a+4) 32 = x.extractLsb' 32 32 := by
  have h := Refine.extractLsb'_memLoad (memStore m a x) a (n := 64) 32 32
    (by decide) (by decide) (by decide)
  rw [memLoad_memStore _ _ (by decide) (by decide)] at h
  exact h.symm

theorem clearCall (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (abi : ClearABI r root) (i : Slot) (t : Word) (low : t.toNat < 2^32)
    (s : Path r k l root sp noneMask v) (pc : v.pc = 0x206ef0) (ptr : v.g 4 = down sp 80)
    (rt : memLoad v.ram (down sp 80) 64 = t) (arg : v.g 7 = node i) (zero : v.g 6 = 0)
    (size : v.g 2 = 8296) :
    ∃ u, Path r k u root sp noneMask (Code.initial r u t) ∧
      reg (stage r u) 4 = down sp 72 ∧
      (∀ j, callee j → j ≠ 4 → reg (stage r u) j = v.g j) ∧
      (∀ (a : Word) (n : Nat), (n = 32 ∨ n = 64) → (node i).toNat ≤ a.toNat → a.toNat + n/8 ≤ (node i).toNat + 8296 →
        memLoad (r.state u).cpu.external a n = 0) ∧
      (∀ a : Word, 0x20d000 ≤ a.toNat → a.toNat < 0x629980 →
        a.toNat < (node i).toNat ∨ (node i).toNat+8296 ≤ a.toNat →
        (r.state u).cpu.external[a]? = v.ram[a]?) ∧
      (∀ d ≤ 64, memLoad (r.state u).cpu.external (down sp d) 64 =
        memLoad v.ram (down sp d) 64) := by
  have _ := o.booted
  obtain ⟨u,res,clear⟩ := abi l t (down sp 80) i (s.dest pc) (s.seen _ _ ptr)
    (s.callCell room 80 (by decide) rt) low (s.seen _ _ arg) (s.seen _ _ zero)
    (s.seen _ _ size) s.map (tablesAt s room) (by
      rw [show down sp 80 - 8 = down sp 88 from down_sub sp 80 8]
      exact s.flow.cell (room.cell 88 (by decide)))
  have ni := node_val i; have := i.isLt
  have addr := room.addr 80 (by decide); have := room.hi; have := room.lo
  refine ⟨u,s.afterCall room res (by decide) (by
    rintro x ⟨a,b⟩; exact .inr (.inl ⟨by omega,by omega⟩)) (by rintro x ⟨_,h⟩; omega),
    res.rsp.trans (down_add sp 72 8),s.saved res,clear,?_,?_⟩
  · intro a lo hi miss
    have hp : Protected a := .inl (by omega)
    exact (res.flow.frame a hp (by rintro (⟨_,h⟩|⟨x,y⟩) <;> omega)).trans (s.model.mem a hp)
  · intro d bd
    have := room.addr d (by omega)
    apply s.callLoad res.flow _ _ (by omega)
    intro j hj
    have := Pipes.small_add (a := down sp d) (i := j) (by omega)
    unfold num
    rintro (⟨_,h⟩|⟨_,h⟩) <;> omega

def bootMode (i : Slot) : U32 := if i.val = 2 then 0x8100 else 0x41ed
def bootUid (i : Slot) : U32 := if i.val = 3 then 2 else 0
def bootParent (i : Slot) : U32 := if i.val = 2 then 1 else 0

structure Made (m : Ram) (i : Slot) : Prop where
  hdr : initData m i (bootMode i) (bootUid i) (bootParent i)
  size : lengthOf m i = 0
  empty : ∀ j < 2048, block m i j = 0

def slotArea (m m' : Ram) (i : Slot) := sameArea m m' (node i).toNat ((node i).toNat+8296)

theorem slotArea.fld {i : Slot} (f : slotArea m m' i) (off : Nat) (bd : off ≤ 8292) :
    field m' i off = field m i off := by
  have := node_val i; have := i.isLt; have := field_val i off (by omega)
  exact f.load _ _ (by omega) (by omega) (by omega)

theorem slotArea.blocks {i : Slot} (f : slotArea m m' i) (j : Nat) (h : j < 2048) :
    block m' i j = block m i j := f.fld _ (by omega)

theorem slotArea.id {i : Slot} (f : slotArea m m' i) : ident m' i = ident m i := by
  have := node_val i; have := i.isLt
  exact f.load _ _ (by omega) (by omega) (by omega)

theorem Made.move {i : Slot} (z : Made m i) (f : slotArea m m' i) : Made m' i := by
  have := node_val i; have := i.isLt; have := field_val i 8 (by decide)
  refine ⟨?_,(f.load (node i + num 8) 64 (by omega) (by omega) (by omega)).trans z.size,
    fun j h => (f.blocks j h).trans (z.empty j h)⟩
  unfold initData
  rw [f.id,f.fld 16 (by decide),f.fld 20 (by decide),f.fld 24 (by decide),f.fld 28 (by decide),
    f.fld 32 (by decide)]
  exact z.hdr

theorem slotArea.length {i : Slot} (f : slotArea m m' i) : lengthOf m' i = lengthOf m i := by
  have := node_val i; have := i.isLt; have := field_val i 8 (by decide)
  exact f.load (node i + num 8) 64 (by omega) (by omega) (by omega)

structure Progress (m : Ram) (n : Nat) (check : Slot → Word → Prop := fun _ _ => True) : Prop where
  ready : ∀ i : Slot, i.val < n → Made m i
  free : ∀ i : Slot, n ≤ i.val → 0 < i.val → ident m i = 0
  rest : ∀ i : Slot, 4 ≤ i.val → field m i 24 = 0 ∧ ∀ j < 2048, block m i j = 0
  clear : ∀ i < 2^24, bitSet m i = false
  next : 0 < n → memLoad m 0x4292e0 64 = num (n+1)
  hint : 0 < n → memLoad m 0x4292e8 64 = 0
  sizes : ∀ i : Slot, 4 ≤ i.val → check i (lengthOf m i)

variable {check : Slot → Word → Prop}

theorem Progress.startWith (h : Cold m) (f : sameArea m m' 0x20d000 0x629980)
    (hs : ∀ i : Slot, 4 ≤ i.val → check i (lengthOf m i)) : Progress m' 0 check := by
  have g (i : Slot) : slotArea m m' i := by
    have := node_val i; have := i.isLt
    exact fun _ a b => f _ (by omega) (by omega)
  refine ⟨fun _ h => by omega,fun i _ p => (g i).id.trans (h.1 i p),?_,?_,by omega,by omega,?_⟩
  · intro i hi
    exact ⟨((g i).fld 24 (by decide)).trans (h.2.1 i hi).1,
      fun j hj => ((g i).blocks j hj).trans ((h.2.1 i hi).2 j hj)⟩
  · intro i hi
    have a : (num (0x429300+8*(i/64))).toNat = 0x429300+8*(i/64) := num_val _ (by omega)
    unfold bitSet
    rw [f.load _ _ (by omega) (by omega) (by decide)]
    exact h.2.2 i hi
  · intro i hi
    rw [(g i).length]
    exact hs i hi

theorem Progress.add {i : Slot} (z : Progress m i.val check) (small : i.val < 4)
    (curr : Made m' i)
    (prev : sameArea m m' 0x222ae0 (node i).toNat)
    (later : sameArea m m' ((node i).toNat+8296) 0x4292e0)
    (bits : sameArea m m' 0x429300 0x629300)
    (counter : memLoad m' 0x4292e0 64 = num (i.val+2)) (hint : memLoad m' 0x4292e8 64 = 0) :
    Progress m' (i.val+1) check := by
  have := node_val i
  have before (j : Slot) (lt : j.val < i.val) : slotArea m m' j := by
    have := node_val j
    exact fun _ x y => prev _ (by omega) (by omega)
  have after (j : Slot) (lt : i.val < j.val) : slotArea m m' j := by
    have := node_val j; have := j.isLt
    exact fun _ x y => later _ (by omega) (by omega)
  refine ⟨?_,fun j h p => (after j h).id.trans (z.free j (by omega) p),?_,?_,fun _ => counter,fun _ => hint,?_⟩
  · intro j hj
    by_cases eq : j.val = i.val
    · exact (Fin.ext eq : j = i) ▸ curr
    exact (z.ready j (by omega)).move (before j (by omega))
  · intro j hj
    have f := after j (by omega)
    exact ⟨(f.fld 24 (by decide)).trans (z.rest j hj).1,
      fun a ha => (f.blocks _ ha).trans ((z.rest j hj).2 a ha)⟩
  · intro j hj
    have a : (num (0x429300+8*(j/64))).toNat = 0x429300+8*(j/64) := num_val _ (by omega)
    unfold bitSet
    rw [bits.load _ _ (by omega) (by omega) (by decide)]
    exact z.clear j hj
  · intro j hj
    rw [(after j (by omega)).length]
    exact z.sizes j hj

theorem blockAddr (i : Slot) (j : Nat) (h : j < 2048) :
    (node i + num (104 + 4*j)).toNat = (node i).toNat + 104 + 4*j := by
  rw [field_val _ _ (by omega),node_val]; omega

theorem capArea {i : Slot} (f : ∀ a : Word, 0x20d000 ≤ a.toNat → a.toNat < 0x629980 →
    a.toNat < (node i).toNat ∨ (node i).toNat+8296 ≤ a.toNat → m'[a]? = m[a]?)
    (a b : Nat) (lo : 0x20d000 ≤ a) (hi : b ≤ 0x629980)
    (off : b ≤ (node i).toNat ∨ (node i).toNat+8296 ≤ a) : sameArea m m' a b :=
  fun _ x y => f _ (by omega) (by omega) (by omega)

theorem restrict {a b : Nat} (f : sameArea m m' a b) (x y : Nat) (l : a ≤ x) (h : y ≤ b) :
    sameArea m m' x y := fun _ x y => f _ (by omega) (by omega)

theorem Outside.area (f : Outside m m' lo hi) (a b : Nat) (lim : b ≤ 0x1600000)
    (off : b ≤ lo ∨ hi ≤ a) : sameArea m m' a b :=
  fun _ x y => f.frame _ (by omega) (by omega)

theorem Outside.copy (f : Outside m m' lo hi) (a b : Word) (left : lo ≤ a.toNat)
    (right : a.toNat+1 ≤ hi) (bd : hi ≤ 0x1600000) :
    Outside m (memStore m' a ((((memLoad m' b 8).setWidth 32).setWidth 64).setWidth 8)) lo hi :=
  f.store left right bd

private theorem copy1 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external) (j : Nat) (lt : j < 6)
    (s : Path r k l root sp P v) (pc : v.pc = 0x2038c0) (ax : v.g 0 = num j)
    (dst : v.g 15 = 0x224b70) (f : Outside m v.ram 0x224b70 0x224bad) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = (if j+1 = 6 then 0x2038d4 else 0x2038c0) ∧
      w.g 0 = num (j+1) ∧ w.g 15 = 0x224b70 ∧ w.g 13 = v.g 13 ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 12 = v.g 12 ∧
      Outside m w.ram 0x224b70 0x224bad := by
  have s := s.castReg 0 (num j) ax
  have s := s.castReg 15 0x224b70 dst
  have hj := num_val j (by omega)
  have a : (num j + 0x20c020).toNat = j + 0x20c020 := Pipes.small_add (a := num j) (i := 0x20c020) (by omega) |>.trans (by rw [hj])
  have b : ((0x224b70 : Word) + (num j <<< 0) + 0).toNat = 0x224b70+j := by
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hj]
    change ((0x224b70 + (j * 1) % 2^64) % 2^64 + 0) % 2^64 = _; omega
  have s := s.next o i2038c0 pc (literal s lit (num j + 0x20c020) (by omega) (by omega))
  have s := s.next o i2038c7 rfl (s.writeFS room ((0x224b70 : Word) + (num j <<< 0) + 0) 1 (by omega) (by omega))
  have s := s.next o i2038cb rfl trivial
  have s := s.next o i2038ce rfl trivial
  have s := s.next o i2038d2 rfl rfl
  have inc : num j + 1 = num (j+1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_,_,s,?_,inc,rfl,rfl,rfl,rfl,rfl,rfl,
    f.copy ((0x224b70 : Word) + (num j <<< 0) + 0) (num j + 0x20c020) (by omega) (by omega) (by decide)⟩
  change (if !(condHolds 4 (cmpSpec (num j+1) (6#64))) then 0x2038c0 else 0x2038d4) = _
  rw [inc,condHolds_4,cmpSpec_ZF]
  by_cases last : j+1 = 6
  · rw [last]; decide
  · have ne : num (j+1) ≠ (6#64) := by
      intro e; have eq := congrArg BitVec.toNat e
      rw [num_val _ (by omega)] at eq; exact last eq
    rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right last]; rfl

private theorem copyLoop1 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external) (fuel : Nat) (j : Nat) (left : j+fuel = 6) (lt : j < 6)
    (s : Path r k l root sp P v) (pc : v.pc = 0x2038c0) (ax : v.g 0 = num j)
    (dst : v.g 15 = 0x224b70) (f : Outside m v.ram 0x224b70 0x224bad) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x2038d4 ∧ w.g 13 = v.g 13 ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 12 = v.g 12 ∧
      Outside m w.ram 0x224b70 0x224bad := by
  induction fuel generalizing l v j with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,s,pc,ax,dst,b,x,y,z,t,f⟩ := copy1 o room lit j lt s pc ax dst f
    by_cases last : j+1 = 6
    · rw [ite_eq_left last] at pc; exact ⟨_,_,s,pc,b,x,y,z,t,f⟩
    rw [ite_eq_right last] at pc
    obtain ⟨_,_,s,pc,b',x',y',z',t',f⟩ := ih (j+1) (by omega) (by omega) s pc ax dst f
    exact ⟨_,_,s,pc,b'.trans b,x'.trans x,y'.trans y,z'.trans z,t'.trans t,f⟩

theorem name1 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external)
    (s : Path r k l root sp P v) (pc : v.pc = 0x2038c0) (ax : v.g 0 = 0)
    (dst : v.g 15 = 0x224b70) (base : v.g 13 = 0x2068) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x2038dc ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 12 = v.g 12 ∧
      Outside v.ram w.ram 0x224b70 0x224bad := by
  obtain ⟨_,w,s,pc,b,x,y,z,t,f⟩ := copyLoop1 o room lit 6 0 rfl (by decide) s pc ax dst (Outside.refl _ _ _)
  have s := s.castReg 13 0x2068 (b.trans base)
  have adr : (8296 : Word) + 2239246 = 2247542 := by decide
  have s := s.next o i2038d4 pc (by
    change WritableBytes _ ((8296 : Word) + 2239246) 1 _
    rw [adr]; exact s.writeFS room 2247542 1 (by decide) (by decide))
  have s := s.castRam (memStore w.ram 0x224b76 (0#8)) (congrArg (fun a => memStore w.ram a (0#8)) adr)
  exact ⟨_,_,s,rfl,x,y,z,t,f.store (a := 0x224b76) (x := 0#8) (by decide) (by decide) (by decide)⟩

private theorem copy2 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external) (j : Nat) (lt : j < 9)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203990) (ax : v.g 0 = num j)
    (dst : v.g 12 = 0x226bd8) (f : Outside m v.ram 0x226bd8 0x226c15) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = (if j+1 = 9 then 0x2039a4 else 0x203990) ∧
      w.g 0 = num (j+1) ∧ w.g 12 = 0x226bd8 ∧ w.g 13 = v.g 13 ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 15 = v.g 15 ∧
      Outside m w.ram 0x226bd8 0x226c15 := by
  have s := s.castReg 0 (num j) ax
  have s := s.castReg 12 0x226bd8 dst
  have hj := num_val j (by omega)
  have a : (num j + 0x20c000).toNat = j + 0x20c000 := Pipes.small_add (a := num j) (i := 0x20c000) (by omega) |>.trans (by rw [hj])
  have b : ((0x226bd8 : Word) + (num j <<< 0) + 0).toNat = 0x226bd8+j := by
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hj]
    change ((0x226bd8 + (j * 1) % 2^64) % 2^64 + 0) % 2^64 = _; omega
  have s := s.next o i203990 pc (literal s lit (num j + 0x20c000) (by omega) (by omega))
  have s := s.next o i203997 rfl (s.writeFS room ((0x226bd8 : Word) + (num j <<< 0) + 0) 1 (by omega) (by omega))
  have s := s.next o i20399b rfl trivial
  have s := s.next o i20399e rfl trivial
  have s := s.next o i2039a2 rfl rfl
  have inc : num j + 1 = num (j+1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_,_,s,?_,inc,rfl,rfl,rfl,rfl,rfl,rfl,
    f.copy ((0x226bd8 : Word) + (num j <<< 0) + 0) (num j + 0x20c000) (by omega) (by omega) (by decide)⟩
  change (if !(condHolds 4 (cmpSpec (num j+1) (9#64))) then 0x203990 else 0x2039a4) = _
  rw [inc,condHolds_4,cmpSpec_ZF]
  by_cases last : j+1 = 9
  · rw [last]; decide
  · have ne : num (j+1) ≠ (9#64) := by
      intro e; have eq := congrArg BitVec.toNat e
      rw [num_val _ (by omega)] at eq; exact last eq
    rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right last]; rfl

private theorem copyLoop2 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external) (fuel : Nat) (j : Nat) (left : j+fuel = 9) (lt : j < 9)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203990) (ax : v.g 0 = num j)
    (dst : v.g 12 = 0x226bd8) (f : Outside m v.ram 0x226bd8 0x226c15) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x2039a4 ∧ w.g 13 = v.g 13 ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 15 = v.g 15 ∧
      Outside m w.ram 0x226bd8 0x226c15 := by
  induction fuel generalizing l v j with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,s,pc,ax,dst,b,x,y,z,t,f⟩ := copy2 o room lit j lt s pc ax dst f
    by_cases last : j+1 = 9
    · rw [ite_eq_left last] at pc; exact ⟨_,_,s,pc,b,x,y,z,t,f⟩
    rw [ite_eq_right last] at pc
    obtain ⟨_,_,s,pc,b',x',y',z',t',f⟩ := ih (j+1) (by omega) (by omega) s pc ax dst f
    exact ⟨_,_,s,pc,b'.trans b,x'.trans x,y'.trans y,z'.trans z,t'.trans t,f⟩

theorem name2 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203990) (ax : v.g 0 = 0)
    (dst : v.g 12 = 0x226bd8) (base : v.g 13 = 0x40d0) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x2039ac ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 15 = v.g 15 ∧
      Outside v.ram w.ram 0x226bd8 0x226c15 := by
  obtain ⟨_,w,s,pc,b,x,y,z,t,f⟩ := copyLoop2 o room lit 9 0 rfl (by decide) s pc ax dst (Outside.refl _ _ _)
  have s := s.castReg 13 0x40d0 (b.trans base)
  have adr : (16592 : Word) + 2239249 = 2255841 := by decide
  have s := s.next o i2039a4 pc (by
    change WritableBytes _ ((16592 : Word) + 2239249) 1 _
    rw [adr]; exact s.writeFS room 2255841 1 (by decide) (by decide))
  have s := s.castRam (memStore w.ram 0x226be1 (0#8)) (congrArg (fun a => memStore w.ram a (0#8)) adr)
  exact ⟨_,_,s,rfl,x,y,z,t,f.store (a := 0x226be1) (x := 0#8) (by decide) (by decide) (by decide)⟩

private theorem copy3 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external) (j : Nat) (lt : j < 4)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203a80) (ax : v.g 0 = num j)
    (dst : v.g 12 = 0x228c40) (f : Outside m v.ram 0x228c40 0x228c7d) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = (if j+1 = 4 then 0x203a94 else 0x203a80) ∧
      w.g 0 = num (j+1) ∧ w.g 12 = 0x228c40 ∧ w.g 13 = v.g 13 ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 15 = v.g 15 ∧
      Outside m w.ram 0x228c40 0x228c7d := by
  have s := s.castReg 0 (num j) ax
  have s := s.castReg 12 0x228c40 dst
  have hj := num_val j (by omega)
  have a : (num j + 0x20c02d).toNat = j + 0x20c02d := Pipes.small_add (a := num j) (i := 0x20c02d) (by omega) |>.trans (by rw [hj])
  have b : ((0x228c40 : Word) + (num j <<< 0) + 0).toNat = 0x228c40+j := by
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hj]
    change ((0x228c40 + (j * 1) % 2^64) % 2^64 + 0) % 2^64 = _; omega
  have s := s.next o i203a80 pc (literal s lit (num j + 0x20c02d) (by omega) (by omega))
  have s := s.next o i203a87 rfl (s.writeFS room ((0x228c40 : Word) + (num j <<< 0) + 0) 1 (by omega) (by omega))
  have s := s.next o i203a8b rfl trivial
  have s := s.next o i203a8e rfl trivial
  have s := s.next o i203a92 rfl rfl
  have inc : num j + 1 = num (j+1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_,_,s,?_,inc,rfl,rfl,rfl,rfl,rfl,rfl,
    f.copy ((0x228c40 : Word) + (num j <<< 0) + 0) (num j + 0x20c02d) (by omega) (by omega) (by decide)⟩
  change (if !(condHolds 4 (cmpSpec (num j+1) (4#64))) then 0x203a80 else 0x203a94) = _
  rw [inc,condHolds_4,cmpSpec_ZF]
  by_cases last : j+1 = 4
  · rw [last]; decide
  · have ne : num (j+1) ≠ (4#64) := by
      intro e; have eq := congrArg BitVec.toNat e
      rw [num_val _ (by omega)] at eq; exact last eq
    rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right last]; rfl

private theorem copyLoop3 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external) (fuel : Nat) (j : Nat) (left : j+fuel = 4) (lt : j < 4)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203a80) (ax : v.g 0 = num j)
    (dst : v.g 12 = 0x228c40) (f : Outside m v.ram 0x228c40 0x228c7d) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x203a94 ∧ w.g 13 = v.g 13 ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 15 = v.g 15 ∧
      Outside m w.ram 0x228c40 0x228c7d := by
  induction fuel generalizing l v j with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,s,pc,ax,dst,b,x,y,z,t,f⟩ := copy3 o room lit j lt s pc ax dst f
    by_cases last : j+1 = 4
    · rw [ite_eq_left last] at pc; exact ⟨_,_,s,pc,b,x,y,z,t,f⟩
    rw [ite_eq_right last] at pc
    obtain ⟨_,_,s,pc,b',x',y',z',t',f⟩ := ih (j+1) (by omega) (by omega) s pc ax dst f
    exact ⟨_,_,s,pc,b'.trans b,x'.trans x,y'.trans y,z'.trans z,t'.trans t,f⟩

theorem name3 (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (lit : Literals (r.state k).cpu.external)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203a80) (ax : v.g 0 = 0)
    (dst : v.g 12 = 0x228c40) (base : v.g 13 = 0x6138) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x203a9c ∧
      w.g 3 = v.g 3 ∧ w.g 4 = v.g 4 ∧ w.g 5 = v.g 5 ∧ w.g 15 = v.g 15 ∧
      Outside v.ram w.ram 0x228c40 0x228c7d := by
  obtain ⟨_,w,s,pc,b,x,y,z,t,f⟩ := copyLoop3 o room lit 4 0 rfl (by decide) s pc ax dst (Outside.refl _ _ _)
  have s := s.castReg 13 0x6138 (b.trans base)
  have adr : (24888 : Word) + 2239244 = 2264132 := by decide
  have s := s.next o i203a94 pc (by
    change WritableBytes _ ((24888 : Word) + 2239244) 1 _
    rw [adr]; exact s.writeFS room 2264132 1 (by decide) (by decide))
  have s := s.castRam (memStore w.ram 0x228c44 (0#8)) (congrArg (fun a => memStore w.ram a (0#8)) adr)
  exact ⟨_,_,s,rfl,x,y,z,t,f.store (a := 0x228c44) (x := 0#8) (by decide) (by decide) (by decide)⟩

end BootFS

end RamfsMut
end JobChannel.HTTPS.Agent.Low
