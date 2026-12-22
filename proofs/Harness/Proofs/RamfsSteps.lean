import Harness.Proofs.RamfsMutOps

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

variable {m m' : Ram} {d n : Nat} {x y z : Word} {slot : Fin 16}

def down (sp : Word) (n : Nat) := sp - num n

structure Room (m : Ram) (sp : Word) : Prop where
  tables : Tables m
  lo : 0x1200000 + 96 ≤ sp.toNat
  hi : sp.toNat + 8 ≤ 0x1600000
  stack : ∀ a : Word, sp.toNat ≤ a.toNat + 96 → a.toNat < sp.toNat+8 → (m[a]?).isSome

theorem Room.addr (h : Room m sp) (d : Nat) (bd : d ≤ 96) :
    (down sp d).toNat + d = sp.toNat := by
  have := h.lo
  have eq : (num d).toNat = d := by unfold num; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold down
  rw [sub_word_toNat (by omega),eq]; omega

theorem down_sub (sp : Word) (d n : Nat) : down sp d - num n = down sp (d+n) := by
  unfold down num
  rw [BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,BitVec.neg_add,BitVec.sub_eq_add_neg]

theorem down_disp (sp : Word) (d n : Nat) : down sp d + (-num n) = down sp (d+n) :=
  (BitVec.sub_eq_add_neg _ _).symm.trans (down_sub sp d n)

theorem down_add (sp : Word) (d n : Nat) : down sp (d+n) + num n = down sp d := by
  rw [←down_sub,BitVec.sub_add_cancel]

theorem down_zero (sp : Word) : down sp 0 = sp := BitVec.sub_zero sp

theorem Segment.room (s : Segment r k l root P v) (h : Room (r.state k).cpu.external sp) :
    Room v.ram sp := by
  have hi := h.hi
  refine ⟨?_,h.lo,hi,?_⟩
  · intro x a b
    have hp : Protected x := .inl (by omega)
    rw [←s.model.mem _ hp]; exact s.flow.live _ hp (h.tables x a b)
  · intro x a b
    have hp : Protected x := .inl (by omega)
    rw [←s.model.mem _ hp]; exact s.flow.live _ hp (h.stack x a b)

theorem Room.cell (h : Room m sp) (d : Nat) (bd : d ≤ 96) : Cell m (down sp d) := by
  have a := h.addr d bd; have := h.lo; have := h.hi
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  have := Pipes.small_add (a := down sp d) (i := i) (by omega)
  exact h.stack _ (by omega) (by omega)

def arena (sp : Word) (P : Word → Prop) (x : Word) :=
  StackPart sp x ∨ RamfsBytes x ∨ P x

abbrev Path (r : KernelRun) (k l : Nat) (root sp : Word) (P : Word → Prop) :=
  Segment r k l root (arena sp P)

theorem Room.push (h : Room v.ram sp) (d : Nat) (bd : d+8 ≤ 96)
    (eq : v.g 4 = down sp d) : StackSlot v (locked (arena sp P)) := by
  have a := h.addr (d+8) bd
  have := h.lo; have := h.hi
  constructor
  · rw [eq,show down sp d - 8 = down sp (d+8) from down_sub sp d 8]
    exact h.cell _ bd
  intro i hi
  rw [eq,show down sp d - 8 = down sp (d+8) from down_sub sp d 8]
  have := Pipes.small_add (a := down sp (d+8)) (i := i) (by omega)
  refine ⟨.inl ⟨by omega,by omega⟩,?_⟩
  intro tab; have : 0x1a00000 ≤ _ := tab.1; omega

theorem Room.locals (h : Room m sp) (d n : Nat) (bd : d ≤ 96) (small : n ≤ d) :
    LowArea m (down sp d) n := by
  have a := h.addr d bd; have := h.lo; have := h.hi
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,by omega⟩
  intro i hi
  have := Pipes.small_add (a := down sp d) (i := i) (by omega)
  exact h.stack _ (by omega) (by omega)

theorem Room.write (h : Room v.ram sp) (d n : Nat) (bd : d ≤ 96) (small : n ≤ d) :
    WritableBytes v (down sp d) n (locked (arena sp P)) := by
  have a := h.addr d bd; have := h.lo; have := h.hi
  apply areaWrite (h.locals d n bd small) rfl
  intro i hi
  have := Pipes.small_add (a := down sp d) (i := i) (by omega)
  exact .inl ⟨by omega,by omega⟩

theorem Room.read (h : Room v.ram sp) (d n : Nat) (bd : d ≤ 96) (small : n ≤ d) :
    Readable v (down sp d) n := areaRead (h.locals d n bd small) rfl

theorem Segment.readLow (s : Segment r k l root P v) (h : Room (r.state k).cpu.external sp)
    (a : Word) (n : Nat) (lo : 0x20d000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x629980) :
    Readable v a n := areaRead (s.area h.tables lo hi) rfl

theorem Segment.writeFS (s : Path r k l root sp P v) (h : Room (r.state k).cpu.external sp)
    (a : Word) (n : Nat) (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat+n ≤ 0x629980) :
    WritableBytes v a n (locked (arena sp P)) := by
  apply areaWrite (s.area h.tables (by omega) hi) rfl
  intro i hi'
  have := Pipes.small_add (a := a) (i := i) (by omega)
  exact .inr (.inl ⟨by omega,by omega⟩)

theorem Segment.proc (s : Segment r k l root P v) (h : Room (r.state k).cpu.external sp)
    (slot : Fin 16) (off : Nat) (bd : off ≤ 908) :
    Readable v (Roles.procAddr slot + num off) 4 := by
  have := Dispatch.procAddr_val slot; have := slot.isLt
  have := Pipes.small_add (a := Roles.procAddr slot) (i := off) (by omega)
  unfold num; exact s.readLow h _ _ (by omega) (by omega)

def ix (i : Slot) := BitVec.ofNat 32 i.val
def stride (i : Slot) := BitVec.ofInt 64 ((num i.val).toInt * (0x2068#64).toInt)

theorem ix_val (i : Slot) : (ix i).toNat = i.val := by
  unfold ix; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem ix_ext (i : Slot) : (ix i).setWidth 64 = num i.val :=
  ofNat32_setWidth64 (by have := i.isLt; omega)

theorem num_val (i : Nat) (h : i < 0x1600000) : (num i).toNat = i := by
  unfold num; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem stride_val (i : Slot) : (stride i).toNat = 8296 * i.val := by
  have := i.isLt
  have hx : (num i.val).toInt = (i.val : Int) := by
    rw [BitVec.toInt_eq_toNat_cond,num_val _ (by omega),ite_eq_left (by omega)]
  have hy : (0x2068#64).toInt = 8296 := rfl
  have mul : (i.val : Int) * 8296 = ((8296 * i.val : Nat) : Int) := by omega
  unfold stride
  rw [hx,hy,mul,BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem stride_field (i : Slot) (off : Nat) (bd : off ≤ 8296) :
    stride i + num (0x222ae0+off) = node i + num off := by
  have := i.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,node_val,stride_val,
    num_val _ (by omega),num_val _ (by omega)]; omega

theorem field_val (i : Slot) (off : Nat) (bd : off ≤ 8296) :
    (node i + num off).toNat = 0x222ae0 + 8296*i.val + off := by
  rw [BitVec.toNat_add,node_val,num_val _ (by omega),Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem Segment.readNode (s : Segment r k l root P v) (h : Room (r.state k).cpu.external sp)
    (i : Slot) (off n : Nat) (bd : off+n ≤ 8296) : Readable v (node i + num off) n := by
  have := field_val i off (by omega); have := i.isLt
  exact s.readLow h _ _ (by omega) (by omega)

theorem Segment.writeNode (s : Path r k l root sp P v) (h : Room (r.state k).cpu.external sp)
    (i : Slot) (off n : Nat) (bd : off+n ≤ 8296) :
    WritableBytes v (node i + num off) n (locked (arena sp P)) := by
  have := field_val i off (by omega); have := i.isLt
  exact s.writeFS h _ _ (by omega) (by omega)

theorem awayLoad {w : Nat} {v : BitVec n}
    (ha : a.toNat + w / 8 ≤ 0x1600000) (hp : p.toNat + n / 8 ≤ 0x1600000)
    (disj : a.toNat + w / 8 ≤ p.toNat ∨ p.toNat + n / 8 ≤ a.toNat) :
    memLoad (memStore m p v) a w = memLoad m a w :=
  memLoad_after_store_disjoint w (fun _ _ => rfl) ha hp disj

theorem fromBytes {a : Word} {n : Nat} (hi : a.toNat+n/8 ≤ 0x1600000)
    (eq : ∀ x : Word, x.toNat < 0x1600000 → m'[x]? = m[x]?) :
    memLoad m' a n = memLoad m a n := by
  apply memLoad_eq_of_bytes
  intro j hj; exact eq _ (by rw [Pipes.small_add (by omega)]; omega)

theorem asSlot {x : U32} (h : x.toNat < 256) : ∃ i : Slot, x = ix i :=
  ⟨⟨x.toNat,h⟩,by apply BitVec.eq_of_toNat_eq; rw [ix_val]⟩

def Spills (m : Ram) (sp : Word) : List Word → Prop
  | [] => True
  | v::vs => memLoad m (down sp (8*vs.length)) 64 = v ∧ Spills m sp vs

variable {vs : List Word}

theorem Spills.move (h : Spills m sp vs)
    (f : ∀ j < vs.length, memLoad m' (down sp (8*j)) 64 = memLoad m (down sp (8*j)) 64) :
    Spills m' sp vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    rw [Spills] at h
    exact ⟨(f vs.length (by simp)).trans h.1,ih h.2 (fun j hj => f _ (by simp; omega))⟩

theorem Spills.store (h : Spills m sp vs) (room : Room m sp)
    (limit : 8*vs.length ≤ 96) {b : BitVec n} (bd : p.toNat+n/8 ≤ 0x1600000)
    (off : p.toNat + n/8 + 8*vs.length ≤ sp.toNat + 8) :
    Spills (memStore m p b) sp vs := by
  apply h.move
  intro j hj
  have := room.addr (8*j) (by omega); have := room.hi
  exact awayLoad (by omega) bd (.inr (by omega))

theorem Spills.localStore (h : Spills m sp vs) (room : Room m sp) {b : BitVec n}
    (bd : d ≤ 96) (off : 8*vs.length + n/8 ≤ d+8) :
    Spills (memStore m (down sp d) b) sp vs := by
  have := room.addr d bd; have := room.hi
  cases vs with
  | nil => trivial
  | cons v vs =>
    simp only [List.length_cons] at off
    have len : 8*vs.length ≤ 96 := by omega
    rw [Spills] at h ⊢
    have := room.addr (8*vs.length) len
    refine ⟨(awayLoad (by omega) (by omega) (.inr (by omega))).trans h.1,?_⟩
    exact h.2.store room len (by omega) (by omega)

theorem Spills.push (h : Spills m sp vs) (room : Room m sp) (x : Word)
    (bd : 8*vs.length ≤ 96) :
    Spills (memStore m (down sp (8*vs.length)) x) sp (x::vs) :=
  ⟨memLoad_memStore _ _ (by decide) (by decide) _,h.localStore room bd (by omega)⟩

theorem Spills.fs (h : Spills m sp vs) (room : Room m sp) (limit : 8*vs.length ≤ 96)
    {b : BitVec n} (bd : p.toNat+n/8 ≤ 0x1200000) : Spills (memStore m p b) sp vs :=
  h.store room limit (by omega) (by have := room.lo; omega)

def InRamfs (P : Word → Prop) := ∀ x, P x → RamfsBytes x

theorem Segment.afterCall {u : Nat} {Q : Word → Prop}
    (s : Path r k l root sp P v) (room : Room (r.state k).cpu.external sp)
    (res : SyscallResult r l u root ret (down sp d) y (callMask (down sp d) Q))
    (bd : d ≤ 96) (off : ∀ x, Q x → arena sp P x) (lowQ : ∀ x, Q x → x.toNat < 0x1600000) :
    Path r k u root sp P (Code.initial r u ret) := by
  have addr := room.addr d bd
  have f := res.flow.allow (Q := arena sp P) (by
    rintro x (⟨lo,hi⟩|h)
    · exact .inl ⟨lo,by omega⟩
    · exact off _ h)
  refine ⟨res.dest,beginView,s.flow.trans f,?_⟩
  apply res.flow.mapped s.map
  intro x ht h
  have low : 0x1a00000 ≤ x.toNat := ht.1
  have := room.hi
  rcases h with h | h
  · have := h.2; omega
  · have := lowQ _ h; omega

theorem Segment.callLoad {u : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (fl : Flow r l u Q)
    (a : Word) (n : Nat) (hi : a.toNat+n/8 ≤ 0x1600000)
    (off : ∀ j < n/8, ¬ Q (a + num j)) :
    memLoad (r.state u).cpu.external a n = memLoad v.ram a n :=
  (flowMemLoadEq fl a n hi off).trans (s.load hi)

theorem Segment.spills {u : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (fl : Flow r l u Q) (room : Room (r.state k).cpu.external sp)
    (h : Spills v.ram sp vs) (limit : 8*vs.length ≤ 96)
    (off : ∀ x : Word, sp.toNat+8 ≤ x.toNat+8*vs.length → x.toNat < sp.toNat+8 → ¬ Q x) :
    Spills (r.state u).cpu.external sp vs := by
  apply h.move
  intro j hj
  have := room.addr (8*j) (by omega); have := room.hi
  apply s.callLoad fl _ _ (by omega)
  intro i hi
  have := Pipes.small_add (a := down sp (8*j)) (i := i) (by omega)
  unfold num; exact off _ (by omega) (by omega)

theorem Segment.callCell (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp)
    (d : Nat) (bd : d ≤ 96) (val : memLoad v.ram (down sp d) 64 = ret) :
    Contains (r.state l).cpu.external (down sp d) ret :=
  ⟨s.flow.cell (room.cell _ bd),(s.load (room.cell _ bd).hi).trans val⟩

theorem Segment.saved {u : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (cb : SyscallResult r l u root ret sp y Q)
    (j : Gpr) (cal : callee j) (ne : j ≠ 4) :
    reg (stage r u) j = v.g j := (cb.callee j cal ne).trans (s.model.regs j)

theorem Segment.rebase {u : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (dest : Reached r u root p) (fl : Flow r l u Q)
    (sub : ∀ x, Q x → P x) (low : ∀ x, Q x → x.toNat < 0x1600000) :
    Segment r k u root P (Code.initial r u p) := by
  refine ⟨dest,beginView,s.flow.trans (fl.allow sub),fl.mapped s.map ?_⟩
  intro x ht h
  have : 0x1a00000 ≤ x.toNat := ht.1
  have := low _ h; omega

theorem Segment.seen (s : Segment r k l root P v) (j : Gpr) (z : Word) (h : v.g j = z) :
    reg (stage r l) j = z := (s.model.regs j).trans h

theorem Segment.branch (s : Segment r k l root P v) (target : Word) (e : v.pc = target) :
    v.pc = target := by have _ := s.reach; exact e

def setMem (v : View) (m : Ram) : View := {v with ram := m}
def setReg (v : View) (j : Gpr) (x : Word) : View := {v with g := put v.g j x}

theorem Segment.castRam (s : Segment r k l root P v) (m : Ram) (h : v.ram = m) :
    Segment r k l root P (setMem v m) := by subst m; exact s

theorem Segment.castReg (s : Segment r k l root P v) (j : Gpr) (x : Word) (h : v.g j = x) :
    Segment r k l root P (setReg v j x) := by
  unfold setReg
  subst x
  have eq : put v.g j (v.g j) = v.g := by
    funext a; unfold put; split <;> simp_all only
  rw [eq]; exact s

def noneMask (_ : Word) : Prop := False

def sameArea (m m' : Ram) (a b : Nat) :=
  ∀ x : Word, a ≤ x.toNat → x.toNat < b → m'[x]? = m[x]?

theorem sameArea.load {a b : Nat} (f : sameArea m m' a b) (x : Word) (n : Nat)
    (lo : a ≤ x.toNat) (hi : x.toNat+n/8 ≤ b) (bd : b ≤ 0x1600000) :
    memLoad m' x n = memLoad m x n := by
  apply memLoad_eq_of_bytes
  intro j hj
  have := Pipes.small_add (a := x) (i := j) (by omega)
  exact f _ (by omega) (by omega)

theorem sameArea.trans {a b : Nat} {m'' : Ram} (f : sameArea m m' a b) (g : sameArea m' m'' a b) :
    sameArea m m'' a b := fun x l h => (g x l h).trans (f x l h)

theorem sameArea.refl (m : Ram) (a b : Nat) : sameArea m m a b := fun _ _ _ => rfl

theorem sameArea.store {a b : Nat} {z : BitVec n}
    (hi : x.toNat+n/8 ≤ 0x1600000) (off : x.toNat+n/8 ≤ a ∨ b ≤ x.toNat) :
    sameArea m (memStore m x z) a b := by
  intro y lo hi'
  apply memStore_getElem?_of_ne
  intro j hj eq
  have e := Pipes.small_add (a := x) (i := j) (by omega)
  rw [eq] at e; omega

theorem Segment.sameArea {u a b : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (fl : Flow r l u Q) (bd : b ≤ 0x1600000)
    (off : ∀ x : Word, a ≤ x.toNat → x.toNat < b → ¬ Q x) :
    sameArea v.ram (r.state u).cpu.external a b := fun x lo hi =>
  (fl.frame _ (.inl (by omega)) (off _ lo hi)).trans (s.model.mem _ (.inl (by omega)))

end RamfsMut
end JobChannel.HTTPS.Agent.Low
