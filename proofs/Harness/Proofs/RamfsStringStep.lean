import Harness.Proofs.RamfsStringSites
import Harness.Proofs.PipeStackReservation
import Harness.Proofs.HybridTranslate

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
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Code
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

variable {who : Fin 16} {src dst pa : Word} {i n : Nat}

def eft : Word := 0xfffffffffffffff2
def einval : Word := 0xffffffffffffffea
def eacces : Word := 0xfffffffffffffff3
def enoent : Word := 0xfffffffffffffffe

private theorem cc_eq {n : Nat} (x y : BitVec n) :
    condHolds 4 (cmpSpec x y) = decide (x = y) := by
  rw [condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

def translateChar (m : Ram) (who : Fin 16) (v : Word) : Option Word :=
  Hybrid.translate_leaf m who v.toNat

def userChar (m : Ram) (who : Fin 16) (v : Word) : Option (BitVec 8) :=
  (translateChar m who v).map (fun x => memLoad m x 8)

variable {m m' : Ram}

theorem remoteCell (who : Fin 16) (v : Word) (hv : Hybrid.window who v.toNat) :
    ∀ b < 8, remoteByte (Hybrid.entryAddr who v.toNat + BitVec.ofNat 64 b) := by
  intro b hb
  have := Hybrid.entryAddr_bounds hv
  left
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem charMove (eq : High m' m) (who : Fin 16) (v : Word) :
    translateChar m' who v = translateChar m who v := by
  apply Hybrid.translate_leaf_congr
  intro hv
  let base := Hybrid.entryAddr who v.toNat
  have byte (i : Nat) (bound : i < 8) :
      ramReadByte m' (base + num i) = ramReadByte m (base + num i) :=
    congrArg (fun b : Option UInt8 => b.getD 0) (eq _ (remoteCell who v hv i bound))
  have first : ramReadByte m' base = ramReadByte m base := by
    simpa [num] using byte 0 (by decide)
  change ramReadU64 m' base = ramReadU64 m base
  unfold ramReadU64 ramReadU32
  rw [first, show ramReadByte m' (base+1) = ramReadByte m (base+1) from byte 1 (by decide),
    show ramReadByte m' (base+2) = ramReadByte m (base+2) from byte 2 (by decide),
    show ramReadByte m' (base+3) = ramReadByte m (base+3) from byte 3 (by decide),
    show ramReadByte m' (base+4) = ramReadByte m (base+4) from byte 4 (by decide),
    BitVec.add_assoc base 4 1,BitVec.add_assoc base 4 2,BitVec.add_assoc base 4 3,
    show ramReadByte m' (base+(4+1)) = ramReadByte m (base+(4+1)) from byte 5 (by decide),
    show ramReadByte m' (base+(4+2)) = ramReadByte m (base+(4+2)) from byte 6 (by decide),
    show ramReadByte m' (base+(4+3)) = ramReadByte m (base+(4+3)) from byte 7 (by decide)]

structure CharBuffer (m : Ram) (dst : Word) (n : Nat) : Prop where
  lo : 0x629300 ≤ dst.toNat
  hi : dst.toNat + n ≤ 0x1200000
  live : ∀ i < n, (m[dst + num i]?).isSome

theorem CharBuffer.addr (d : CharBuffer m dst n) (lt : i < n) :
    (dst + num i).toNat = dst.toNat + i :=
  Pipes.small_add (a := dst) (i := i) (by have := d.hi; omega)

theorem CharBuffer.move (d : CharBuffer (r.state k).cpu.external dst n) (f : Flow r k l P) :
    CharBuffer (r.state l).cpu.external dst n :=
  ⟨d.lo,d.hi,fun j hj => f.live _ (.inl (by rw [d.addr hj]; have := d.hi; omega)) (d.live j hj)⟩

structure StringArea (m : Ram) (dst : Word) (n : Nat) : Prop where
  lo : 0x210b20 ≤ dst.toNat
  hi : dst.toNat + n ≤ 0x1200000
  live : ∀ i < n, (m[dst + num i]?).isSome

theorem StringArea.addr (d : StringArea m dst n) (lt : i < n) :
    (dst + num i).toNat = dst.toNat + i :=
  Pipes.small_add (a := dst) (i := i) (by have := d.hi; omega)

theorem StringArea.move (d : StringArea (r.state k).cpu.external dst n) (f : Flow r k l P) :
    StringArea (r.state l).cpu.external dst n :=
  ⟨d.lo,d.hi,fun j hj => f.live _ (.inl (by rw [d.addr hj]; have := d.hi; omega)) (d.live j hj)⟩

theorem CharBuffer.area (d : CharBuffer m dst n) : StringArea m dst n :=
  ⟨Nat.le_trans (by decide) d.lo,d.hi,d.live⟩

private theorem StringArea.writable (d : StringArea m dst n) (lt : i < n) :
    Writable m (dst + num i) 1 := by
  have u := d.addr lt
  have v := d.hi
  have w := d.lo
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro j hj
    rw [show j = 0 by omega,show dst + num i + BitVec.ofNat 64 0 = dst + num i by simp]
    exact d.live i lt
  · intro j hj hit
    have z : 0x1a00000 ≤ (dst + num i + BitVec.ofNat 64 j).toNat := hit.1
    rw [show j = 0 by omega,show dst + num i + BitVec.ofNat 64 0 = dst + num i by simp] at z
    omega

def Prefix (m m' : Ram) (who : Fin 16) (src dst : Word) (i : Nat) : Prop :=
  ∀ j < i, ∃ b : BitVec 8, userChar m who (src + num j) = some b ∧ b ≠ 0 ∧
    memLoad m' (dst + num j) 8 = b

inductive StringReply (m m' : Ram) (who : Fin 16) (src dst : Word) (n : Nat) : Nat → Word → Prop
  | done {i : Nat} : i < n → Prefix m m' who src dst i →
      userChar m who (src + num i) = some 0 → memLoad m' (dst + num i) 8 = 0 →
      StringReply m m' who src dst n (i+1) (num i)
  | fault {i : Nat} : i < n → Prefix m m' who src dst i →
      userChar m who (src + num i) = none → StringReply m m' who src dst n i eft
  | exhausted : Prefix m m' who src dst n → StringReply m m' who src dst n n einval

namespace StringCopy

variable {v : View} {b : BitVec 8}

structure Path (r : KernelRun) (k l : Nat) (root : Word) (P : Word → Prop) (s : View) : Prop where
  atPC : Reached r l root s.pc
  model : Mirrors r l s
  flow : Flow r k l P
  mapped : Direct.Mapped r l root
  low : ∀ x, P x → x.toNat < 0x1600000

theorem startPath (h : Reached r k root p) (map : Direct.Mapped r k root)
    (low : ∀ x, P x → x.toNat < 0x1600000) :
    Path r k k root P (Code.initial r k p) := ⟨h,beginView,.refl,map,low⟩

theorem Path.next (h : Path r k l root P v) (o : Ordinary r)
    (i : Site) (pc : v.pc = i.pc) (valid : i.guard v P) :
    Path r k (l+1) root P (i.step v) := by
  have d := i.sound o (pc ▸ h.atPC) h.mapped h.model valid
  refine ⟨d.1,d.2.1,h.flow.trans d.2.2,d.2.2.mapped h.mapped ?_,h.low⟩
  intro x inT st
  have := h.low x st
  have lo : 0x1a00000 ≤ x.toNat := inT.1
  omega

theorem Path.dest (h : Path r k l root P v) (pc : v.pc = p) :
    Reached r l root p := pc ▸ h.atPC

theorem Path.read (h : Path r k l root P v) (a : Word) (w : Nat)
    (bd : a.toNat + w / 8 ≤ 0x1600000) :
    memLoad (r.state l).cpu.external a w = memLoad v.ram a w := by
  apply memLoad_congr
  intro j hj
  exact congrArg (fun b : Option UInt8 => b.getD 0)
    (h.model.mem _ (.inl (by rw [Pipes.small_add (by omega)]; omega)))

structure Cursor (r : KernelRun) (k : Nat) (sp : Word) (who : Fin 16) (src : Word)
    (n i : Nat) : Prop where
  ptr : reg (stage r k) 4 = sp
  addr : reg (stage r k) 5 + 0xffffffffffffffd0 = sp
  idx : reg (stage r k) 3 = num i
  slot : reg (stage r k) 13 = num who.val
  size : reg (stage r k) 14 = num n
  fromPtr : reg (stage r k) 15 = src

theorem under (c : Cell m (sp-8)) : (sp-8).toNat + 8 ≤ sp.toNat := by
  have h := stepUp c
  rw [BitVec.sub_add_cancel] at h
  exact Nat.le_of_eq h.symm

theorem covers (c : Cell m (sp-8)) :
    ∀ j < 8, StackPart sp (sp - 8 + BitVec.ofNat 64 j) := by
  intro j hj
  have := under c
  have lo := c.lo
  have hi := c.hi
  unfold StackPart
  rw [Pipes.small_add (by omega)]
  omega

structure Invoked (r : KernelRun) (k l : Nat) (root sp : Word) (who : Fin 16) (src : Word)
    (n i : Nat) : Prop where
  dest : Reached r l root 0x207b90
  ptr : reg (stage r l) 4 = sp-8
  ret : Contains (r.state l).cpu.external (sp-8) 0x205dfc
  room : Space (r.state l).cpu.external (sp-8) 1
  di : (reg (stage r l) 7).setWidth 32 = BitVec.ofNat 32 who.val
  si : reg (stage r l) 6 = src + num i
  flow : Flow r k l (StackPart sp)
  cursor : ∀ {t : Nat}, Pipes.Back r l t root 0x205dfc (sp-8) → Cursor r t sp who src n i

theorem invoke (o : Ordinary r) (h : Reached r k root 0x205df0) (map : Direct.Mapped r k root)
    (pos : Cursor r k sp who src n i) (top : Contains (r.state k).cpu.external sp dst)
    (room : Space (r.state k).cpu.external sp 2) :
    Invoked r k (k+3) root sp who src n i := by
  have hi := top.hi
  have z := startPath (P := StackPart sp) h map (fun _ b => by have := b.2; omega)
  have a := z.next o i205df0 rfl trivial
  have b := a.next o i205df4 rfl trivial
  have c := b.next o i205df7 rfl (by
    change StackSlot _ (StackPart sp)
    constructor
    · change Cell (r.state k).cpu.external (reg (stage r k) 4 - 8)
      rw [pos.ptr]; exact room.fst
    · change ∀ j < 8, StackPart sp (reg (stage r k) 4 - 8 + BitVec.ofNat 64 j)
      rw [pos.ptr]; exact covers room.fst)
  have ptr : reg (stage r (k+3)) 4 = sp-8 :=
    (c.model.regs 4).trans (congrArg (· - 8) pos.ptr)
  refine ⟨c.atPC,ptr,⟨c.flow.cell room.fst,?_⟩,room.rest.move (fun _ => c.flow.cell),?_,?_,c.flow,?_⟩
  · rw [c.read _ 64 room.fst.hi]
    change memLoad (memStore (r.state k).cpu.external (reg (stage r k) 4 - 8)
      (0x205dfc : Word)) (sp-8) 64 = _
    rw [pos.ptr]; exact memLoad_memStore _ _ (by decide) (by decide) _
  · rw [c.model.regs]
    change (((reg (stage r k) 13).setWidth 32).setWidth 64).setWidth 32 = _
    rw [pos.slot]
    exact (by decide : ∀ j : Fin 16, (((num j.val).setWidth 32).setWidth 64).setWidth 32 =
      BitVec.ofNat 32 j.val) who
  · rw [c.model.regs]
    change reg (stage r k) 15 + (reg (stage r k) 3 <<< 0) + 0 = _
    rw [pos.fromPtr,pos.idx,BitVec.shiftLeft_zero,show ∀ x : Word, x + 0 = x by simp]
  · intro t back
    refine ⟨back.ptr.trans (BitVec.sub_add_cancel _ _),?_,?_,?_,?_,?_⟩
    · rw [back.keep 5 (by decide) (by decide),c.model.regs]; exact pos.addr
    · rw [back.keep 3 (by decide) (by decide),c.model.regs]; exact pos.idx
    · rw [back.keep 13 (by decide) (by decide),c.model.regs]; exact pos.slot
    · rw [back.keep 14 (by decide) (by decide),c.model.regs]; exact pos.size
    · rw [back.keep 15 (by decide) (by decide),c.model.regs]; exact pos.fromPtr

theorem fault (o : Ordinary r) (h : Reached r k root 0x205dfc) (map : Direct.Mapped r k root)
    (ax : reg (stage r k) 0 = 0) :
    ∃ l, Reached r l root 0x205e64 ∧ reg (stage r l) 4 = reg (stage r k) 4 ∧
      reg (stage r l) 0 = eft ∧ Flow r k l (fun _ => False) := by
  have z := startPath (P := fun _ => False) h map (fun _ b => b.elim)
  have a := z.next o i205dfc rfl trivial
  have b := a.next o i205dff rfl rfl
  have c := b.next o i205e40 (by
    change (if (reg (stage r k) 0 &&& reg (stage r k) 0) == 0 then (0x205e40 : Word)
      else 0x205e01) = 0x205e40
    rw [ax]; rfl) trivial
  have d := c.next o i205e47 rfl trivial
  have e := d.next o i205e4c rfl trivial
  have f := e.next o i205e4e rfl rfl
  have g := f.next o i205e61 (by
    let w := ((1#32).setWidth 64).setWidth 32
    change (if !((w &&& w) == 0) then (0x205e61 : Word) else 0x205e50) = 0x205e61
    unfold w
    decide) trivial
  exact ⟨_,g.atPC,g.model.regs 4,g.model.regs 0,g.flow⟩

structure Read (r : KernelRun) (k l : Nat) (root sp : Word) (who : Fin 16)
    (src dst : Word) (n i : Nat) (b : BitVec 8) : Prop where
  cursor : Cursor r l sp who src n i
  flow : Flow r k l (fun a => a = dst + num i)
  out : memLoad (r.state l).cpu.external (dst + num i) 8 = b
  value : (reg (stage r l) 1).setWidth 8 = b
  dest : Reached r l root 0x205e26

private theorem direct (ok : Direct.Upper m pa) :
    (if ((pa >>> 32) &&& (pa >>> 32)) == 0 then pa else Direct.directOffset + pa)
      - Direct.directOffset = pa := by
  have nz : pa >>> 32 ≠ 0 := by
    intro he
    have eq := congrArg BitVec.toNat he
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at eq
    change pa.toNat / 2^32 = 0 at eq
    have := ok.lo
    omega
  rw [BitVec.and_self,ite_eq_right (by simpa only [beq_iff_eq] using nz),
    BitVec.add_comm,BitVec.add_sub_cancel]

private theorem narrow (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  rw [BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq]

theorem readArea (o : Ordinary r) (h : Reached r k root 0x205dfc) (map : Direct.Mapped r k root)
    (pos : Cursor r k sp who src n i) (top : Contains (r.state k).cpu.external sp dst)
    (buf : StringArea (r.state k).cpu.external dst n) (lt : i < n)
    (ax : reg (stage r k) 0 = pa) (ok : Direct.Upper (r.state k).cpu.external pa) :
    Read r k (k+11) root sp who src dst n i (memLoad (r.state k).cpu.external pa 8) := by
  have hi := buf.hi
  have bd := buf.addr lt
  have nz : reg (stage r k) 0 ≠ 0 := by
    rw [ax]
    intro e
    have lim := ok.lo
    rw [e] at lim
    change 2^32 ≤ 0 at lim
    omega
  have z := startPath (P := fun x => x = dst + num i) h map (by rintro _ rfl; omega)
  have a := z.next o i205dfc rfl trivial
  have b := a.next o i205dff rfl rfl
  have c := b.next o i205e01 (by
    change (if (reg (stage r k) 0 &&& reg (stage r k) 0) == 0 then (0x205e40 : Word)
      else 0x205e01) = 0x205e01
    rw [BitVec.and_self,ite_eq_right (by simpa only [beq_iff_eq] using nz)]) trivial
  have d := c.next o i205e04 rfl trivial
  have e := d.next o i205e08 rfl trivial
  have f := e.next o i205e12 rfl trivial
  have g := f.next o i205e15 rfl trivial
  have j := g.next o i205e18 rfl rfl
  let y := reg (stage r k) 0
  have addr : (if ((y >>> 32) &&& (y >>> 32)) == 0 then y else Direct.directOffset + y)
      - Direct.directOffset = pa := by unfold y; rw [ax]; exact direct ok
  have u := j.next o i205e1c rfl (by
    change Direct.Upper (r.state k).cpu.external
      ((if ((y >>> 32) &&& (y >>> 32)) == 0 then y else Direct.directOffset + y)
        - Direct.directOffset)
    rw [addr]; exact ok)
  have v := u.next o i205e1f rfl (by
    change Readable _ (reg (stage r k) 5 + 0xffffffffffffffd0) 8
    rw [pos.addr]
    have lim := top.hi
    exact ⟨top.writable.toBacked,fun j hj => .inl (by rw [Pipes.small_add (by omega)]; omega)⟩)
  have dest : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 64 +
      (reg (stage r k) 3 <<< 0) + 0 = dst + num i := by
    rw [pos.addr,top.value,pos.idx,BitVec.shiftLeft_zero,show ∀ x : Word, x + 0 = x by simp]
  have w := v.next o i205e23 rfl (by
    change WritableBytes _ (memLoad (r.state k).cpu.external
      (reg (stage r k) 5 + 0xffffffffffffffd0) 64 + (reg (stage r k) 3 <<< 0) + 0) 1 _
    rw [dest]
    refine ⟨(buf.writable lt).toBacked,by omega,?_⟩
    intro t ht
    rw [show t = 0 by omega]; exact BitVec.add_zero _)
  have value : (reg (stage r (k+11)) 1).setWidth 8 = memLoad (r.state k).cpu.external pa 8 := by
    rw [w.model.regs]
    change ((memLoad (r.state k).cpu.external
      ((if ((y >>> 32) &&& (y >>> 32)) == 0 then y else Direct.directOffset + y)
        - Direct.directOffset) 8).setWidth 64).setWidth 8 = _
    rw [addr,narrow]
  refine ⟨⟨(w.model.regs 4).trans pos.ptr,?_,(w.model.regs 3).trans pos.idx,
    (w.model.regs 13).trans pos.slot,(w.model.regs 14).trans pos.size,
    (w.model.regs 15).trans pos.fromPtr⟩,w.flow,?_,value,w.atPC⟩
  · rw [w.model.regs]; exact pos.addr
  · rw [w.read _ 8 (by omega)]
    change memLoad (memStore (r.state k).cpu.external
      (memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 64 +
        (reg (stage r k) 3 <<< 0) + 0)
      (((memLoad (r.state k).cpu.external
      ((if ((y >>> 32) &&& (y >>> 32)) == 0 then y else Direct.directOffset + y)
        - Direct.directOffset) 8).setWidth 64).setWidth 8)) (dst + num i) 8 = _
    rw [dest,addr,narrow]; exact memLoad_memStore _ _ (by decide) (by decide) _

private def zeroValue (x : BitVec 8) (rax : Word) : Word :=
  mergeGPR 8 (if (x &&& x) == 0 then 1#8 else 0#8)
    (((rax.setWidth 32) ^^^ (rax.setWidth 32)).setWidth 64)

private theorem zeroBranch (x : BitVec 8) (rax : Word) :
    (((zeroValue x rax).setWidth 32 &&& (zeroValue x rax).setWidth 32) == 0) =
    decide (x ≠ 0) := by
  unfold zeroValue
  simp only [BitVec.xor_self,BitVec.and_self]
  by_cases e : x = 0
  · subst x; rfl
  · rw [ite_eq_right (by simpa only [beq_iff_eq] using e),decide_eq_true e]; rfl

theorem numVal (lt : i < 2^64) : (num i).toNat = i := by
  rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

theorem advance (o : Ordinary r) (h : Reached r k root 0x205e26)
    (map : Direct.Mapped r k root) (pos : Cursor r k sp who src n i)
    (val : (reg (stage r k) 1).setWidth 8 = b) (lt : i < n) (lim : n < 2^64) :
    ∃ l, Flow r k l (fun _ => False) ∧ reg (stage r l) 4 = sp ∧
      ((b = 0 ∧ Reached r l root 0x205e64 ∧ reg (stage r l) 0 = num i) ∨
       (b ≠ 0 ∧ ((i+1 = n ∧ Reached r l root 0x205e64 ∧ reg (stage r l) 0 = einval) ∨
         (i+1 < n ∧ Reached r l root 0x205df0 ∧ Cursor r l sp who src n (i+1))))) := by
  have z := startPath (P := fun _ => False) h map (fun _ bad => bad.elim)
  have a := z.next o i205e26 rfl trivial
  have c := a.next o i205e28 rfl trivial
  have d := c.next o i205e2a rfl rfl
  have e := d.next o i205e2d rfl rfl
  have f := e.next o i205e31 rfl trivial
  have g := f.next o i205e33 rfl rfl
  let ans := zeroValue ((reg (stage r k) 1).setWidth 8) (reg (stage r k) 0)
  have branch : (((ans.setWidth 32) &&& (ans.setWidth 32)) == 0) = decide (b ≠ 0) := by
    unfold ans
    rw [val,zeroBranch]
  by_cases zero : b = 0
  · have j := g.next o i205e35 (by
      change (if (((ans.setWidth 32) &&& (ans.setWidth 32)) == 0)
        then (0x205e50 : Word) else 0x205e35) = 0x205e35
      rw [branch,decide_eq_false (not_not_intro zero)]; rfl) trivial
    have end' := j.next o i205e61 rfl trivial
    refine ⟨_,end'.flow,(end'.model.regs 4).trans pos.ptr,.inl ⟨zero,end'.atPC,?_⟩⟩
    rw [end'.model.regs]
    change (if (((reg (stage r k) 1).setWidth 8 &&& (reg (stage r k) 1).setWidth 8) == 0)
      then reg (stage r k) 3 else reg (stage r k) 12) = _
    rw [val,zero,pos.idx]; rfl
  · have j := g.next o i205e50 (by
      change (if (((ans.setWidth 32) &&& (ans.setWidth 32)) == 0)
        then (0x205e50 : Word) else 0x205e35) = 0x205e50
      rw [branch,decide_eq_true zero]; rfl) trivial
    have x := j.next o i205e53 rfl trivial
    have y := x.next o i205e56 rfl rfl
    have flag : condHolds 4 (cmpSpec (reg (stage r k) 14) (reg (stage r k) 3 + 1)) =
        decide (i+1 = n) := by
      rw [cc_eq,pos.size,pos.idx,num_inc,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
        ←BitVec.toNat_inj,numVal lim,numVal (by omega)]
      exact eq_comm
    by_cases last : i+1 = n
    · have u := y.next o i205e58 (by
        change (if !(condHolds 4 (cmpSpec (reg (stage r k) 14) (reg (stage r k) 3 + 1)))
          then (0x205df0 : Word) else 0x205e58) = 0x205e58
        rw [flag,decide_eq_true last]; rfl) trivial
      have w := u.next o i205e5f rfl trivial
      exact ⟨_,w.flow,(w.model.regs 4).trans pos.ptr,
        .inr ⟨zero,.inl ⟨last,w.atPC,w.model.regs 0⟩⟩⟩
    · refine ⟨_,y.flow,(y.model.regs 4).trans pos.ptr,
        .inr ⟨zero,.inr ⟨by omega,y.dest ?_,?_⟩⟩⟩
      · change (if !(condHolds 4 (cmpSpec (reg (stage r k) 14) (reg (stage r k) 3 + 1)))
          then (0x205df0 : Word) else 0x205e58) = 0x205df0
        rw [flag,decide_eq_false last]; rfl
      · refine ⟨(y.model.regs 4).trans pos.ptr,?_,?_,(y.model.regs 13).trans pos.slot,
          (y.model.regs 14).trans pos.size,(y.model.regs 15).trans pos.fromPtr⟩
        · rw [y.model.regs]; exact pos.addr
        · rw [y.model.regs]
          change reg (stage r k) 3 + 1 = _
          rw [pos.idx,num_inc]

end StringCopy

end RamfsPath
end JobChannel.HTTPS.Agent.Low
