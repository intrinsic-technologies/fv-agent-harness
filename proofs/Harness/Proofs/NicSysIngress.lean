import Harness.Proofs.NicSysRxCheck

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

variable {e : Completion} {f : ByteArray} {status : B}

def rxOffset (e : Completion) := (e.slotId.setWidth 32 <<< 11).setWidth 64
def rxBuffer (e : Completion) := dmaBase + rxOffset e + 0x10000
def rxFrame (e : Completion) := dmaBase + rxOffset e + e.offset + 0x10000
def complete (status : B) := decide (~~~status &&& 0xc000000 = 0)

theorem rxBounds (ok : Valid e) : (rxBuffer e).toNat < 2^32 ∧
    Dma (rxFrame e) ∧ (rxFrame e).toNat + e.count.toNat ≤ 0x1630000 := by
  have lt := ok.1
  have fit := ok.2.2
  have off : (rxOffset e).toNat = e.slotId.toNat * 2048 := by
    unfold rxOffset
    rw [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := e.slotId.toNat) (by omega),Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have base : (dmaBase + rxOffset e).toNat = 0x1600000 + e.slotId.toNat * 2048 := by
    rw [BitVec.toNat_add,off,show dmaBase.toNat = 0x1600000 from rfl,Nat.mod_eq_of_lt (by omega)]
  have po : (dmaBase+rxOffset e+e.offset).toNat = 0x1600000 + e.slotId.toNat*2048 + e.offset.toNat := by
    rw [BitVec.toNat_add,base,Nat.mod_eq_of_lt (by omega)]
  have pa : (rxFrame e).toNat = 0x1600000 + e.slotId.toNat*2048 + e.offset.toNat+0x10000 := by
    unfold rxFrame
    rw [BitVec.toNat_add,po,show (0x10000 : Word).toNat = 0x10000 from rfl,Nat.mod_eq_of_lt (by omega)]
  unfold rxBuffer Dma
  rw [BitVec.toNat_add,base,show (0x10000 : Word).toNat = 0x10000 from rfl,Nat.mod_eq_of_lt (by omega)]
  omega

structure RxLocal (r : KernelRun) (k : Nat) (proc buf len sp : Word) : Prop where
  limit : D r k (sp-56) 64 = len
  src : D r k (sp-64) 64 = proc
  dst : D r k (sp-72) 64 = buf

theorem saveRx (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x20977a) (b : Body r k root sp ret) (args : Args r k proc buf len)
    (z : FieldsRead r k e) :
    Reached r (k+3) root 0x209786 ∧ Body r (k+3) root sp ret ∧ Trace r k (k+3) (StackPart sp) ∧
      FieldsRead r (k+3) e ∧ RxLocal r (k+3) proc buf len sp := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have room := b.room
  have ⟨spLo,spHi⟩ := room
  have off56 : (sp-56).toNat = sp.toNat - 56 := room.off 56 (by decide)
  have off64 : (sp-64).toNat = sp.toNat - 64 := room.off 64 (by decide)
  have off72 : (sp-72).toNat = sp.toNat - 72 := room.off 72 (by decide)
  have s20977a := op20977a o h (a := sp-56)
    (by rw [b.bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr h (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s20977e := op20977e o s20977a.dest (a := sp-64)
    (by rw [s20977a.regs 5,b.bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr s20977a.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s209782 := op209782 o s20977e.dest (a := sp-72)
    (by rw [s20977e.regs 5,s20977a.regs 5,b.bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr s20977e.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have walk : Trace r k (k+3) (StackPart sp) := by
    apply ((s20977a.trace.join s20977e.trace).join s209782.trace).allow
    unfold fields StackPart
    omega
  have same (j : BitVec 5) : R r (k+3) j = R r k j := by
    rw [s209782.regs j,s20977e.regs j,s20977a.regs j]
  refine ⟨s209782.dest,b.next o walk stackOk ((same 4).trans b.ptr) ((same 5).trans b.bp),walk,
    ⟨(same 13).trans z.cq,(same 14).trans z.idx,(same 3).trans z.size,(same 1).trans z.off,
      (same 0).trans z.hd⟩,?_,?_,?_⟩
  · refine ((s20977e.trace.join s209782.trace).load o _ _ (by omega) ?_).trans
      ((s20977a.load (by omega) (by decide) (by decide)).trans args.2.2)
    intro x hx e; unfold fields at hx e; omega
  · refine (s209782.trace.load o _ _ (by omega) ?_).trans
      ((s20977e.load (by omega) (by decide) (by decide)).trans ((s20977a.regs 7).trans args.1))
    intro x hx e; unfold fields at hx e; omega
  · rw [s209782.load (by omega) (by decide) (by decide),s20977e.regs,s20977a.regs,args.2.1]

structure RxRegs (r : KernelRun) (k : Nat) (root sp ret : Word) (e : Completion) : Prop where
  body : Body r k root sp ret
  idx : R r k 14 = e.slotId
  cq : R r k 13 = 0x1605000

structure CheckedRx (r : KernelRun) (k : Nat) (root sp ret proc buf len : Word) (e : Completion)
    (status : B) (allowed : Bool) : Prop where
  regs : RxRegs r k root sp ret e
  locals : RxLocal r k proc buf len sp
  frame : R r k 12 = rxFrame e
  size : R r k 3 = e.count
  flag : R r k 15 = boolWord (complete status)
  passed : R r k 0 = boolWord allowed

theorem ingress (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209786) (b : Body r k root sp ret)
    (z : FieldsRead r k e) (locals : RxLocal r k proc buf len sp) (ok : Valid e)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (cb : EthIngressCb r root cfg) :
    ∃ l f, Reached r l root 0x2097bd ∧ Trace r k l (StackPart sp) ∧
      PacketAt r (k+14) (rxFrame e) e.count f ∧ k+14 ≤ l ∧
      CheckedRx r l root sp ret proc buf len e (D r (k+1) (rxCompletion e.hd) 32) (allowedIngressFrame cfg f) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have room := b.room
  have bd := readyBound e.hd
  have limits := rxBounds ok
  let st := D r (k+1) (rxCompletion e.hd) 32
  have ⟨spLo,spHi⟩ := room
  have off56 : (sp-56).toNat = sp.toNat - 56 := room.off 56 (by decide)
  have off64 : (sp-64).toNat = sp.toNat - 64 := room.off 64 (by decide)
  have off72 : (sp-72).toNat = sp.toNat - 72 := room.off 72 (by decide)
  have off80 : (sp-80).toNat = sp.toNat - 80 := room.off 80 (by decide)
  have s209786 := op209786 o h
  have s209789 := op209789 o s209786.dest (a := rxCompletion e.hd) (by
    rw [s209786.other 13 (by decide),z.cq,s209786.val,z.hd,narrow _ (by decide : 32 ≤ 64),
      BitVec.shiftLeft_zero]
    exact BitVec.add_zero _)
    (env.live s209786.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  have s20978e := op20978e o s209789.dest
  have s209790 := op209790 o s20978e.dest
  obtain ⟨s209793,g209793⟩ := op209793 o s209790.dest
  have s209798 := op209798 o s209793.dest
  have s20979c := op20979c o s209798.dest
  have s20979f := op20979f o s20979c.dest
  have s2097a2 := op2097a2 o s20979f.dest
  have s2097a6 := op2097a6 o s2097a2.dest
  have flag : R r (k+6) 15 = boolWord (complete st) := by
    rw [s209798.val,s209793.regs 15,s209790.val,setWord,g209793,s209790.other 0 (by decide),
      s20978e.val,s209789.val,narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,
      narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]; rfl
  have delta : R r (k+8) 0 = rxOffset e := by
    rw [s20979f.val,s20979c.val,s209798.other 14 (by decide),s209793.regs 14,s209790.other 14 (by decide),
      s20978e.other 14 (by decide),s209789.other 14 (by decide),s209786.other 14 (by decide),z.idx,
      narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]; rfl
  have frame : R r (k+10) 12 = rxFrame e := by
    rw [s2097a6.val,s2097a2.val,delta,s20979f.other 1 (by decide),s20979c.other 1 (by decide),
      s209798.other 1 (by decide),s209793.regs 1,s209790.other 1 (by decide),s20978e.other 1 (by decide),
      s209789.other 1 (by decide),s209786.other 1 (by decide),z.off,
      BitVec.shiftLeft_zero,show rxOffset e + e.offset + (0 : Word) = rxOffset e + e.offset from BitVec.add_zero _]
    change rxOffset e + e.offset + (dmaBase+0x10000) = dmaBase + rxOffset e + e.offset + 0x10000
    rw [←BitVec.add_assoc,BitVec.add_comm _ dmaBase,BitVec.add_assoc dmaBase]
    simp only [BitVec.add_assoc]
  have s2097ad := op2097ad o s2097a6.dest
  have s2097b2 := op2097b2 o s2097ad.dest
  have s2097b5 := op2097b5 o s2097b2.dest
  obtain ⟨s2097b8,g2097b8⟩ := op2097b8 o s2097b5.dest (a := sp-80)
    (by rw [s2097b5.other 4 (by decide),s2097b2.other 4 (by decide),s2097ad.other 4 (by decide),
          s2097a6.other 4 (by decide),s2097a2.other 4 (by decide),s20979f.other 4 (by decide),
          s20979c.other 4 (by decide),s209798.other 4 (by decide),s209793.regs 4,s209790.other 4 (by decide),
          s20978e.other 4 (by decide),s209789.other 4 (by decide),s209786.other 4 (by decide),b.ptr,BitVec.sub_sub]; rfl)
    (env.cell s2097b5.dest (by unfold DriverPC; decide) (sp-80) (by omega) (by omega))
  have init := ((((((((((((s209786.trace.trans s209789.trace).trans s20978e.trace).trans s209790.trace).trans s209793.trace).trans s209798.trace).trans s20979c.trace).trans s20979f.trace).trans s2097a2.trace).trans s2097a6.trace).trans s2097ad.trace).trans s2097b2.trace).trans s2097b5.trace)
  obtain ⟨j,f,pkt,back⟩ := cb.run (sp := sp-80) (ret := 0x2097bd) (frame := rxFrame e) (len := e.count)
    s2097b8.dest ⟨s2097b8.ptr,s2097b8.top,cbRoom deep room,by decide⟩
    ((s2097b8.regs 7 (by decide)).trans ((s2097b5.other 7 (by decide)).trans ((s2097b2.other 7 (by decide)).trans (s2097ad.val))))
    ((s2097b8.regs 6 (by decide)).trans ((s2097b5.other 6 (by decide)).trans ((s2097b2.val).trans (((s2097ad.other 12 (by decide)).trans (frame))))))
    ((s2097b8.regs 2 (by decide)).trans ((s2097b5.val).trans (((s2097b2.other 3 (by decide)).trans ((s2097ad.other 3 (by decide)).trans ((s2097a6.other 3 (by decide)).trans ((s2097a2.other 3 (by decide)).trans ((s20979f.other 3 (by decide)).trans ((s20979c.other 3 (by decide)).trans ((s209798.other 3 (by decide)).trans ((s209793.regs 3).trans ((s209790.other 3 (by decide)).trans ((s20978e.other 3 (by decide)).trans ((s209789.other 3 (by decide)).trans ((s209786.other 3 (by decide)).trans (z.size))))))))))))))))
    limits.2.1 limits.2.2
  have work := (init.beforeStep g2097b8).afterStep back.trace
  have walk : Trace r k j (StackPart sp) := work.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega)
  have below : Trace r k j (ScratchBelow sp) :=
    work.allow (by intro x hx; left; unfold octets at hx; unfold StackPart; omega)
  exact ⟨j,f,back.dest,walk,pkt,back.trace.order,
    ⟨b.callback o walk stackOk back.stack (back.saved.bp.trans ((s2097b8.regs 5 (by decide)).trans ((s2097b5.other 5 (by decide)).trans ((s2097b2.other 5 (by decide)).trans ((s2097ad.other 5 (by decide)).trans ((s2097a6.other 5 (by decide)).trans ((s2097a2.other 5 (by decide)).trans ((s20979f.other 5 (by decide)).trans ((s20979c.other 5 (by decide)).trans ((s209798.other 5 (by decide)).trans ((s209793.regs 5).trans ((s209790.other 5 (by decide)).trans ((s20978e.other 5 (by decide)).trans ((s209789.other 5 (by decide)).trans ((s209786.other 5 (by decide)).trans (b.bp)))))))))))))))),
      back.saved.r14.trans ((s2097b8.regs 14 (by decide)).trans ((s2097b5.other 14 (by decide)).trans ((s2097b2.other 14 (by decide)).trans ((s2097ad.other 14 (by decide)).trans ((s2097a6.other 14 (by decide)).trans ((s2097a2.other 14 (by decide)).trans ((s20979f.other 14 (by decide)).trans ((s20979c.other 14 (by decide)).trans ((s209798.other 14 (by decide)).trans ((s209793.regs 14).trans ((s209790.other 14 (by decide)).trans ((s20978e.other 14 (by decide)).trans ((s209789.other 14 (by decide)).trans ((s209786.other 14 (by decide)).trans (z.idx))))))))))))))),
      back.saved.r13.trans ((s2097b8.regs 13 (by decide)).trans ((s2097b5.other 13 (by decide)).trans ((s2097b2.other 13 (by decide)).trans ((s2097ad.other 13 (by decide)).trans ((s2097a6.other 13 (by decide)).trans ((s2097a2.other 13 (by decide)).trans ((s20979f.other 13 (by decide)).trans ((s20979c.other 13 (by decide)).trans ((s209798.other 13 (by decide)).trans ((s209793.regs 13).trans ((s209790.other 13 (by decide)).trans ((s20978e.other 13 (by decide)).trans ((s209789.other 13 (by decide)).trans ((s209786.other 13 (by decide)).trans (z.cq)))))))))))))))⟩,
    ⟨(localKept o room below (sp-56) 64 (by omega) (by omega)).trans locals.limit,
      (localKept o room below (sp-64) 64 (by omega) (by omega)).trans locals.src,
      (localKept o room below (sp-72) 64 (by omega) (by omega)).trans locals.dst⟩,
    back.saved.r12.trans ((s2097b8.regs 12 (by decide)).trans ((s2097b5.other 12 (by decide)).trans ((s2097b2.other 12 (by decide)).trans ((s2097ad.other 12 (by decide)).trans (frame))))),
    back.saved.bx.trans ((s2097b8.regs 3 (by decide)).trans ((s2097b5.other 3 (by decide)).trans ((s2097b2.other 3 (by decide)).trans ((s2097ad.other 3 (by decide)).trans ((s2097a6.other 3 (by decide)).trans ((s2097a2.other 3 (by decide)).trans ((s20979f.other 3 (by decide)).trans ((s20979c.other 3 (by decide)).trans ((s209798.other 3 (by decide)).trans ((s209793.regs 3).trans ((s209790.other 3 (by decide)).trans ((s20978e.other 3 (by decide)).trans ((s209789.other 3 (by decide)).trans ((s209786.other 3 (by decide)).trans (z.size))))))))))))))),
    back.saved.r15.trans ((s2097b8.regs 15 (by decide)).trans ((s2097b5.other 15 (by decide)).trans ((s2097b2.other 15 (by decide)).trans ((s2097ad.other 15 (by decide)).trans ((s2097a6.other 15 (by decide)).trans ((s2097a2.other 15 (by decide)).trans ((s20979f.other 15 (by decide)).trans ((s20979c.other 15 (by decide)).trans (flag))))))))),back.val⟩

end JobChannel.HTTPS.Agent.Low.NicSys
