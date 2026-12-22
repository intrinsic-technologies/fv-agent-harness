import Harness.Proofs.HugeMapCheck
import Harness.Proofs.HugeMapAllocate

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem hugeMapTable (o : Ordinary r) (h : Here r k root 0x2079c6)
    (row : HugeData slot (M r k)) (idx : HugeMapIndex r k slot i sp) :
    Walk r k (k+8) root 0x2079f0 noWrite ∧ HugeMapRegs r (k+8) slot i sp := by
  have a : Put r k root 0x2079ce 0 (c6iMetalLayout.slotPml4 slot) := by
    rw [←row.slotPml4]
    exact put h.bank (Dispatch.load64Step o h.dest 0x48 (by decide) 0
      (.abs (some 1) 3 0x20d120) (by decide) rfl rfl bytes2079c6
      (by change (R r k 1 <<< 3) + 0x20d120 = _; rw [idx.cx]) row.pml4Read)
  have b : Put r (k+1) root 0x2079d5 2 (R r (k+1) 0 + 0x23000) := put a.atEnd.bank
    (Channel.lea64Step o a.atEnd.dest 0x48 (by decide) 2 (.base 0 (.d32 0x23000)) (by decide)
      rfl rfl bytes2079ce)
  have c : Put r (k+2) root 0x2079d8 8 (R r (k+2) 2) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x49 0xd0 (by decide) rfl bytes2079d5)
  have d : Put r (k+3) root 0x2079dc 8 (R r (k+3) 8 >>> 32) := put c.atEnd.bank
    (Trap.shr64Imm8Step o c.atEnd.dest 0x49 0xe8 32 (by decide) rfl rfl bytes2079d8).1
  have e : Put r (k+4) root 0x2079e6 14 0xffff800000023000 := put d.atEnd.bank
    (Dispatch.mov64Imm64Step o d.atEnd.dest 0x49 0xbe (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000023000 bytes2079dc)
  have f : Put r (k+5) root 0x2079e9 14 (R r (k+5) 14 + R r (k+5) 0) :=
    put e.atEnd.bank (hugeAdd o e.atEnd.dest 0x49 0xc6 (by decide) rfl bytes2079e6)
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o f.atEnd.dest 0x4d 0xc0 (by decide) rfl rfl bytes2079e9
  have g : Keep r (k+6) root 0x2079ec := keep f.atEnd.bank test
  have z : cc (stage r (k+7)) 4 = true := by
    change cc _ 4 = decide (R r (k+6) 8 = 0) at hz
    rw [hz,f.other 8 (by decide),e.other 8 (by decide),d.val,c.val,b.val,a.val,hugeTableLow]
    rfl
  have m : Put r (k+7) root 0x2079f0 14
      (if cc (stage r (k+7)) 4 then R r (k+7) 2 else R r (k+7) 14) :=
    put g.atEnd.bank (hugeCmov o g.atEnd.dest 4 0x4c 0xf2 (by decide) rfl bytes2079ec)
  have saved (j : BitVec 5) (ax : j ≠ 0) (dx : j ≠ 2) (r8 : j ≠ 8) (r14 : j ≠ 14) :
      R r (k+8) j = R r k j := by
    rw [m.other j r14,g.regs,f.other j r14,e.other j r14,d.other j r8,c.other j r8,b.other j dx,
      a.other j ax]
  have tr := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans
    (((e.trail.trans f.trail).trans g.trail).trans m.trail)
  refine ⟨⟨m.atEnd,tr⟩,
    (saved 4 (by decide) (by decide) (by decide) (by decide)).trans idx.ptr,
    (saved 1 (by decide) (by decide) (by decide) (by decide)).trans idx.cx,
    (saved 3 (by decide) (by decide) (by decide) (by decide)).trans idx.bx,
    (saved 6 (by decide) (by decide) (by decide) (by decide)).trans idx.si,
    (saved 7 (by decide) (by decide) (by decide) (by decide)).trans idx.di,?_⟩
  rw [m.val,z,ite_eq_left rfl,g.regs,f.other 2 (by decide),e.other 2 (by decide),d.other 2 (by decide),
    c.other 2 (by decide),b.val,a.val]

theorem hugeMapProbe (o : Ordinary r) (h : Here r k root 0x207960)
    (di : R r k 7 = proc slot) (si : R r k 6 = hugeVaAt i) (data : HugeMapData r k root slot i) :
    Walk r k (k+30) root (if hugeAbsent (M r k) slot i then 0x2079f7 else 0x207a56) noWrite ∧
    HugeMapRegs r (k+30) slot i (R r k 4) := by
  have lt := Nat.lt_of_lt_of_le data.lt (Hybrid.hugePages_le slot)
  obtain ⟨a,size,idx⟩ := hugeMapSize o h (Nat.le_of_lt lt) di si data.row
  obtain ⟨b,ix⟩ := hugeMapCheck o a.atEnd data.lt size idx
  have hd := a.trail.trans b.trail
  have row := data.row.preserve (mem' := M r (k+20)) (fun x hx => hd.below x (by omega))
  obtain ⟨c,regs⟩ := hugeMapTable o b.atEnd row ix
  have tr := hd.trans c.trail
  obtain ⟨rd,same⟩ := moveHugePde tr lt data.rd (fun _ _ z => z)
  have oneByte : Backed (M r (k+28)) (hugePde slot i) 1 :=
    ⟨rd.lo,by have := rd.hi; omega,fun j hj => rd.live j (by omega)⟩
  have addr : R r (k+28) 14 + (R r (k+28) 3 <<< 3) + 0 = hugePde slot i := by
    rw [regs.r14,regs.bx]
    exact hugePdeIndex slot i
  obtain ⟨test,hz⟩ := Channel.testMem8Imm8RexStep o c.atEnd.dest 0x41 (by decide)
    (.sib 14 (some 3) 3 .none) (by decide) rfl rfl 1 bytes2079f0 addr oneByte
  have d : Keep r (k+28) root 0x2079f5 := keep c.atEnd.bank test
  have fl : cc (stage r (k+29)) 5 = !(decide (hugeAbsent (M r k) slot i)) := by
    change Z r (k+29) = decide (hugeAbsent (M r (k+28)) slot i) at hz
    rw [neBit,hz]
    exact congrArg Bool.not (by rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; exact same)
  have e : Keep r (k+29) root (if hugeAbsent (M r k) slot i then 0x2079f7 else 0x207a56) := by
    have br := keep d.atEnd.bank (cond8 o d.atEnd.dest 5 0x5f _ fl bytes2079f5 (by decide))
    by_cases miss : hugeAbsent (M r k) slot i
    · rw [ite_eq_left miss]; rw [decide_eq_true miss] at br; exact br
    · rw [ite_eq_right miss]; rw [decide_eq_false miss] at br; exact br
  refine ⟨⟨e.atEnd,(tr.trans d.trail).trans e.trail⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [e.regs,d.regs,regs.ptr]
  · rw [e.regs,d.regs,regs.cx]
  · rw [e.regs,d.regs,regs.bx]
  · rw [e.regs,d.regs,regs.si]
  · rw [e.regs,d.regs,regs.di]
  · rw [e.regs,d.regs,regs.r14]

end VmClock
end JobChannel.HTTPS.Agent.Low
