import Harness.Proofs.VmHugeScanSpec
import Harness.Proofs.VmMmapCapacity
import Harness.Proofs.VmMunmapHugeCheck
import Harness.Proofs.HugeLookup
import Harness.Proofs.VmHugeGrowth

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

open Kernel.Spec.PageTable

theorem hugeScanPad (o : Ordinary r) (h : Here r k root p)
    (bs : Slice p [0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00]) : Keep r k root (p+8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest (p+8)
    (nop_m_effect_step p [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact p [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.dest.pc bs rfl rfl
  exact keep h.bank (Fetched.keep edge o
    (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl))

structure HugeScanRegs (r : KernelRun) (k l : Nat) (slot : Fin 16) (sp ret : Word) (j n c : Nat) : Prop where
  frame : MmapFrame r k l slot sp ret
  bx : R r l 3 = hugeVaAt (j+1)
  count : R r l 14 = num (0x200000*c)
  size : R r l 13 = num (0x200000*n)
  stop : R r l 15 = hugeVaAt (Hybrid.hugePages slot)

theorem hugeScanInit (o : Ordinary r) (a : AnonArgs r k l root 0x20b9a4 slot sp ret)
    (low : ret.toNat < 2^32) (nz : R r k 2 ≠ 0) (cap : R r l 0 = num (hugeBytes slot))
    (endVA : R r l 15 = num (hugeBytes slot) + 0x200000000) (start : R r l 3 = 0x200000000) :
    let n := hugeCount (R r k 2)
    (hugeNoFit (M r k) slot n (Hybrid.hugePages slot) ∧
      ∃ m, Returned r k m root ret sp noMemory (localStack sp)) ∨
    (Walk r k (l+11) root 0x20b9e0 (localStack sp) ∧ HugeScanRegs r k (l+11) slot sp ret 0 n 0 ∧
      0 < n ∧ n ≤ Hybrid.hugePages slot) := by
  dsimp only
  have b : Put r l root 0x20b9a7 1 (R r l 0) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xc1 (by decide) rfl bytes20b9a4)
  have d : Put r (l+1) root 0x20b9ae 0 noMemory := put b.atEnd.bank
    (Trap.mov64Imm32Step o b.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff4 bytes20b9a7)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o d.atEnd.dest 0x4c 0xe9 (by decide) rfl bytes20b9ae
  have e : Keep r (l+2) root 0x20b9b1 := keep d.atEnd.bank cmp
  have bound := hugeBound slot
  have big : cc (stage r (l+3)) 2 = decide (hugeBytes slot < (R r k 2).toNat) := by
    change flags _ = cmpSpec (R r (l+2) 1) (R r (l+2) 13) at hf
    rw [cc,hf,condHolds_2,Refine.cmpSpec_CF,d.other 1 (by decide),b.val,cap,d.other 13 (by decide),
      b.other 13 (by decide),a.len,Transfer.wordNat (by omega)]
  have pre := (b.trail.trans d.trail).trans e.trail
  by_cases bigLen : hugeBytes slot < (R r k 2).toNat
  · have f : Keep r (l+3) root 0x20ba75 := keep e.atEnd.bank
      (cond32 o e.atEnd.dest 2 0xbe true (big.trans (decide_eq_true bigLen)) bytes20b9b1 (by decide))
    have mid := pre.trans f.trail
    refine .inl ⟨?_,_,mmapReturn o f.atEnd (a.trail.after mid)
      (by rw [f.regs,e.regs,d.other 4 (by decide),b.other 4 (by decide),a.ptr])
      (a.words.above (Above.plain mid.below)) low (by rw [f.regs,e.regs,d.val])⟩
    intro i hi
    rw [←(Hybrid.user_huge_bytes slot).1] at bigLen
    unfold hugeCount at hi
    unfold hugePageSize at bigLen
    omega
  obtain ⟨rounded,pos,bd⟩ := hugeRound (s := slot) nz (by omega)
  have f : Keep r (l+3) root 0x20b9b7 := keep e.atEnd.bank
    (cond32 o e.atEnd.dest 2 0xbe false (big.trans (decide_eq_false bigLen)) bytes20b9b1 (by decide))
  have eq (x : BitVec 5) (h0 : x ≠ 0) (h1 : x ≠ 1) : R r (l+4) x = R r l x := by
    rw [f.regs,e.regs,d.other x h0,b.other x h1]
  obtain ⟨cmp',hf'⟩ := Channel.cmp64RRStep o f.atEnd.dest 0x49 0xdf (by decide) rfl bytes20b9b7
  have g : Keep r (l+4) root 0x20b9ba := keep f.atEnd.bank cmp'
  have more : cc (stage r (l+5)) 6 = false := by
    change flags _ = cmpSpec (R r (l+4) 15) (R r (l+4) 3) at hf'
    rw [cc,hf',anonLE,eq 15 (by decide) (by decide),endVA,eq 3 (by decide) (by decide),start,
      show (num (hugeBytes slot) + 0x200000000).toNat = hugeVaBase + hugeBytes slot from hugeEndNat slot]
    apply decide_eq_false
    change ¬0x200000000 + hugeBytes slot ≤ 0x200000000
    omega
  have t : Keep r (l+5) root 0x20b9c0 := keep g.atEnd.bank
    (cond32 o g.atEnd.dest 6 0xb5 false more bytes20b9ba (by decide))
  have u : Put r (l+6) root 0x20b9c7 13 (R r (l+6) 13 + 0x1fffff) := put t.atEnd.bank
    (hugeAddImm o t.atEnd.dest 0x49 0xc5 0x1fffff (by decide) rfl rfl bytes20b9c0)
  have v : Put r (l+7) root 0x20b9ce 13 (R r (l+7) 13 &&& 0xffffffffffe00000) := put u.atEnd.bank
    (Trap.and64Imm32Step o u.atEnd.dest 0x49 0xe5 0xffe00000 (by decide) rfl rfl bytes20b9c7)
  have x : Put r (l+8) root 0x20b9d5 3 (R r (l+8) 3 + 0x200000) := put v.atEnd.bank
    (hugeAddImm o v.atEnd.dest 0x48 0xc3 0x200000 (by decide) rfl rfl bytes20b9ce)
  have y : Put r (l+9) root 0x20b9d8 14 0 := put x.atEnd.bank
    (Channel.xor32SelfRexStep o x.atEnd.dest 0x45 0xf6 (by decide) rfl rfl bytes20b9d5)
  have z := hugeScanPad o y.atEnd bytes20b9d8
  have mid := (((pre.trans f.trail).trans g.trail).trans t.trail).trans
    ((((u.trail.trans v.trail).trans x.trail).trans y.trail).trans z.trail)
  have regs (j : BitVec 5) (v0 : j ≠ 0) (v1 : j ≠ 1) (v3 : j ≠ 3) (v13 : j ≠ 13) (v14 : j ≠ 14) :
      R r (l+11) j = R r l j := by
    rw [z.regs,y.other j v14,x.other j v3,v.other j v13,u.other j v13,t.regs,g.regs,eq j v0 v1]
  refine .inr ⟨⟨z.atEnd,a.trail.after mid⟩,⟨a.toMmapFrame.move mid ?_ ?_,?_,?_,?_,?_⟩,pos,bd⟩
  · exact regs 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact regs 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [z.regs,y.other 3 (by decide),x.val,v.other 3 (by decide),u.other 3 (by decide),t.regs,g.regs,
      eq 3 (by decide) (by decide),start]; rfl
  · rw [z.regs,y.val]; rfl
  · rw [z.regs,y.other 13 (by decide),x.other 13 (by decide),v.val,u.val,t.regs,g.regs,
      eq 13 (by decide) (by decide),a.len]; exact rounded
  · rw [regs 15 (by decide) (by decide) (by decide) (by decide) (by decide),endVA]; exact hugeVaStop slot

end VmClock
end JobChannel.HTTPS.Agent.Low
