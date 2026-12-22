import Harness.Proofs.VmHugeScanCheck
import Harness.Proofs.VmHugeFound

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

theorem hugeScanSearch {l j c : Nat} (o : Ordinary r) (h : Here r l root 0x20b9e0)
    (room : Room sp 104) (tr : Trail r k l (localStack sp))
    (s : HugeScanRegs r k l slot sp ret j n c) (state : HugeScanning (M r k) slot j n c)
    (data : HugeGrowData r k root slot 0 (Hybrid.hugePages slot))
    (hi : n ≤ Hybrid.hugePages slot) (low : ret.toNat < 2^32) :
    (hugeNoFit (M r k) slot n (Hybrid.hugePages slot) ∧
      ∃ m, Returned r k m root ret sp noMemory (localStack sp)) ∨
    ∃ m i, HugeFound r k m root slot sp ret i n := by
  have ge := state.lo
  have bd := state.hi
  obtain ⟨a,s',ax⟩ := hugeScanProbe o h room tr s (data.page j (Nat.zero_le _) bd)
  obtain ⟨b,s''⟩ := hugeScanCheck o a.atEnd s' ax state.lt hi
  have prior := a.trail.after b.trail
  by_cases matchLen : hugeNextCount (M r k) slot j c = n
  · rw [ite_eq_left matchLen] at b
    have sum : j+1-n+n = j+1 := by
      unfold hugeNextCount at matchLen
      split at matchLen <;> omega
    refine .inr ⟨_,_,state.found matchLen,⟨b.atEnd,prior⟩,s''.frame,?_,s''.size⟩
    rw [sum,s''.bx]
  rw [ite_eq_right matchLen] at b
  obtain ⟨miss,next⟩ := state.missed matchLen
  obtain ⟨d,regs⟩ := hugeScanAdvance o b.atEnd s'' bd
  by_cases more : j+1 < Hybrid.hugePages slot
  · rw [ite_eq_left more] at d
    exact hugeScanSearch o d.atEnd room (prior.after d.trail) regs (next more) data hi low
  rw [ite_eq_right more] at d
  have t : Keep r (l+50) root 0x20ba6e := keep d.atEnd.bank
    (jump8 o d.atEnd.dest 0x52 bytes20ba1a (by decide))
  have u : Put r (l+51) root 0x20ba75 0 noMemory := put t.atEnd.bank
    (Trap.mov64Imm32Step o t.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff4 bytes20ba6e)
  rw [show j+1 = Hybrid.hugePages slot by omega] at miss
  have back := t.trail.trans u.trail
  exact .inl ⟨miss,_,mmapReturn o u.atEnd (prior.after (d.trail.trans back))
    (by rw [u.other 4 (by decide),t.regs,regs.frame.ptr])
    (regs.frame.words.above (Above.plain back.below)) low u.val⟩
termination_by Hybrid.hugePages slot - j
decreasing_by omega

def HugeSearchResult (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp ret : Word) (n : Nat) :=
  (hugeNoFit (M r k) s n (Hybrid.hugePages s) ∧ Returned r k l root ret sp noMemory (localStack sp)) ∨
  ∃ i, HugeFirstMapping r k l root s sp ret i n

end VmClock
open VmClock Kernel.Spec.PageTable

theorem sys_mmap_huge_search (o : Ordinary r) (args : AnonArgs r k l root 0x20b9a4 slot sp ret)
    (room : Room sp 168) (low : ret.toNat < 2^32) (nz : R r k 2 ≠ 0)
    (cap : R r l 0 = num (hugeBytes slot)) (endVA : R r l 15 = num (hugeBytes slot) + 0x200000000)
    (start : R r l 3 = 0x200000000)
    (data : hugeCount (R r k 2) ≤ Hybrid.hugePages slot → HugeGrowData r k root slot 0 (Hybrid.hugePages slot)) :
    ∃ m, HugeSearchResult r k m root slot sp ret (hugeCount (R r k 2)) := by
  rcases hugeScanInit o args low nz cap endVA start with ⟨bad,m,t⟩|⟨a,regs,pos,bd⟩
  · exact ⟨m,.inl ⟨bad,t⟩⟩
  rcases hugeScanSearch o a.atEnd (room.weaken (by decide)) a.trail regs (HugeScanning.initial pos) (data bd) bd low with
    ⟨miss,m,t⟩|⟨m,i,found⟩
  · exact ⟨m,.inl ⟨miss,t⟩⟩
  obtain ⟨u,ok⟩ := hugeFoundMap o room low found pos (data bd)
  exact ⟨u,.inr ⟨i,ok⟩⟩

end JobChannel.HTTPS.Agent.Low
