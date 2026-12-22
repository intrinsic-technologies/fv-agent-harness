import Kernel.Proofs.UserCopyNetReplay
import Kernel.Proofs.SysCallTxCompleteStrongCq

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

copy_net_replay Kernel.Proofs.CopyNetTx [] in
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.runA

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert followOther)
open X86.Helpers
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget count)
open Kernel.Proofs.Direct.NanoTime (Caller CallPost boot mhz)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x y z : View}

theorem invokeACopy {pc ret : Addr} (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q)
    (site : NanoTime.Invocation pc ret) (okpc : (pc == 0x202310) = false)
    (other : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false)
    (ip : x.pc = pc) (sp : x.regs[4] = 0x123fee0) (nz : mhz x.ram ≠ 0) :
    CopyGuard.OtherCert K 19 x (fun y => ∃ tick, CallPost 0x123fec8 ret x tick y) := by
  obtain ⟨d,call,target,after,low⟩ := site
  have off : x.sp - 8 = (0x123fec8 : Addr)+16 := by
    change x.regs[4] - 8 = _
    rw [sp]
    decide
  have timed : boot (memStore x.ram ((0x123fec8 : Addr)+16) ret) = boot x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  have rate : mhz (memStore x.ram ((0x123fec8 : Addr)+16) ret) = mhz x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  refine AvoidCert.call (CopyGuard.markOther _ _ call okpc unchanged other) 0x206d60 ret target after (by decide) ip ?_ ?_ ?_
  · rw [off]; exact stack8 (by decide) (by decide)
  · rw [off]; exact avoidScratch hK _ (by decide) (by decide) _
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 ((0x123fec8 : Addr)+16),x.flags,
    memStore x.ram ((0x123fec8 : Addr)+16) ret⟩
  have pre : Caller 0x123fec8 ret callee := by
    refine ⟨rfl,by simp [callee,View.put],⟨by decide,by decide,fun p a b => .inr (.inl ⟨?_,?_⟩)⟩,?_,
      low,word64_at _ _ _,?_⟩
    · simp at a; omega
    · simp at b; omega
    · unfold Separate; simp only [BitVec.reduceToNat]; omega
    · exact rate.symm ▸ nz
  apply (Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.runA hK pre).weaken
  rintro y ⟨tick,h⟩
  have first : boot callee.ram = boot x.ram := timed
  have freq : mhz callee.ram = mhz x.ram := rate
  refine ⟨tick,h.pc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.sp]; try decide
  · rw [h.ax,first,freq]
  · rw [h.cx,freq]
  · rw [h.dx,first,freq]
  · rw [h.si,first,freq]
  · intro j hj free
    by_cases eq : j = 4
    · subst j
      rw [h.sp,sp]
      decide
    · rw [h.regs j hj (by simp at free; obtain ⟨a,b,c,d⟩ := free; simp [a,b,c,d,eq])]
      simp [callee,View.put,Ne.symm eq]
  · rw [h.flags,first,freq]
  · have e0 : (0x123fec8 : Addr).toNat = 0x123fec8 := rfl
    have e16 : ((0x123fec8 : Addr)+16).toNat = 0x123fed8 := by decide
    refine Frame.trans ?_ (h.frame.mono ?_)
    · exact Frame.afterWrite _ _ ret (Frame.refl _) (by decide)
        fun _ hp a b => hp ⟨by omega,by omega⟩
    · intro p hp a
      exact hp ⟨a.1,by have := a.2; omega⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf

copy_net_replay Kernel.Proofs.CopyNetTx [
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.invokeA =>
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.invokeACopy
] in
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.entryAvoid
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.seg
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.missPlan
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.successPlan
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.branch
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.statusWordA
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.statusByteA
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.statusLastA
