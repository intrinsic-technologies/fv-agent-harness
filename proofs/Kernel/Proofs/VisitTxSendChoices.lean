import Kernel.Proofs.VisitTxFilter
import Kernel.Proofs.VisitTxSendReturns
import Kernel.Proofs.VisitTxSendRing

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Direct.SlotModel.NetRun.Send
open Direct.NetRun.DenialVisit (PhysicalPlan VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c first root z : PlatformState} {i j k p h l t : Nat}
  {cfg : FilterConfig} {f : ByteArray}

theorem filterBody : FilterBody w cfg f := by
  intro x pc arg dx bx settings mac sp ret
  exact EgressRun.Filter.VisitTx.runBody (w := w) pc arg dx bx settings mac sp ret

variable [Kernel.Proofs.NetworkConfig]

theorem Budget.Decided.routes (dec : Budget.Decided w e sig b j p h a i root f l first k c) :
    Returns.Code 6 (view c) (fun y => Exit (view a) 0xfffffffffffffff3 y ∧ y.ram = c.cpu.external) ∨
    Returns.Code 8 (view c) (fun y => Exit (view a) 0xffffffffffffffe4 y ∧ y.ram = c.cpu.external) ∨
    (c.cpu.RIP = 0x209534 ∧ regRax c.cpu ≠ 0) := by
  obtain ⟨_,_,_,caller,run⟩ := dec.out
  unfold EgressRun.Decision at run
  split at run
  · obtain ⟨y,pc,regs,mem,pt⟩ := run
    exact .inl (Returns.filterDenied ((caller.same regs mem).matched pt.mt) (pt.mt.pc.trans pc))
  obtain ⟨y,post,pt,_⟩ := run
  have pc := pt.mt.pc.trans post.pc
  by_cases empty : regRax c.cpu = 0
  · exact .inr (.inl (Returns.exhausted ((caller.afterBudget post).matched pt.mt) pc empty))
  · exact .inr (.inr ⟨pc,empty⟩)

theorem Published.toComplete (out : Published w e sig b j p h a f k c t z) :
    Direct.NetRun.DenialVisit.LeafCert NetRun.TxComplete.TxP 5 (view z)
      (Complete (view a) (view z)) := by
  obtain ⟨_,_,_,_,bell,_⟩ := out.issued
  have ip : (view z).pc = 0x20959d := by
    obtain ⟨_,issue,eq,_⟩ := bell.slot.bus
    rw [eq]
    exact issue.raw.pc
  refine (Returns.toComplete ip bell.caller).mono ?_
  rintro q (hit|hit)
  · exact .inl (NetRun.TxComplete.TxP.input hit)
  · exact .inr hit

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
