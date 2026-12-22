import Kernel.Proofs.UserCopyBoundedSuccess
import Kernel.Proofs.UserCopyNetStores
import Kernel.Proofs.UserCopyBoundedRun
import Kernel.Proofs.HighCopyRoutePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.HighCopy (packet_at)
open Direct.RunService (Reading Active)
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy CopyResult)
open Direct.CopyGuard (Spill lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {pkt : RxCompletion} {va cap : Addr} {x y : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {base b a : PlatformState} {h k u : Nat} {live : List RxCompletion}

theorem RxCall.site (call : RxCall w e sig base h pkt live b va cap u a)
    (handler : KernelHandler w e sig)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (back : UserRun.SlotBacked b.cpu.external 0) :
    a.cpu.RIP ≠ lm.blockedRetryPc ∧ CopyGuard.Site e sig u a 0 := by
  have atCall := call.atCall tree
  refine ⟨by rw [atCall.pc]; decide,fun _ => ⟨atCall.proc,?_⟩,fun bad => ?_⟩
  · obtain ⟨ready,state,_,_,y,entry,same,fr⟩ := call.result
    obtain ⟨n,copy⟩ := Bounded.UserCopy.Bulk.copy b.cpu.external true 0 va (rxCount pkt cap) y.regs[4]
    have path : Bounded.HighCert.Track (Spill y.regs[4]) (RxWindow pkt cap)
        (RxJournal pkt va cap b.cpu.external) n y (RxResult pkt va cap y) :=
      copy entry.request rfl (fun _ _ => entry.buffers active tree back)
        (fun _ _ _ _ log => entry.log tree (packet_at active) log)
    refine path.run handler ready state same fr (rxMarkedPolicy active)
      ⟨⟨call.active,call.held⟩,call.backing⟩
      (fun _ _ log => atCall.output tree (packet_at active) log) ?_
    intro z out
    rw [out.sp,entry.request.sp]
    decide
  · rw [atCall.pc] at bad
    exact False.elim ((by decide : ¬ (lm.rxCopyEntryPc = lm.copyFromUserPc ∨
      lm.rxCopyEntryPc = lm.copyStrFromUserPc)) bad)

theorem txSite (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (state : KernelState a)
    (active : Active e sig base h live u a) (start : ToCopy x y)
    (fit : Fits x.regs[2]) (tree : UserState.Tree x.ram 0)
    (back : UserRun.SlotBacked x.ram 0) (dma : FlowCert.DmaBacked x.ram)
    (same : Direct.HighCert.Matches (SendWindow x) y (view a))
    (fr : Frame (Resume.StableByte w) y.ram a.cpu.external) :
    a.cpu.RIP ≠ lm.blockedRetryPc ∧ a.cpu.RIP ≠ lm.rxCopyEntryPc ∧
      CopyGuard.Site e sig u a 0 := by
  have ip : a.cpu.RIP = 0x205970 := same.pc.trans start.request.pc
  have skip : a.cpu.RIP ≠ lm.rxCopyEntryPc := by rw [ip]; decide
  refine ⟨by rw [ip]; decide,skip,fun eq => (skip eq).elim,fun _ => ?_⟩
  obtain ⟨n,copy⟩ := Bounded.UserCopy.Bulk.copy x.ram false 0 x.regs[6] x.regs[2] y.regs[4]
  have path : Bounded.HighCert.Track (Spill y.regs[4]) (SendWindow x) (SendLog x x)
      n y (CopyResult x y) :=
    copy start.request rfl (fun _ _ => startBuffers start fit tree back dma)
      (fun _ _ _ _ log => startLog start tree log)
  have lo : enaTxBufBase ≤ (0x1620000#64).toNat := by decide
  refine path.run handler ready state same fr (Active.tx_policy lo (sendBound fit))
    active (fun _ _ log => sendInput start fit same log) ?_
  intro z out
  rw [out.sp,start.request.sp]
  decide

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
