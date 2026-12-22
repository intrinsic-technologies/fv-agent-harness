import Kernel.Proofs.HighCopyRouteSend
import Kernel.Proofs.UserCopyNetRouteShadow

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy CopyResult)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
  (SendWindow SendLog sendBound startBuffers startLog branchCost TxOutcome)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

network_copy_rule ProcessRun.checkCap
network_copy_rule DwordCompare.txCap
network_copy_rule DwordCompare.online
network_copy_rule DwordCompare.txOnline
network_copy_rule DwordCompare.txEnter
network_copy_rule DwordCompare.txCheck
network_copy_rule DwordCompare.txBegin
network_copy_rule DwordCompare.txExit
network_copy_rule NetRun.Send.leave
network_copy_rule NetRun.Send.checkLength
network_copy_rule NetRun.Send.invalidLength
network_copy_rule NetRun.Send.copyCall
network_copy_rule NetRun.Send.checkCopy
network_copy_rule NetRun.Send.setupFilter
network_copy_rule NetRun.Send.failedCopy
network_copy_rule NetRun.Send.copied
network_copy_rule NetRun.Send.enterCopy
network_copy_rule DwordCompare.txOfflineExit
network_copy_rule DwordCompare.txOffline
network_copy_rule HighCert.txEarly
network_copy_rule HighCert.txBranch

namespace HighCert
variable {w : InitialWorld} {x : View}

theorem txCopy (hw : valid w) (fit : Fits x.regs[2])
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0)
    (dma : FlowCert.DmaBacked x.ram) :
    ∃ n, ∀ {y}, ToCopy x y →
      Checked w (SendWindow x) (SendLog x x) True n y (CopyResult x y) := by
  have ne : x.regs[2] ≠ 0 := by
    intro eq
    have low := fit.1
    simp [eq] at low
  by_cases good : Direct.UserCopy.Access.result x.ram false 0 x.regs[6] x.regs[2] = 0
  · obtain ⟨n,run⟩ := guarded_success hw ne good
    have hi := sendBound fit
    refine ⟨n,?_⟩
    intro y start
    have req := StackOnly.UserCopy.Bulk.Request.ofSlot start.request
    have eq := (Direct.UserCopy.Access.result_frame req.frame false x.regs[6] x.regs[2]).trans good
    refine (run req rfl (startBuffers start fit tree back dma)
      (.low hw (Nat.le_trans hi (by decide))) (.tx hw (by decide) hi)
      (fun _ _ log => startLog start tree log)).weaken ?_
    exact fun _ post => post.complete eq ne
  obtain ⟨n,run⟩ := UserCopy.Bulk.rejected good
  refine ⟨n,?_⟩
  intro y start
  have req := StackOnly.UserCopy.Bulk.Request.ofSlot start.request
  have eq := (Direct.UserCopy.Access.result_frame req.frame false x.regs[6] x.regs[2]).trans
    ((Direct.UserCopy.Access.result_cases x.ram false 0 x.regs[6] x.regs[2]).resolve_left good)
  exact .ofStart ((run req).weaken fun _ p => p.noCopy eq (.inr (by decide)))

end HighCert
end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
