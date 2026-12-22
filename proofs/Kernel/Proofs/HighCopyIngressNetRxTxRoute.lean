import Kernel.Proofs.HighCopyRouteSend
import Kernel.Proofs.HighCopyIngressNetRxRouteShadow

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy CopyResult)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
  (SendWindow SendLog sendBound startBuffers startLog branchCost TxOutcome)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

rx_route_rule ProcessRun.checkCap
rx_route_rule DwordCompare.txCap
rx_route_rule DwordCompare.online
rx_route_rule DwordCompare.txOnline
rx_route_rule DwordCompare.txEnter
rx_route_rule DwordCompare.txCheck
rx_route_rule DwordCompare.txBegin
rx_route_rule DwordCompare.txExit
rx_route_rule NetRun.Send.leave
rx_route_rule NetRun.Send.checkLength
rx_route_rule NetRun.Send.invalidLength
rx_route_rule NetRun.Send.copyCall
rx_route_rule NetRun.Send.checkCopy
rx_route_rule NetRun.Send.setupFilter
rx_route_rule NetRun.Send.failedCopy
rx_route_rule NetRun.Send.copied
rx_route_rule NetRun.Send.enterCopy
rx_route_rule DwordCompare.txOfflineExit
rx_route_rule DwordCompare.txOffline
rx_route_rule HighCert.txEarly
rx_route_rule HighCert.txBranch

namespace HighCert
variable {w : InitialWorld} {x : View}

theorem Checked.excluding {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}
    {Q : View → Prop} (path : Checked w D J True n x Q) (away : x.pc ≠ 0x205b90)
    (skip : x.pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Checked w D J False n x Q := by
  cases path with
  | done ok => exact .done ok
  | step stamp site pub ip g log tail =>
    exact .step ⟨fun eq => away (ip.trans eq),fun eq => skip (ip.trans eq),stamp.book⟩
      site pub ip g log tail

theorem txCopy (hw : valid w) (fit : Fits x.regs[2])
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0)
    (dma : FlowCert.DmaBacked x.ram) :
    ∃ n, ∀ {y}, ToCopy x y →
      Checked w (SendWindow x) (SendLog x x) False n y (CopyResult x y) := by
  have ne : x.regs[2] ≠ 0 := by
    intro eq
    have low := fit.1
    simp [eq] at low
  have away : ∀ {y}, ToCopy x y → y.pc ≠ 0x205b90 := by
    intro y start
    have ip : y.pc = 0x205970 := start.request.pc
    rw [ip]
    decide
  have skip : ∀ {y}, ToCopy x y → y.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
    intro y start
    have ip : y.pc = 0x205970 := start.request.pc
    rw [ip]
    decide
  by_cases good : Direct.UserCopy.Access.result x.ram false 0 x.regs[6] x.regs[2] = 0
  · obtain ⟨n,run⟩ := guarded_success hw ne good
    have hi := sendBound fit
    refine ⟨n,?_⟩
    intro y start
    have req := StackOnly.UserCopy.Bulk.Request.ofSlot start.request
    have eq := (Direct.UserCopy.Access.result_frame req.frame false x.regs[6] x.regs[2]).trans good
    refine Checked.excluding ?_ (away start) (skip start)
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
  refine Checked.excluding ?_ (away start) (skip start)
  exact .ofStart ((run req).weaken fun _ p => p.noCopy eq (.inr (by decide)))

theorem txGuard (hw : valid w) (ip : x.pc = 0x2094b0) (call : NetCall x)
    (up : memLoad x.ram 0x62a9d8 32 ≠ 0) (fit : Fits x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0)
    (dma : FlowCert.DmaBacked x.ram) :
    ∃ n, Checked w (SendWindow x) (SendLog x x) False
      (17 + (n + branchCost x)) x (TxOutcome x) := by
  obtain ⟨n,copy⟩ := txCopy hw fit tree back dma
  refine ⟨n,(Checked.ofDirect (NetRun.Send.enterCopy ip call up fit layout)).bind
    (k := n + branchCost x) ?_⟩
  intro y start
  exact (copy start.slot).bind (k := branchCost x) fun _ post =>
    .ofDirect (txBranch start.slot post tree back)

end HighCert
end Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
