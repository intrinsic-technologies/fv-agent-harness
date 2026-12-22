import Kernel.Proofs.UserCopyAdminEntry
import Kernel.Proofs.UserCopyAdminAq
import Kernel.Proofs.UserCopyAdminPoll
import Kernel.Proofs.SysCallAdminDestroyNext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.CopyGuard (NoPlan)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {x : View} {h : Nat}
  {op : BitVec 8}

theorem checkedAq {k r : Nat} {b u : PlatformState} {live : List Ena.RxCompletion} {flag : BitVec 8}
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e u)
    (state : KernelState u)
    (active : RunService.Active e sig b r live k u ∧ u.nic.dev.ctrl.adminTail = none)
    (pc : (view u).pc = 0x209db9) (hh : h < 13)
    (offset : (view u).regs[0] = bump (h*64)) (tag : (view u).regs[13] = bump h)
    (si : (view u).regs[6] = 0x1601000) (di : (view u).regs[7] = 0x123fe90)
    (byte2 : memLoad (view u).ram (0x123fe90+2) 8 = op)
    (byte3 : memLoad (view u).ram (0x123fe90+3) 8 = flag) :
    NoPlan e sig (AqTick w e sig h) 85 k u
      (fun j c => RunService.Active e sig b r live j c ∧
        HighCert.KernelResult DmaRun.InputByte w e u (AqPosted h op flag (view u)) c) :=
  (Kernel.Proofs.CopyAdmin.Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.aqPlanX
    handler ready state active pc hh offset tag si di byte2 byte3).map fun _ _ _ _ _ s =>
      ⟨s.1,s.2.noEntry⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunService (Active Held Reading)
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x : PlatformState} {k h : Nat} {live : List RxCompletion} {cmd : DestroyCommand}

theorem Idle.checkedAdminBell (pre : Idle (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (cover : CoveredPrefix e sig b k)
    (a : Active e sig b h live k x) (ready : NicBar.SlotReady w e x)
    (handler : SlotModel.KernelHandler w e sig) (high : SlotModel.HighCert.Ready w e x)
    (state : SlotModel.KernelState x)
    (ip : x.cpu.RIP = 0x209e14) (reg : (view x).reg 1 = NicBar.ptr Reg.aqDb)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index + 1))
    (down : ramReadU32 x.cpu.external 0x62a9d8 = 0)
    (pending : Pending cmd (post x.nic.dev cmd)) (data : NetRun.Destroy.Bytes cmd x.cpu.external) :
    CopyGuard.NoPlan e sig (fun t u v o => SlotModel.NetRow.AqBellTick w e sig t u v o ∧
      RunService.Preserves e sig t u v o) 1 k x (fun j y =>
      NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 k x j y ∧
      Bell w e sig 0x209e16 Reg.aqDb 0 k x j y ∧
      (∃ l, k ≤ l ∧ j = l+1 ∧
        Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) l cmd.index) ∧
      History (traceWith e sig b) (obsWith e sig b) j ∧
      NoUserReply (traceWith e sig b) (obsWith e sig b) j ∧
      x.nic.dev.adminHead ≤ y.nic.dev.adminHead ∧ Active e sig b h live j y ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external) := by
  refine (pre.adminKernelPlanXCertified hb cover a ready handler high state ip reg tail down
    pending data).map ?_
  intro t u v o _ s
  refine ⟨s,?_⟩
  unfold CopyGuard.NoEntry
  cases s.1 with
  | issue atBell _ | enter atBell _ => rw [atBell]; decide
  | leave _ p => rw [p.trip.delivery.rip]; decide

end Kernel.Proofs.Direct.DmaRun

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

copy_plain_replay Kernel.Proofs.CopyTeardown [
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.openA => Kernel.Proofs.CopyAdmin.Kernel.Proofs.Direct.SlotModel.NetRun.Admin.openA,
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.aqPlanX => Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.checkedAq,
  Kernel.Proofs.Direct.DmaRun.Idle.adminKernelPlanXCertified => Kernel.Proofs.Direct.DmaRun.Idle.checkedAdminBell
] in
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.preBellRaw
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.adminRunSplitPollKeptCertified
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.adminRunSplitPollNextCertified
