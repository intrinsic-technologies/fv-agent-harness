import Kernel.Proofs.UserCopyNetCost
import Kernel.Proofs.HighCopyIngressNetRxFilterPlan
import Kernel.Proofs.HighCopyIngressNetRxDoorbell

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.IngressFilter (tcpLoopPCs roundPCs callPCs validPCs verdictPCs guardPCs seedPCs
  tcpFoldPCs finishPCs)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i k h : Nat} {o : StepObs} {f : ByteArray}
  {pkt : RxCompletion} {live : List RxCompletion} {pc : Addr} {ps : List Addr}

def rxClear (pc : Addr) := !(pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0)

omit [Kernel.Proofs.NetworkConfig] in
theorem rxLoopClear (n : Nat) : (tcpLoopPCs n).all rxClear = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      rw [tcpLoopPCs,List.all_append,Bool.and_eq_true]
      exact ⟨by decide,ih n (by omega)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem rxFilterClear (n : Nat) : (callPCs n).all rxClear = true := by
  unfold callPCs
  split
  · unfold validPCs verdictPCs
    simp only [List.all_append,rxLoopClear]
    decide
  · decide

theorem RxFilterCursor.away (cur : RxFilterCursor w e sig b i d h pkt live f (pc :: ps) k a) :
    CopyGuard.Away a.cpu.RIP := by
  obtain ⟨pre,eq⟩ := cur.suffix
  have hit : a.cpu.RIP ∈ callPCs f.size := by
    rw [eq,cur.run.erase.current.1]
    exact List.mem_append_right _ List.mem_cons_self
  have check := List.all_eq_true.mp (rxFilterClear f.size) _ hit
  apply CopyGuard.away_of_test
  simpa only [rxClear,Bool.not_eq_true'] using check

theorem RxFilterTick.away (s : RxFilterTick w e sig b i d h pkt live f k a c o) :
    CopyGuard.Away a.cpu.RIP := by
  cases s with
  | issue cur _ _ | enter cur _ _ => exact cur.away
  | leave _ p _ => rw [p.trip.delivery.rip]; unfold CopyGuard.Away; decide

theorem RxBellTick.away (s : RxBellTick w e sig b h pkt live k a c o) :
    CopyGuard.Away a.cpu.RIP := by
  cases s with
  | issue ip _ _ _ _ | enter ip _ => rw [ip]; unfold CopyGuard.Away; decide
  | leave _ p => rw [p.trip.delivery.rip]; unfold CopyGuard.Away; decide

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Kernel.Proofs.Direct.IngressFilter (Installed callPCs callCost callSize ScheduledExit)
open Kernel.Proofs.Direct.IngressFilter.Timed (Cursor fullCall)
open Kernel.Proofs.Direct.RunService (Reading Payload Held)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (FilterStart)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i h : Nat} {u v : View}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem rxFilterPlanCopy (handler : KernelHandler w e sig)
    (start : FilterStart pkt u v) (mt : Matches v (view a))
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (config : Installed a.cpu.external (effectiveCfg pin w.deviceMac))
    (inv : Reading e sig b h pkt live i a)
    (pay : Payload a.cpu.external pkt.id pkt.metadata.offset.toNat f) (size : f.size = pkt.len) :
    CopyGuard.Net.Cost e sig (RxFilterTick w e sig b i a h pkt live f) (callCost f.size) i a
      (fun j c => Reading e sig b h pkt live j c ∧ Frame (Held pkt) a.cpu.external c.cpu.external ∧
        ScheduledExit (effectiveCfg pin w.deviceMac) f w e a c) :=
  CopyGuard.Net.away (rxFilterPlan handler start mt ready state config inv pay size) (fun s => RxFilterTick.away s)

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (Reading Active Posted Counters Resident)
open Direct.RunIngress.RxCopy (RingTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion}

theorem rxDoorbellPlanCopy (handler : KernelHandler w e sig)
    (cut : RxBellCut w e sig b h pkt live a i c)
    (maps : NicBar.Tables c.cpu.external c.cpu.CR3) (mem : NicBar.Backed c.cpu.external) :
    CopyGuard.Net.Cost e sig (RxBellTick w e sig b h pkt live) 1 i c (fun j d =>
      NicBar.KernelResult w e sig 0x20988f Reg.rxSqDb 1 i c j d ∧
      Active e sig b (h+1) live j d ∧ Counters d.cpu.external (h+1) ∧
      Resident e sig b (h+1) j d) :=
  CopyGuard.Net.away (rxDoorbellPlan handler cut maps mem) (fun s => RxBellTick.away s)

end Kernel.Proofs.Direct.SlotModel.NetRow
