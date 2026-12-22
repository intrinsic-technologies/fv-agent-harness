import Kernel.Proofs.AssemblySliceRequest
import Kernel.Proofs.RunGuardFirst
import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.DmaRunVisit
import Kernel.Proofs.FsRunVisitUser
import Kernel.Proofs.SlotModelHistoryCommons
import Kernel.Proofs.TrapLandingAssembly
import Kernel.Proofs.DmaRunAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

namespace Slice
open X86 X86Proofs Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall PidVisit PidPending)
open SlotModel.Schedule (owner current Visit VisitStep successor change_to_user)
open Direct.Schedule (procTF)

variable {j l t m n : Nat} {c d z : PlatformState} {ip entry sp : Addr} {o : StepObs}

open SlotModel.Schedule (modeAddr Parked LoggedVisit switch_visit)
open Direct.Schedule (Logged)
open RunGuardCold (FirstStop)
variable {up : Bool} {srcIP srcSP : Addr} {S : Invariant} {cost : Nat}

abbrev Log (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Logged e sig (VisitStep w e sig 0)

theorem launchOfFirst (h : FirstStop w e sig b i x) :
    ∃ up srcIP srcSP entry sp, Launch w e sig b i x up srcIP srcSP entry sp := by
  obtain ⟨up,ip,sp,out,dev⟩ := h.landing
  obtain ⟨p,r,ctx,lo,hi⟩ := h.slots.peer
  exact ⟨up,ip,sp,p,r,h.first,out,dev,⟨h.slots.owned,ctx,lo,hi⟩,h.slots.restored⟩

structure Landing (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (up : Bool) (j : Nat) (ip entry sp : Addr) (k : Nat) (x : PlatformState)
    (l : Nat) (y : PlatformState) : Prop where
  returned : Returned w e sig b j 3 ip entry sp k x l y
  logs : Span e sig (Log w e sig) k x l y
  split : LoggedVisit w e sig 0 entry sp k x l y
  atPick : Commons w e sig b k x
  start : DmaRun.Dual up e sig b k x
  finish : DmaRun.Dual up e sig b l y
  acq : Frame DmaRun.AcqArea x.cpu.external y.cpu.external
  caller : Parked 0 1 1 y.cpu.external
  user : User w e sig b l y 1

def Arrived (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (j : Nat) (ip entry sp : Addr) (cost : Nat) : Resume.Post :=
  fun l y => ∃ k x, j+1+cost ≤ k ∧ k+240 ≤ l ∧
    Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) k x ∧
    Span e sig (Tick w e sig b) k x l y ∧ Landing w e sig b up j ip entry sp k x l y

theorem Arrived.ready (h : Arrived w e sig b up j ip entry sp cost l y) :
    User w e sig b l y 1 ∧ DmaRun.Dual up e sig b l y := by
  obtain ⟨_,_,_,_,_,_,endState⟩ := h
  exact ⟨endState.user,endState.finish⟩

theorem Arrived.finish (h : Arrived w e sig b up j ip entry sp cost l y) :
    RunControl y ∧ Stop w e sig b l y := by
  obtain ⟨_,_,_,_,_,_,endState⟩ := h
  exact ⟨endState.returned.visit.control,.user endState.user⟩

end Slice
end Kernel.Proofs.Direct.Assembly
