import Kernel.Proofs.PrepMsrKillService
import Kernel.Proofs.ProcessRunKillVictimTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem driver :
    Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  intro p hp
  have inp := hp.input
  have rg := hp.range
  have tf := procTF_nat i
  refine (h.frame p ⟨⟨⟨?_,?_⟩,?_⟩,inp⟩).trans (h.issued.call.frame p inp).symm
  · unfold OutsideCall OutsideTF Window
    omega
  · unfold Window
    omega
  · unfold Window
    omega

theorem service (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j)) :
    Assembly.Device w e sig b l d ∧ RunService.Registration e sig b l d ∧
      UserRun.TableFrame b d ∧ ∃ owner, Registry.ChannelState (traceWith e sig b) l owner := by
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,⟨owner,channels⟩,_⟩ :=
    SlotModel.ProcessRun.exec_interval h.issued hb src.user chk src.registered h.history
  have len := h.length
  exact ⟨svc.finish (h.driver.mono fun _ hp => .inl hp),svc.registration,tables,owner,
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,roles,channels⟩⟩

theorem device {v : Fin 16} {q r : Nat} {z u f : PlatformState} (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j))
    (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) l d r f)
    (fr : Frame RunService.DriverWord u.cpu.external f.cpu.external) :
    Assembly.Device w e sig b r f ∧ RunService.Registration e sig b r f := by
  obtain ⟨dev,reg,_⟩ := h.service hb src log
  exact dev.guarded hb h.covered guarded ((out.scanDriver mem).trans fr) reg

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
