import Kernel.Proofs.ProcessRunExecVisit
import Kernel.Proofs.SysTransitionPidGuard
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep OutsideCall)
open Direct.Schedule (procTF_nat OutsideTF)
open Direct.RunService (ServiceInterval DriverWord Registration)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr}

theorem exec_interval (h : IssuedCall w e sig b j i n ip)
    (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (reg : Registration e sig b j (traceWith e sig b j))
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d) :
    ServiceInterval w e sig b (j+1) (traceWith e sig b (j+1)) l d ∧
    UserRun.TableFrame b d ∧ Roles (traceWith e sig b) l ∧
    (∃ owner, FsRun.Channels (traceWith e sig b) l owner) ∧
    KernelObjects.FdPipe.FdTables d.cpu.external ∧ Direct.FsRun.Balanced d.cpu.external ∧
    Direct.FsRun.Ends d.cpu.external ∧
    Direct.FsRun.SameChannels (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨dev,regs⟩ := src.system.device.covered hb chk h.covered reg
  obtain ⟨owner,ch⟩ := src.system.channels
  obtain ⟨roles,channels⟩ := h.pidRegistry path ch
  have tables := path.fold (fun _ a => UserRun.TableFrame b a) (h.callerTables src)
    (fun _ _ _ _ prev _ step => prev.trans step.dispatch.descriptors)
  exact ⟨dev.guardedInterval hb h.covered (path.map fun _ _ _ _ _ p => p.guarded hb.1) regs,
    tables,roles,⟨owner,channels⟩,h.pidFiles src path⟩

theorem ExecVisit.driver (v : ExecVisit w e sig b j n i ip l d) :
    Frame DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  intro p hp
  have inp := hp.input
  refine (v.frame p ⟨?_,inp⟩).trans (v.issued.call.frame p inp).symm
  have rg := hp.range
  unfold outsideExec OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem ExecVisit.commons (v : ExecVisit w e sig b j n i ip l d) (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (reg : Registration e sig b j (traceWith e sig b j)) :
    Assembly.Commons w e sig b l d ∧ Registration e sig b l d ∧
    Direct.FsRun.SameChannels (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨svc,tables,roles,channels,files,bal,ends,same⟩ :=
    exec_interval v.issued hb src chk reg v.history
  exact ⟨⟨roles,channels,files,bal,ends,tables,v.result.selected.memory,
    svc.finish (v.driver.mono fun _ hp => .inl hp),
    ProcessDescriptors.Fixed.pidRegistry v.issued v.history src.system.fixed⟩,svc.registration,same⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
