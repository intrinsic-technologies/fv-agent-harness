import Kernel.Proofs.FamilyForkNoMemFacts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a d : PlatformState}
  {k n k' l : Nat} {i : Fin 16} {ip : Addr}

theorem routeFactsGiven {base : PlatformState} (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (chk : UserRun.Checked w e sig b k (traceWith e sig b k) i)
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (body : Span e sig (RunGuardCold.ParkTick w e sig base) k' a l d) (sel : Selected w e i d)
    (driver : Frame RunService.DriverWord (traceWith e sig b (k+1)).cpu.external d.cpu.external)
    (descAD : UserRun.TableFrame a d)
    (prior : UserRun.Prior sig l d) (mx : FxState.ValidMXCSR d.cpu.MXCSR)
    (rt : FsRun.RuntimeTables w d.cpu.external)
    (chL : ∃ owner, FsRun.Channels (traceWith e sig b) l owner)
    (fixL : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l) :
    Assembly.Commons w e sig b l d ∧ RunService.Registration e sig b l d ∧
      UserRun.Conditions w sig l d := by
  obtain ⟨dev,regs⟩ := src.user.system.device.covered hb chk call.covered src.registered
  obtain ⟨_,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,_⟩ := call.pidRegistry pre ch
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hb.1).trans
    (body.map fun _ _ _ _ _ s => s.2.2.2.2.1)
  have svc := dev.guardedInterval hb call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (call.callerTables src.user)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have rolesL := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨hit.2.2.1,hit.2.2.2.1⟩) rolesK
  exact ⟨⟨rolesL,chL,rt.files,rt.balanced,rt.ends,tablesK.trans descAD,sel.memory,
    svc.finish (driver.mono fun _ hp => .inl hp),fixL⟩,svc.registration,
    ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨by rw [sel.kernel.ss]; rfl,by rw [sel.kernel.ss]; rfl,mx⟩,
      prior,descAD.gdt ent.conditions.gdt⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
