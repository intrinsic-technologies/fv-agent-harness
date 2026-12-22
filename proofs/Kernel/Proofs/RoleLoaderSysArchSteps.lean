import Kernel.Proofs.RoleLoaderSysArchTyped
import Kernel.Proofs.RoleLoaderResourceQueued
import Kernel.Proofs.ProcessRunExecService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Roles)
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.DwordCompare.Write (Resources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem baseStable (q : Schedule.BaseStep w e sig k a c o) :
    valid w ∧ Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
  rcases q.2 with pause | ctl
  · have hw : valid w := by
      cases pause with
      | enter r => exact r.before.world
      | leave r => exact r.ready.world
    exact ⟨hw,pause.stable⟩
  · exact ⟨ctl.ready.world,ctl.frame.mono fun _ hp => hp.2⟩

namespace ArchStep
variable (s : ArchStep w e sig k a c o)
include s

theorem skip : Registry.PC.skip a :=
  s.elim PidStep.skip fun q => q.2

theorem files : Frame Registry.fileBytes a.cpu.external c.cpu.external :=
  s.elim PidStep.files fun q => q.1.1.2.files

theorem roleFrame : Frame Registry.roleBytes a.cpu.external c.cpu.external :=
  s.elim PidStep.roleFrame fun q => q.1.1.2.roles

theorem guarded (hw : valid w) : RunService.GuardedCpu w e sig k a c o :=
  s.elim (fun p => p.guarded hw)
    fun q => RunService.GuardedCpu.start hw q.1.1.1.toStartCheck q.1.1.2.safe

theorem present (old : Direct.Present a.cpu.external) : Direct.Present c.cpu.external :=
  s.elim (fun p => p.present old) fun q => by
    obtain ⟨hw,st⟩ := baseStable q.1
    intro p hp
    rw [st p (Direct.Inputs.stable hw hp)]
    exact old p hp

theorem descriptors : UserRun.TableFrame a c :=
  s.elim (fun p => p.dispatch.descriptors) fun q => by
    obtain ⟨hw,st⟩ := baseStable q.1
    exact UserRun.TableFrame.stable hw st

theorem resources (hw : valid w) (res : Resources a.cpu.external)
    (dma : FlowCert.DmaBacked a.cpu.external) (edge : Edge e sig k a c o) :
    Resources c.cpu.external ∧ FlowCert.DmaBacked c.cpu.external :=
  s.elim (fun p => BootLayout.resourcePidStep hw res dma edge p) fun q => by
    have st := (baseStable q.1).2
    have g := s.guarded hw
    exact ⟨res.keep (st.mono fun _ hp => Direct.Inputs.stable hw hp.records.input)
        (fun r _ => SlotModel.HighCert.replayPresent edge g.log r),
      RunService.replay_aperture edge g.log dma⟩

end ArchStep

theorem archRegistry {owners : FsRun.Owners} (h : IssuedCall w e sig b j i n ip)
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) k c)
    (old : FsRun.Channels (traceWith e sig b) j owners) :
    Roles (traceWith e sig b) k ∧ FsRun.Channels (traceWith e sig b) k owners := by
  have init := h.registry (.zero _ _) old
  have steps := (path.traced (b₀ := b) rfl h.covered).2.2
  have le := path.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  clear path
  induction le with
  | refl => exact init
  | @step u lo ih =>
    obtain ⟨roles,ch⟩ := ih (fun z a b => steps z a (by omega))
    have s := steps u lo (Nat.lt_succ_self _)
    have fr : Registry.ChannelFrame (traceWith e sig b) u := .of_frames s.files s.roleFrame
    exact ⟨roles.advance (.frame s.roleFrame) (fun _ eq => (s.skip eq).elim),
      ch.frame_after ⟨j,Nat.le_of_lt lo,h.call.entered.1⟩ (fun _ => s.skip) fr.same fr.live
        (fun slot _ => fr.original slot)⟩

theorem archFiles (h : IssuedCall w e sig b j i n ip)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) k c) :
    KernelObjects.FdPipe.FdTables c.cpu.external ∧ Direct.FsRun.Balanced c.cpu.external ∧
    Direct.FsRun.Ends c.cpu.external ∧
    Direct.FsRun.SameChannels (traceWith e sig b j).cpu.external c.cpu.external := by
  have files := path.fold
    (fun _ a => Frame Registry.fileBytes (traceWith e sig b j).cpu.external a.cpu.external)
    (h.call.frame.mono fun _ hp => (Direct.FsRun.records_of_files hp).input)
    (fun _ _ _ _ prev _ s => prev.trans (ArchStep.files s))
  have pr := path.fold (fun _ a => Direct.Present a.cpu.external) h.call.landed.present
    (fun _ _ _ _ prev _ s => ArchStep.present s prev)
  exact Direct.FsRun.file_fields src.system.files src.system.balanced src.system.ends files pr

theorem archTables (h : IssuedCall w e sig b j i n ip)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) k c) :
    UserRun.TableFrame b c :=
  path.fold (fun _ a => UserRun.TableFrame b a) (h.callerTables src)
    (fun _ _ _ _ prev _ s => prev.trans (ArchStep.descriptors s))

theorem archResources (hw : valid w) (res : Resources (traceWith e sig b j).cpu.external)
    (dma : FlowCert.DmaBacked (traceWith e sig b j).cpu.external)
    (h : IssuedCall w e sig b j i n ip)
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) k c) :
    Resources c.cpu.external ∧ FlowCert.DmaBacked c.cpu.external :=
  let start := BootLayout.resourceIssued res dma h
  path.fold (fun _ z => Resources z.cpu.external ∧ FlowCert.DmaBacked z.cpu.external) start
    fun _ _ _ _ old edge s => ArchStep.resources s hw old.1 old.2 edge

theorem archInterval (h : IssuedCall w e sig b j i n ip) (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) k c) :
    RunService.ServiceInterval w e sig b (j+1) (traceWith e sig b (j+1)) k c := by
  obtain ⟨dev,regs⟩ := src.system.device.covered hb chk h.covered reg
  exact dev.guardedInterval hb h.covered (path.map fun _ _ _ _ _ s => ArchStep.guarded s hb.1) regs

end Kernel.Proofs.Direct.RunGuardCold.SysArch
