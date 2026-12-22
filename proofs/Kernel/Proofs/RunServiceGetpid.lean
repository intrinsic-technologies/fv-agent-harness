import Kernel.Proofs.RunServiceSwitch
import Kernel.Proofs.SlotModelHistoryCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (DispatchPrefix AtDispatchEntry RequestStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

structure ReceiveInterval (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h k : Nat) (x : PlatformState) (l : Nat) (y : PlatformState) : Prop
    extends Scheduled e sig b l y where
  idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) l
  device : QuietDevice y.nic.dev
  markers : DmaRun.Markers y.cpu.external
  start : Resident e sig b h k x
  covered : CoveredPrefix e sig b l
  steps : Span e sig (Preserves e sig) k x l y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l h j t : Nat} {i : Fin 16} {ip : Addr}
  {K : Check}

theorem Marked.interval (a : Marked e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig K k x l y)
    (check : ∀ {n u v o}, K n u v o → QuietCpu e sig n u v o) :
    ReceiveInterval e sig b h k x l y := by
  have data : Span e sig DmaRun.KernelData k x l y :=
    path.map fun _ _ _ _ _ s => ⟨(check s).priv,by
      rw [(check s).empty]
      intro _ mem
      contradiction⟩
  have idle := (a.idle.through hb a.actual cov data).1
  have device := a.toBetween.device.through a.dma path fun s => (check s).empty
  have markers := a.keepSafe path fun s =>
    ⟨(check s).cpu.acq (check s).empty,(check s).preserves⟩
  exact ⟨a.toScheduled.through path,idle,device,markers,a.toResident,(path.traced a.actual cov).1,
    path.map fun _ _ _ _ _ s => (check s).preserves⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReceiveInterval.ready (r : ReceiveInterval e sig b h k x l y) :
    DmaRun.UserReady y.nic.cfg y.nic.dev y.cpu.external := by
  obtain ⟨_,rx⟩ := r.start.receiver
  exact (rx.through r.steps).1.ready

omit [Kernel.Proofs.NetworkConfig] in
theorem ReceiveInterval.finish (r : ReceiveInterval e sig b h k x l y)
    (fr : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Marked e sig b h l y :=
  ⟨⟨r.start.through r.steps fr down,r.idle,r.device.tail,r.device.pending⟩,r.markers⟩

theorem Marked.dispatchInterval (a : Marked e sig b h k x)
    (hb : Booted pin w e b) (p : DispatchPrefix w e sig b j i ip k x l y) :
    ReceiveInterval e sig b h k x l y :=
  a.interval hb p.entry.covered (RequestStep.path p.path) fun s => .kernel s

end Kernel.Proofs.Direct.RunService
