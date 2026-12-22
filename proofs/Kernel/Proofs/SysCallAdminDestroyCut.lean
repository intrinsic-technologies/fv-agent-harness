import Kernel.Proofs.VisitTxSendBody
import Kernel.Proofs.AssemblyAdminCut
import Kernel.Proofs.DmaRunOrderTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.DenialVisit (AdminCut BeforeAdminBell VisitBacking)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {j k l m p h : Nat} {f : ByteArray}

theorem Flying.ordered (fly : Flying w e sig b j m p h f k c)
    (head : c.nic.dev.adminHead = 11) : DmaRun.Ordered c.nic.dev := by
  obtain ⟨_,run⟩ := (fly.runtime.online fly.up).2
  exact DmaRun.ordered_sq fly.live.cut.boot fly.flight.actual fly.live.seen
    fly.flight.idle.history.groups fly.flight.phase head run.enabled.1

theorem Flying.adminCut (fly : Flying w e sig b j m p h f k c)
    (aperture : FlowCert.DmaBacked c.cpu.external)
    (head : c.nic.dev.adminHead = 11) (clean : c.nic.dev.ctrl.failed = false) :
    AdminCut w e sig b .sq h [] k c := by
  have hb : Booted pin w e b := fly.live.cut.boot
  exact ⟨hb,fly.flight.cover,(fly.runtime.online fly.up).2,fly.flight.idle,
    (fly.ordered head).pending .sq head clean,⟨fly.bar,aperture⟩⟩

theorem FailedCut.adminCut (cut : FailedCut w e sig b j a k c)
    (head : c.nic.dev.adminHead = 11) (clean : c.nic.dev.ctrl.failed = false) :
    ∃ h, AdminCut w e sig b .sq h [] k c := by
  obtain ⟨_,_,h,_,_,_,failed,fly⟩ := cut.failed
  exact ⟨h,fly.adminCut failed.ready.aperture head clean⟩

theorem adminCutThrough {cmd : DestroyCommand} {r : Nat} {live : List RxCompletion} {x : PlatformState}
    {P : Check} (eff : ∀ {t u v o}, P t u v o → DmaRun.KernelData t u v o ∧
      RunService.Preserves e sig t u v o ∧ MacLog.Replays e (raiseSignal (sig t) u))
    (h : AdminCut w e sig b cmd r live k x) (path : Span e sig P k x l y) :
    AdminCut w e sig b cmd r live l y := by
  have start := h.active.scheduled.actual
  have moved := path.traced start h.covered
  obtain ⟨idle,same⟩ := h.idle.through h.boot start h.covered
    (path.map fun _ _ _ _ _ hit => (eff hit).1)
  have active := h.active.through (path.map fun _ _ _ _ _ hit => (eff hit).2.1)
  refine ⟨h.boot,moved.1,active.1,idle,
    Kernel.Proofs.Direct.NetRun.DenialVisit.adminPending same h.pending,?_⟩
  exact path.fold (fun _ a => VisitBacking a) h.back fun _ _ _ _ old edge tick =>
    old.journal edge (eff tick).2.2

theorem kernelEffects {t : Nat} {u v : PlatformState} {o : StepObs}
    (q : SlotModel.KernelChecked w e sig t u v o) :
    DmaRun.KernelData t u v o ∧ RunService.Preserves e sig t u v o ∧
      MacLog.Replays e (raiseSignal (sig t) u) := by
  refine ⟨⟨q.priv.1,?_⟩,(RunService.OrdinaryCheck.ofKernel q).preserves,q.replays⟩
  rw [q.live.quiet.2.2]
  intro _ mem
  contradiction

theorem destroyCutCq {r : Nat} {x : PlatformState} (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b l)
    (active : RunService.Active e sig b r [] l x)
    (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) l)
    (head : x.nic.dev.adminHead = 12) (clean : x.nic.dev.ctrl.failed = false)
    (back : VisitBacking x) (ordered : DmaRun.Ordered x.nic.dev) : AdminCut w e sig b .cq r [] l x :=
  ⟨hb,cov,active,idle,ordered.pending .cq head clean,back⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
