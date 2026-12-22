import Kernel.Proofs.AssemblyAdminBell
import Kernel.Proofs.AssemblyVisitBacking
import Kernel.Proofs.SysCallAdminTail
import Kernel.Proofs.SysCallAdminAq

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
open Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Registry.PC.Avoid (OtherStep)
open SlotModel.NetRun.Admin (AqLog aqRx)
open Kernel.Proofs.Direct.NetRun.Destroy (Pending)
open DmaRun (post adminView)

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j r : Nat} {live : List RxCompletion} {o : StepObs}
  {cmd : DestroyCommand} {P : Addr → Prop}

def BeforeAdminBell (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c v => (∃ K, OtherStep K w e sig t a c v) ∨
    ∃ h, SlotModel.HighCert.KernelSecure DmaRun.InputByte (AqLog h) w e sig t a c v

theorem adminOrdinary (s : OtherStep P w e sig k x y o) :
    RunService.OrdinaryCheck w e sig k x y o :=
  RunService.OrdinaryCheck.ofKernel s.1.1.kernel

theorem BeforeAdminBell.effects (s : BeforeAdminBell w e sig k x y o) :
    DmaRun.KernelData k x y o ∧
    (x.nic.dev.ctrl.adminTail = none → RunService.Preserves e sig k x y o) ∧
    MacLog.Replays e (raiseSignal (sig k) x) := by
  rcases s with ⟨_,step⟩ | ⟨h,step⟩
  · have q := step.1.1.kernel
    refine ⟨⟨q.priv.1,?_⟩,fun _ => (adminOrdinary step).preserves,q.replays⟩
    rw [q.live.quiet.2.2]
    intro _ mem
    contradiction
  · have empty := step.live.quiet.2.2
    have logged : HighCopy.Logged (AqLog h) (storesAt e (raiseSignal (sig k) x)) :=
      fun _ _ => step.kernel.trace.journal
    refine ⟨⟨step.kernel.priv.1,?_⟩,?_,step.kernel.replays⟩
    · rw [empty]
      intro _ mem
      contradiction
    intro idle
    apply RunService.Preserves.ofIdle empty _ _ idle
    · refine ⟨?_,RunService.cpu_frame step.kernel.replays ?_⟩
      · rw [empty]
        intro _ mem
        contradiction
      intro p v mem cfg
      unfold NicBar.ConfigBytes Window at cfg
      have hit := logged p v mem (fun work => by have := work.bounds; omega)
        (by rw [InterruptFrame.inside]; omega)
      have slot := SlotModel.NetRun.Admin.aqSlot_nat h
      have small := Nat.mod_lt h (show 32 > 0 by decide)
      unfold AqLog SlotModel.NetRun.Admin.AqByte Window at hit
      omega
    · apply RunService.cpu_frame step.kernel.replays
      exact fun p v mem rx => aqRx h p v (logged.dma mem (RunService.region_dma rx)) rx

omit [Kernel.Proofs.NetworkConfig] in
theorem adminPending (same : adminView y.nic.dev = adminView x.nic.dev)
    (pending : Pending cmd (post x.nic.dev cmd)) : Pending cmd (post y.nic.dev cmd) := by
  have h : Pending cmd (post (adminView x.nic.dev) cmd) :=
    ⟨pending.idle,pending.finished,pending.disabled,pending.clean,pending.head,
      pending.tail,pending.sq,pending.cq⟩
  rw [← same] at h
  exact ⟨h.idle,h.finished,h.disabled,h.clean,h.head,h.tail,h.sq,h.cq⟩

structure AdminCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (cmd : DestroyCommand) (r : Nat) (live : List RxCompletion)
    (k : Nat) (x : PlatformState) : Prop where
  boot : Booted pin w e b
  covered : CoveredPrefix e sig b k
  active : RunService.Active e sig b r live k x
  idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k
  pending : Pending cmd (post x.nic.dev cmd)
  back : VisitBacking x

theorem AdminCut.preserves (h : AdminCut w e sig b cmd r live k x)
    (s : BeforeAdminBell w e sig k x y o) : RunService.Preserves e sig k x y o := by
  apply s.effects.2.1
  rw [← h.active.scheduled.actual]
  exact h.idle.empty

theorem AdminCut.advance (h : AdminCut w e sig b cmd r live k x)
    (edge : Edge e sig k x y o) (s : BeforeAdminBell w e sig k x y o) :
    AdminCut w e sig b cmd r live (k+1) y := by
  have start := h.active.scheduled.actual
  have path : Span e sig DmaRun.KernelData k x (k+1) y :=
    (Span.zero _ _).snoc edge s.effects.1
  obtain ⟨idle,same⟩ := h.idle.through h.boot start h.covered path
  exact ⟨h.boot,(edge.actual start h.covered).1,(h.active.edge edge (h.preserves s)).1,idle,
    adminPending same h.pending,h.back.journal edge s.effects.2.2⟩

theorem AdminCut.through (h : AdminCut w e sig b cmd r live k x)
    (path : Span e sig (BeforeAdminBell w e sig) k x j y) :
    AdminCut w e sig b cmd r live j y :=
  path.fold (AdminCut w e sig b cmd r live) h fun _ _ _ _ pre edge tick =>
    pre.advance edge tick

theorem AdminCut.slotReady (h : AdminCut w e sig b cmd r live j y)
    (rd : SlotModel.HighCert.Ready w e y) (state : SlotModel.KernelState y)
    (maps : NicBar.Tables x.cpu.external x.cpu.CR3) (held : SlotModel.Kept x y) :
    NicBar.SlotReady w e y :=
  ⟨rd.toReady,state.segments,maps.kept held,h.back.bar⟩

theorem AdminCut.setup (h : AdminCut w e sig b cmd r live k x)
    (path : Span e sig (OtherStep P w e sig) k x j y) :
    AdminCut w e sig b cmd r live j y :=
  h.through (path.map fun _ _ _ _ _ hit => .inl ⟨P,hit⟩)

end Kernel.Proofs.Direct.NetRun.DenialVisit
