import Kernel.Proofs.HighCopyFirstBacking
import Kernel.Proofs.NicBarSlotLive
import Kernel.Proofs.AssemblyPhysicalFamily
import Kernel.Proofs.RunServiceOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {i : Fin 16} {o : StepObs} {V : Resume.Post}

structure VisitBacking (x : PlatformState) : Prop where
  bar : NicBar.Backed x.cpu.external
  dma : FlowCert.DmaBacked x.cpu.external

theorem VisitBacking.first (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) : VisitBacking (traceWith e sig b k) :=
  ⟨(NicBar.Backed.boot hb).transfer (BootLayout.firstPresent hb first (Nat.zero_le k) (Nat.le_refl _)),
    (BootLayout.firstWriteBacking hb first).1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem VisitBacking.journal (h : VisitBacking x) (edge : Edge e sig k x y o)
    (log : MacLog.Replays e (raiseSignal (sig k) x)) : VisitBacking y :=
  ⟨h.bar.transfer (SlotModel.HighCert.replayPresent edge log),RunService.replay_aperture edge log h.dma⟩

theorem VisitBacking.user (h : VisitBacking x) (hw : valid w) (edge : Edge e sig k x y o)
    (log : UserRun.UserEdge w e sig b i k x y o) : VisitBacking y := by
  refine ⟨?_,log.dma edge h.dma⟩
  obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
  have frame := NicBar.mmioQuiet log.reads step
  rw [(raised_fields (sig k) x).2.2.2.2.1] at frame
  apply NicBar.Backed.service
  intro p lo hi
  rw [frame p (by unfold MmioMemory; rw [nic_addr hw]; exact .inl ⟨lo,hi⟩)]
  exact h.bar p lo hi

theorem VisitBacking.through (h : VisitBacking x)
    (path : Span e sig (PhysicalTick H w e sig b) k x l y) : VisitBacking y :=
  path.fold (fun _ a => VisitBacking a) h fun _ _ _ _ old edge step =>
    old.journal edge step.transport.1.1.2.replays

def WithBacking (H : Invariant) : Invariant := fun w e sig b k x =>
  H w e sig b k x ∧ VisitBacking x

theorem PhysicalStart.withBacking (initial : PhysicalStart H) : PhysicalStart (WithBacking H) where
  initial hb first := ⟨initial.initial hb first,.first hb first⟩
  user p src tr log h := ⟨initial.user p src tr log h.1,h.2.user p.boot.1 tr.edge log⟩
  iret p src irq h :=
    ⟨initial.iret p src irq h.1,h.2.journal irq.trip.leave irq.leaveReplays⟩

theorem PhysicalEntry.forgetBacking (h : PhysicalEntry (WithBacking H) w e sig b k i) :
    PhysicalEntry H w e sig b k i :=
  ⟨h.start,h.src,h.tr,h.log,h.here,h.before,h.balance,h.calibrated,h.pid,
    ⟨h.prior.1,h.prior.2.1⟩,⟨h.current.1,h.current.2.1⟩⟩

theorem PhysicalEntry.backing (h : PhysicalEntry (WithBacking H) w e sig b k i) :
    VisitBacking (traceWith e sig b (k+1)) := h.current.2.2

theorem PhysicalTick.withBacking (h : PhysicalTick H w e sig b k x y o)
    (edge : Edge e sig k x y o) : PhysicalTick (WithBacking H) w e sig b k x y o := by
  refine ⟨h.priv,h.transport,h.clock,h.pid,?_⟩
  rintro ⟨held,old,back⟩
  have next := h.carry ⟨held,old⟩
  exact ⟨next.1,next.2,back.journal edge h.transport.1.1.2.replays⟩

theorem PhysicalPlan.withBacking (h : PhysicalPlan H w e sig b V k x) :
    PhysicalPlan (WithBacking H) w e sig b V k x := by
  obtain ⟨n,pos,path⟩ := h
  exact ⟨n,pos,path.map fun _ _ _ _ edge step => step.withBacking edge⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
