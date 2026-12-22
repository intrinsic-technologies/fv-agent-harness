import Kernel.Proofs.UserCopyNetTxProbe
import Kernel.Proofs.VisitTxSendPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.TxComplete (At phaseAm phase_ea phase_dma saved ip209610)
open Direct.SlotModel.NetRun.TxComplete.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k i j p : Nat} {z : View}

theorem sampleCopy (handler : KernelHandler w e sig) (inv : At w e z 0x209610 b) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (Cq.TxTick w e sig)) 1 k b (fun j c =>
      HighCert.Ready w e c ∧ KernelState c ∧ ∃ i a o,
      Span e sig (Cq.TxTick w e sig) k b i a ∧
      Direct.HighCert.Matches (fun _ => False) (view b) (view a) ∧
      NetRun.Sampled w e sig 0x209610
        (NetRun.test8X ((view b).ea phaseAm 6) 0x43 phaseAm 1) i a c o ∧
      Span e sig (Cq.TxTick w e sig) i a j c) := by
  have site := ip209610 ((view b).ea phaseAm 6)
  refine Live.single (G := Resume.Eligible sig)
    (I := fun i a => Span e sig (Cq.TxTick w e sig) k b i a ∧ HighCert.Ready w e a ∧
      KernelState a ∧ Direct.HighCert.Matches (fun _ => False) (view b) (view a))
    ⟨.zero _ _,inv.ready,inv.state,.refl _⟩ ?_ ?_
  · rintro i a _ _ ⟨path,rd,st,mt⟩ blocked
    have raised := rd.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) a) :=
      fun pending => blocked ⟨pending,raised.free,raised.run.movss⟩
    have ip : a.cpu.RIP = 0x209610 := mt.pc.trans inv.ip
    obtain ⟨c,o,s⟩ := NetRun.sample site rd clear ip
      (NetRun.probe_guard rd.aperture (phase_dma inv.r15 inv.r12) (phase_ea mt.regs)) (fun _ => rfl)
    obtain ⟨next,_,dk,cs,ss,carry⟩ := s.after
    have state : KernelState c := ⟨by rw [cs]; exact st.cs,by rw [ss]; exact st.ss,dk.segments st.data⟩
    have tick : Cq.TxTick w e sig i a c o := .inr (.inr
      ⟨_,_,s,by decide,by decide,fun _ => rfl,st.segments,
        _,_,_,_,_,_,Cq.cqPhase inv.r15 inv.r12,.inl rfl⟩)
    have away : CopyGuard.Away a.cpu.RIP := by rw [ip]; unfold CopyGuard.Away; decide
    exact ⟨c,o,s.edge,⟨tick,away.2.1,away.site⟩,⟨next,state,i,a,o,path,mt,s,(Span.zero _ _).snoc s.edge tick⟩,carry⟩
  · rintro i a _ _ ⟨path,rd,st,mt⟩ go
    have ip : a.cpu.RIP = 0x209610 := mt.pc.trans inv.ip
    have text : inText a.cpu.RIP := ip.symm ▸ site.bytes.1
    obtain ⟨d,c,o,r,irq⟩ := handler rd.toReady st.segments text go
    obtain ⟨next,_,res⟩ := (HighCert.phase irq).resume rd st.segments
    have en : Cq.TxTick w e sig i a d o := .inr (.inl
      ⟨⟨.enter rd st.segments (HighCert.phase irq),.enter irq⟩,
        by unfold Registry.PC.skip; rw [ip]; decide,by rw [ip]; decide,⟨fun _ => text,rd.masked⟩⟩)
    have lv : Cq.TxTick w e sig (i+1) d c r := .inr (.inl
      ⟨⟨.leave rd st.segments (HighCert.phase irq),.leave irq⟩,
        by unfold Registry.PC.skip; rw [irq.trip.delivery.rip]; decide,
        by rw [irq.trip.delivery.rip]; decide,NanoTime.Sys.pauseLeaveControl irq⟩)
    have away : CopyGuard.Away a.cpu.RIP := by rw [ip]; unfold CopyGuard.Away; decide
    have back : CopyGuard.Away d.cpu.RIP := by
      rw [irq.trip.delivery.rip]
      unfold CopyGuard.Away
      decide
    exact ⟨_,c,irq.trip.detour ⟨en,away.2.1,away.site⟩ ⟨lv,back.2.1,back.site⟩,
      ⟨(path.snoc irq.trip.enter en).snoc irq.trip.leave lv,next,irq.kernel st,mt.trans res⟩,
      irq.consumes⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_net_replay Kernel.Proofs.CopyNetTx [
  Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.hitFront =>
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf.Cq.hitFrontCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase.sample =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase.sampleCopy
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase.branch
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase.loop
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase.complete
