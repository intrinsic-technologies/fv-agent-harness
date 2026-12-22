import Kernel.Proofs.NicBarEventEdge
import Kernel.Proofs.NicBarEventRead

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees Kernel.Spec.Platform
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

structure EventTrace (x y : PlatformState) (o : StepObs) : Prop where
  bounds : x.nic.dev.ctrl.produced ≤ y.nic.dev.ctrl.produced ∧
    y.nic.dev.ctrl.produced ≤ x.nic.dev.ctrl.produced + 1
  saved : ∀ {q}, q < x.nic.dev.ctrl.produced → y.nic.dev.ctrl.produced ≤ q+16 →
    Frame (eventSlot q) x.cpu.external y.cpu.external
  steady : y.nic.dev.ctrl.produced = x.nic.dev.ctrl.produced →
    y.nic.dev.ctrl.link = x.nic.dev.ctrl.link ∧ Dma.aenqWrites o.deviceJournal = []
  fresh : y.nic.dev.ctrl.produced = x.nic.dev.ctrl.produced + 1 →
    (Dma.aenqWrites o.deviceJournal).map (fun w => w.addr.toNat) =
      Dma.aenqAddresses x.nic.dev.ctrl.produced ∧
    ∃ ev, EventAt y.cpu.external x.nic.dev.ctrl.produced ev ∧
      y.nic.dev.ctrl.link = eventLink ev x.nic.dev.ctrl.link

variable {cfg : Ena.Config} {m n : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {x y : PlatformState} {o : StepObs}

theorem EventEdge.trace (edge : EventEdge s t) (start : Dma.aenqWrites s.journal = [])
    (before : s.nic.ctrl.produced = x.nic.dev.ctrl.produced)
    (beforeLink : s.nic.ctrl.link = x.nic.dev.ctrl.link)
    (beforeFrame : Frame EventPage x.cpu.external s.ram)
    (after : y.nic.dev.ctrl.produced = t.nic.ctrl.produced)
    (afterLink : y.nic.dev.ctrl.link = t.nic.ctrl.link)
    (afterFrame : Frame EventPage t.ram y.cpu.external)
    (log : Dma.aenqWrites o.deviceJournal = Dma.aenqWrites t.journal) :
    EventTrace x y o := by
  constructor
  · rw [after,← before]
    exact edge.bounds
  · intro q used room
    rw [← before] at used
    rw [after] at room
    exact ((beforeFrame.mono fun _ => eventSlot.page).trans (edge.saved used room)).trans
      (afterFrame.mono fun _ => eventSlot.page)
  · intro same
    rw [after,← before] at same
    rcases edge with ⟨_,level,no,_⟩|⟨inc,_⟩
    · exact ⟨afterLink.trans (level.trans beforeLink),by rw [log,no,start]⟩
    · omega
  · intro inc
    rw [after,← before] at inc
    rw [log,← before]
    refine ⟨edge.journal start inc,?_⟩
    rcases edge with ⟨same,_⟩|⟨_,_,_,_,ev,item,level⟩
    · omega
    · exact ⟨ev,item.frame (afterFrame.mono fun _ => eventSlot.page),
        afterLink.trans (level.trans (congrArg (eventLink ev) beforeLink))⟩

theorem EventTrace.observed (edge : EventTrace x y o)
    (inc : y.nic.dev.ctrl.produced = x.nic.dev.ctrl.produced + 1)
    (slotFrame : Frame (eventSlot x.nic.dev.ctrl.produced) y.cpu.external n)
    (group : ramReadU16 n (eventDst x.nic.dev.ctrl.produced) = 0)
    (flags : ramReadByte n (eventDst x.nic.dev.ctrl.produced + 4) =
      (eventPhase x.nic.dev.ctrl.produced).toUInt8)
    (bit : ramReadU32 n (eventDst x.nic.dev.ctrl.produced + 16) &&& 1 = 1) :
    let dst := eventDst x.nic.dev.ctrl.produced
    y.nic.dev.ctrl.link = true ∧
    (Dma.aenqWrites o.deviceJournal).map (fun w => w.addr.toNat) =
      Dma.aenqAddresses x.nic.dev.ctrl.produced ∧
    ramReadU16 y.cpu.external dst = 0 ∧
    ramReadByte y.cpu.external (dst + 4) = (eventPhase x.nic.dev.ctrl.produced).toUInt8 ∧
    ramReadU32 y.cpu.external (dst + 16) &&& 1 = 1 := by
  obtain ⟨log,ev,item,link⟩ := edge.fresh inc
  have sample := item.frame slotFrame
  refine ⟨link.trans (sample.linkUp _ group bit),log,?_,
    item.flags.trans (sample.flags.symm.trans flags),item.dataBit.mpr (sample.dataBit.mp bit)⟩
  apply UInt16.toNat_inj.mp
  exact item.group.trans (sample.group.symm.trans (congrArg UInt16.toNat group))

end Kernel.Proofs.Direct.NicBar
