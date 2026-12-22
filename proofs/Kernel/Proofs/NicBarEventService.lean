import Kernel.Proofs.NicBarEventBytes

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m} {h : Nat} {up : Bool}

structure EventResult (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Nat) (up : Bool) : Prop where
  ring : EventRing t.nic t.ram h up
  frame : Frame (fun p => ¬ EventPage p) s.ram t.ram
  nic : t.nic = {s.nic with ctrl := {s.nic.ctrl with
    pendingEvents := t.nic.ctrl.pendingEvents, produced := t.nic.ctrl.produced,
    link := t.nic.ctrl.link}}
  tx : t.txFrames = s.txFrames

theorem EventResult.refl (ring : EventRing s.nic s.ram h up) : EventResult s s h up :=
  ⟨ring,.refl _,rfl,rfl⟩

theorem EventResult.trans (a : EventResult s t h up) (b : EventResult t u h up) :
    EventResult s u h up := by
  refine ⟨b.ring,a.frame.trans b.frame,?_,b.tx.trans a.tx⟩
  exact b.nic.trans (congrArg (fun d : Ena.Device => {d with ctrl := {d.ctrl with
    pendingEvents := u.nic.ctrl.pendingEvents, produced := u.nic.ctrl.produced,
    link := u.nic.ctrl.link}}) a.nic)

theorem EventRing.offer (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (ring : EventRing s.nic s.ram h up) : EventResult s (offerEvent s i) h up := by
  dsimp only [offerEvent]
  split
  · rename_i ev _
    split
    · rename_i yes
      split
      · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
        exact ⟨ring.enqueue (ev := ev) yes.1.2 yes.2,.refl _,rfl,rfl⟩
      · exact .refl ring
    · exact .refl ring
  · exact .refl ring

theorem EventRing.commit (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (ring : EventRing s.nic s.ram h up) (ev : ByteArray) (sz : ev.size = 64)
    (space : s.nic.ctrl.produced < s.nic.ctrl.credits) :
    EventResult s (eventCommit s ev) h up := by
  have stores := DmaRun.event_stores s dma ev sz
    (field ev 4 1 / 2 * 2 + phase s.nic.ctrl.produced 16)
  have dev : (eventCommit s ev).nic = DmaRun.drained s.nic (eventLink ev s.nic.ctrl.link) :=
    congrArg (fun d : Ena.Device => {d with ctrl :=
      (DmaRun.drained s.nic (eventLink ev s.nic.ctrl.link)).ctrl}) stores.nic
  have ram : (eventCommit s ev).ram = eventImage s.ram s.nic.ctrl.produced ev :=
    eventBlock.ram dma s sz
  have frame := eventImage.frame s.ram s.nic.ctrl.produced ev
  refine ⟨?_,?_,?_,stores.tx⟩
  · rw [dev,ram]
    exact ring.publish space (eventImage.bytes _ _ sz) frame
  · rw [ram]
    exact frame.mono fun _ away hit => away (eventSlot.page hit)
  · rw [dev]
    rfl

theorem EventRing.send (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (ring : EventRing s.nic s.ram h up)
    (regs : AenqRegs cfg s.ram) : EventResult s (sendEvent s i) h up := by
  rcases sendEvent_cases s i regs with eq | ⟨data,_,_,size,_,space,eq⟩
  · rw [eq]
    exact .refl ring
  · rw [eq]
    exact ring.commit s dma ⟨data⟩ size space

theorem EventRing.suffix (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (ring : EventRing s.nic s.ram h up)
    (regs : AenqRegs cfg s.ram) : EventResult s (eventSuffix s i) h up := by
  have first := ring.offer s i
  exact first.trans (first.ring.send _ i dma (by rw [offerEvent_ram]; exact regs))

end Kernel.Proofs.Direct.NicBar
