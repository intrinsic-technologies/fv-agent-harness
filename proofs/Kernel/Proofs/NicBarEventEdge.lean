import Kernel.Proofs.NicBarEventBytes

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees Kernel.Spec.Platform
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {h q : Nat} {up : Bool}

def EventEdge (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  (t.nic.ctrl.produced = s.nic.ctrl.produced ∧ t.nic.ctrl.link = s.nic.ctrl.link ∧
    t.journal = s.journal ∧ t.ram = s.ram) ∨
  (t.nic.ctrl.produced = s.nic.ctrl.produced + 1 ∧
   s.nic.ctrl.produced < s.nic.ctrl.credits ∧
   DmaRun.Burst s t (.aenq s.nic.ctrl.produced) (Dma.aenqAddresses s.nic.ctrl.produced) ∧
   Frame (fun a => ¬ eventSlot s.nic.ctrl.produced a) s.ram t.ram ∧
   ∃ ev, EventAt t.ram s.nic.ctrl.produced ev ∧ t.nic.ctrl.link = eventLink ev s.nic.ctrl.link)

private theorem offer_same (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    let a := offerEvent s i
    a.nic.ctrl.produced = s.nic.ctrl.produced ∧ a.nic.ctrl.link = s.nic.ctrl.link ∧
    a.journal = s.journal ∧ a.ram = s.ram ∧ a.nic.ctrl.credits = s.nic.ctrl.credits := by
  dsimp only [offerEvent]
  split
  · split
    · split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem eventSuffix_edge (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : AenqRegs cfg s.ram) :
    EventEdge s (eventSuffix s i) := by
  let a := offerEvent s i
  obtain ⟨count,level,log,ram,credits⟩ := offer_same s i
  change EventEdge s (sendEvent a i)
  have old : a.ram = s.ram := ram
  rcases sendEvent_cases a i (by rw [old]; exact regs) with eq | ⟨data,_,_,sz,_,space,eq⟩
  · rw [eq]
    exact .inl ⟨count,level,log,ram⟩
  · rw [eq]
    let ev := ByteArray.mk data
    have stores := DmaRun.event_stores a dma ev sz
      (field ev 4 1 / 2 * 2 + phase a.nic.ctrl.produced 16)
    have result : (eventCommit a ev).ram = eventImage a.ram a.nic.ctrl.produced ev :=
      eventBlock.ram dma a sz
    have before : a.nic.ctrl.produced = s.nic.ctrl.produced := count
    rw [before,old] at result
    right
    refine ⟨congrArg (· + 1) count,?_,?_,?_,ev,?_,congrArg (eventLink ev) level⟩
    · rw [← count,← credits]
      exact space
    · rw [← count]
      unfold DmaRun.Burst
      rw [← log]
      exact stores.log
    · rw [result]
      exact eventImage.frame _ _ _
    · rw [result]
      exact eventImage.bytes _ _ sz

theorem EventEdge.bounds (edge : EventEdge s t) :
    s.nic.ctrl.produced ≤ t.nic.ctrl.produced ∧ t.nic.ctrl.produced ≤ s.nic.ctrl.produced+1 := by
  rcases edge with ⟨eq,_⟩|⟨eq,_⟩ <;> omega

theorem EventEdge.journal (edge : EventEdge s t) (start : Dma.aenqWrites s.journal = [])
    (inc : t.nic.ctrl.produced = s.nic.ctrl.produced + 1) :
    (Dma.aenqWrites t.journal).map (fun w => w.addr.toNat) =
      Dma.aenqAddresses s.nic.ctrl.produced := by
  rcases edge with ⟨eq,_⟩|⟨_,_,burst,_⟩
  · omega
  · exact (burst.aenq start).1

theorem EventEdge.saved (edge : EventEdge s t) (used : q < s.nic.ctrl.produced)
    (room : t.nic.ctrl.produced ≤ q + 16) : Frame (eventSlot q) s.ram t.ram := by
  rcases edge with ⟨_,_,_,ram⟩|⟨eq,_,_,keep,_⟩
  · rw [ram]
    exact .refl _
  · exact keep.mono fun _ hit => eventSlot.disjoint hit (by omega) (by omega) (by omega)

end Kernel.Proofs.Direct.NicBar
