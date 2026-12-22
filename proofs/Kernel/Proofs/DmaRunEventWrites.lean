import Kernel.Proofs.DmaRunEvent
import Kernel.Proofs.DmaRunWrites

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}

theorem EventPhase.writes (h : EventPhase s t i) :
    WritesIn s t (fun a => 0x1607000 ≤ a ∧ a < 0x1607400) := by
  rcases h with rfl | ⟨_,_,_,_,_,_,_,_,burst⟩
  · exact .refl _
  apply burst.writesIn
  intro a ha
  unfold Dma.aenqAddresses at ha
  obtain ⟨off,mem,rfl⟩ := List.mem_map.mp ha
  have bound : ∀ j ∈ ([0,1,2,3] ++ (List.range 59).map (· + 5) ++ [4] : List Nat),
      j < 64 := by decide
  have := bound off mem
  change 0x1607000 ≤ 0x1607000 + 64 * (s.nic.ctrl.produced % 16) + off ∧
    0x1607000 + 64 * (s.nic.ctrl.produced % 16) + off < 0x1607400
  omega

theorem eventSuffix_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AenqRegs cfg s.ram) :
    WritesIn s (NicBar.eventSuffix s i) (fun a => 0x1607000 ≤ a ∧ a < 0x1607400) := by
  have offer : WritesIn s (NicBar.offerEvent s i) (fun a => 0x1607000 ≤ a ∧ a < 0x1607400) := by
    dsimp only [NicBar.offerEvent]
    split
    · split
      · split
        · exact (WritesIn.refl s).ctrl _
        · exact .refl _
      · exact .refl _
    · exact .refl _
  exact offer.trans (send_event _ i dma (by rw [NicBar.offerEvent_ram]; exact regs)).writes

end Kernel.Proofs.Direct.DmaRun
