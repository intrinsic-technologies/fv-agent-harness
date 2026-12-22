import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.LoaderSpanScrub
import Kernel.Proofs.PrepPlanSafety

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev Bank (m : Ram) := Backed m ⟨0x100000,0x3ff00000⟩

variable {m r : Ram} {cpu : X86.State Ram} {s t : GrubBoot.State}
variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}

theorem bank_after (bank : Bank m) (ctx : PrepNmi.Context false cpu)
    (fr : Frame (fun p => ¬ PrepNmi.Scratch false p) m cpu.external) :
    Bank cpu.external := by
  intro p hp
  change (peek cpu.external p).isSome
  by_cases h : PrepNmi.Scratch false p
  · exact ctx.backed p h
  rw [fr p h]
  exact bank p hp

theorem zero_after (zero : LoaderSpan.Zeroed m bootScratch)
    (fr : Frame (fun p => ¬ PrepNmi.Scratch false p) m r) :
    LoaderSpan.Zeroed r bootScratch := by
  intro p hp
  have out : ¬ PrepNmi.Scratch false p := by
    change 0x803000 ≤ p.toNat ∧ p.toNat < 0x804000 at hp
    change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
    omega
  change peek r p = some 0
  rw [fr p out]
  exact zero p hp

variable [Kernel.Proofs.NetworkConfig]

theorem rejected (reset : PrepPlan.Reset s) (unsupported : ¬ h.Supported)
    (pci : t.pci = s.pci) (halt : t.cpu.RIP = 0x2074a0) :
    PrepPlan.Outcome w e l h m t ∧ ¬ h.Supported := by
  refine ⟨.inr ⟨halt,?_⟩,unsupported⟩
  unfold PrepPlan.Reset
  rw [pci]
  exact reset

end Kernel.Proofs.Direct.PrepQuiet
