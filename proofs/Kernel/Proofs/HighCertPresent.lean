import Kernel.Proofs.HighCertSites
import Kernel.Proofs.Replay
import Kernel.Proofs.ResumeRoundTrip

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {D P : Addr → Prop} {x y : View} {a p : Addr} {m m' : Ram} {n : Nat}
variable {w : InitialWorld} {op : Form}

theorem Support.outside (hw : valid w) (h : Support D p) : ¬ MmioMemory w p := by
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  unfold Support Readable Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput inRO Dma Modules at h
  omega

theorem Support.stable (hw : valid w) (h : Support D p)
    (nd : Dma p → ¬ D p) : Resume.StableByte w p := by
  have deny : ¬ Dma p := by
    intro hp
    rcases h with ⟨_,hd⟩ | high
    · exact nd hp (hd hp)
    · unfold Dma at hp
      omega
  unfold Support Readable Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput inRO Dma Modules at h
  unfold Dma at deny
  constructor
  · change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
    omega
  · intro hit
    have nic := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit
    unfold NicMemory at nic
    rw [nic_addr hw] at nic
    change DeviceSafe p at nic
    unfold DeviceSafe at nic
    omega

theorem Available.declared (hm : restricted w m) (h : Available m p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  by_cases hp : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p
  · exact hp
  · have := h.2
    rw [hm p hp] at this
    contradiction

theorem LocalPresent.transfer (h : LocalPresent op)
    (pc : y.pc = x.pc) (regs : y.regs = x.regs) (flags : y.flags = x.flags)
    (fr : Frame (Available x.ram) x.ram y.ram) (g : op.guard x) :
    op.guard y ∧ ∀ sample, op.eval y sample = op.eval x sample := by
  have ey : y = {x with ram := y.ram} := by
    cases x; cases y
    simp only at pc regs flags
    subst_vars
    rfl
  rw [ey]
  exact h x _ fr g

end Kernel.Proofs.Direct.HighCert
