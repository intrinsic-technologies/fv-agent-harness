import Harness.Proofs.FamilyChoice
import Kernel.Proofs.ConfiguredImage
import Harness.Proofs.BusData
import Harness.Spec.Platform.BusChunks
import Harness.Spec.Platform.Route
import X86Proofs.Lift.Literal

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
noncomputable section

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}

def Image (m : Ram) := ∀ a v, ElfReadOnlyByte large.kernelBytes a v → m[a]? = some v

theorem image (proof : ConfinementGuarantee large deploymentDestination)
    (r : KernelRun) (n : Nat) (covered : r.Covered n) :
    Image (r.state n).cpu.external :=
  (proof.confinement.kernelImage _ _ r.signals _ r.boot n covered).1

theorem kernelHeaders : Kernel.Proofs.Direct.SameHeaders large.kernelBytes :=
  Kernel.Proofs.Configured.headers deploymentDestination

private theorem beforeFilter (i : Nat) (lt : i < filterOffset) :
    baByte large.kernelBytes i = baByte pinnedKernel.kernelBytes i :=
  Kernel.Proofs.Configured.fixed deploymentDestination i (by unfold configurable; omega)

theorem Slice.linked (h : Slice p bs) {x : Word × UInt8} (mem : x ∈ codeRange p bs) :
    ElfReadOnlyByte large.kernelBytes x.1 x.2 ∧ Regular x.1 := by
  obtain ⟨j,rfl⟩ := (mem_codeRange_iff _ _ _).mp mem
  have lo := h.lo
  have hi := h.hi
  have len := j.isLt
  have addr : (p + BitVec.ofNat 64 j.val).toNat = p.toNat + j.val := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := j.val) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨0,p.toNat - 0x200000 + j.val,?_,?_,?_,?_⟩,?_⟩
  · simp only [ElfReadOnlyLoad,kernelHeaders.count,kernelHeaders.text]
    decide
  · rw [kernelHeaders.text]
    change _ < 0xbd97
    omega
  · rw [kernelHeaders.text]
    apply BitVec.eq_of_toNat_eq
    rw [addr,BitVec.toNat_ofNat]
    change p.toNat + j.val = (0x200000 + (p.toNat - 0x200000 + j.val)) % 2^64
    omega
  · rw [kernelHeaders.text]
    change _ = baByte large.kernelBytes (0x1000 + (p.toNat - 0x200000 + j.val))
    rw [beforeFilter (0x1000 + (p.toNat - 0x200000 + j.val)) (by unfold filterOffset; omega)]
    exact h.atByte _ j.isLt
  · simp only [Regular,addr,ceiling]
    omega

theorem Slice.fetch (h : Slice p bs) (loaded : Image s.external.ram) :
    @CodeIn Uart.Bus _ layout (codeRange p bs) s := by
  intro x mem
  obtain ⟨elf,ok⟩ := h.linked mem
  exact ⟨Nat.lt_of_lt_of_le ok.2 (by decide : ceiling ≤ 2^32),loaded _ _ elf,ok⟩

theorem writeCountCode : Slice 0x2028b4 [0x89,0x08] := by
  constructor
  · decide
  · decide
  · kernel_rfl

end JobChannel.HTTPS.Agent.Low
