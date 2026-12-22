import Harness.Proofs.ServiceLaunchSites
import Harness.Proofs.ServiceLaunchOutput

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

section
omit [Bindings]
theorem low32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
end

variable [DataModel σ] {x : Word} {p : ByteArray}

structure Source (s : X86.State σ) (x : Word) (p : ByteArray) : Prop where
  read : ∀ i, i < 4096 → DataReadable s (bump x i) 1
  value : ∀ i, i < 4096 → memLoad s.external (bump x i) 8 = (baByte p i).toBitVec

theorem Source.same (page : Source s x p) (mem : t.external = s.external) :
    Source t x p := ⟨fun i hi => (page.read i hi).of_external_eq mem, by rw [mem]; exact page.value⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
