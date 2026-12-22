import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

abbrev ProtectedOffset (i : Nat) : Prop :=
  pcAt i ≠ pcAt 0x49b8 ∧ pcAt i ≠ pcAt 0x1a82 ∧ pcAt i ≠ pcAt 0x18cc

variable [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
  [trans : Translate_Linear_To_Physical.Semantics σ]
  [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

structure ProtectedPath (root s : X86.State σ) (i : Nat) : Prop extends CertPath root s i where
  safe : ProtectedWalk root s

variable {root s t : X86.State σ} {i j : Nat}

theorem ProtectedPath.start (h : Http.Cpu.At s i) : ProtectedPath s s i :=
  ⟨CertPath.start h, .nil _⟩

theorem ProtectedPath.forget (h : ProtectedPath root s i) : Http.Cpu.Path root s i :=
  h.toCertPath.forget

theorem ProtectedPath.join (h : ProtectedPath root s i) (k : ProtectedPath s t j) :
    ProtectedPath root t j :=
  ⟨h.toCertPath.join k.toCertPath, h.safe.join k.safe⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
