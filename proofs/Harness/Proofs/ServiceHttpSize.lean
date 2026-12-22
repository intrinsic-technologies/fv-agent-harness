import Harness.Proofs.ServiceHttpSizeBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {xs : Bytes}
    {ans : Option Nat} {ra : Word} {p : Word}

def sizeSlots (s : X86.State σ) (ra : Word) :=
  [gpr s 3,gpr s 12,gpr s 14,gpr s 15,gpr s 5,ra]

variable [StackModel σ]

omit [StackModel σ] [Bindings] [MemoryModel σ] [DataModel σ] trans event in
theorem WroteSize.last (h : WroteSize s t p ans) (m : u.external = t.external) :
    WroteSize s u p ans := by
  cases ans <;> rw [WroteSize,m] <;> exact h

structure SizeReturn (s t : X86.State σ) (ra : Word) (ans : Option Nat) : Prop where
  walk : Walk s t
  ready : ReadyToStep t
  target : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  eax : gpr t 0 = (passedSize ans).setWidth 64
  patch : ∃ u, Binary.Change s u ((stackPtr s).toNat-56) (stackPtr s).toNat ∧
    WroteSize u t (gpr s 2) ans

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
