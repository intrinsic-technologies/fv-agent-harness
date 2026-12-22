import Harness.Proofs.ServiceStepsInstall
import Harness.Proofs.ServiceHttpReady
import Harness.Proofs.ServiceDecodeMemory

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging
open Secure
open Pipes (Tape)
variable {s t a b : CPU} {r : KernelRun} {k i j n l u v : Nat}
    {log : Tape} {env : Environment Mem} {p : Code.Port}
    {e : Secure.Event Mem} {es : List (Secure.Event Mem)}

open Http Http.Cpu
variable {x : Word}

theorem Installed.decoder (h : Installed r k s) : Decode.Loaded s.external := by
  have area : ∀ x n, Decode.Area x n → Area x n := by
    intro x n ok; unfold Decode.Area at ok; unfold Area; omega
  refine ⟨?_,?_,?_⟩
  · intro t eq i lt
    rw [eq]; exact h.text.mapped i lt
  · intro t eq x n ok
    exact (h.live.perms (area x n ok)).1.of_external_eq eq
  · intro t eq x n ok
    exact (h.live.perms (area x n ok)).2.of_external_eq eq

theorem Backed.readBytes (h : Backed s.external.ram) (ok : Area x n) :
    ∀ i, i < n → DataReadable s (bump x i) 1 :=
  fun _ hi => (h.perms (ok.part (by omega))).1

theorem Backed.block (h : Backed s.external.ram) : BlockSpace s :=
  ⟨(h.perms (by unfold Area; decide)).1,(h.perms (by unfold Area; decide)).1,
    (h.perms (by unfold Area; decide)).2,(h.perms (by unfold Area; decide)).2,
    h.range (by unfold Area; decide) (by decide),h.readBytes (by unfold Area; decide)⟩

theorem Backed.line (h : Backed s.external.ram) : LineSpace s :=
  ⟨h.block,(h.perms (by unfold Area; decide)).1,(h.perms (by unfold Area; decide)).2,
    h.range (by unfold Area; decide) (by decide),h.readBytes (by unfold Area; decide)⟩

theorem Backed.input (h : Backed s.external.ram) : WritableRange s Http.Cpu.inBuf 16396 :=
  h.range (by unfold Area; decide) (by decide)

theorem Backed.key (h : Backed s.external.ram) :
    DataReadable s lengthPtr 4 ∧ ∀ i, i < 1024 → DataReadable s (bump keyPtr i) 1 :=
  ⟨(h.perms (by unfold Area; decide)).1,h.readBytes (by unfold Area; decide)⟩

theorem Loads.parser (loads : Loads s.external.ram) (live : Backed s.external.ram) :
    ParserAccess s :=
  ⟨live.line,live.range (by unfold Area; decide) (by decide),
    loads.blank (by decide) (by decide) (by decide),loads.blank (by decide) (by decide) (by decide),
    loads.blank (by decide) (by decide) (by decide)⟩

theorem Loads.emptyInput (loads : Loads s.external.ram) :
    ∀ x : Word, 0x10016067c ≤ x.toNat → x.toNat < 0x100164688 →
    PhysicalMemory.read s.external x = some 0 := by
  intro x low high
  rw [atPhys _ (.inl (by omega)),loads.zero _ (by omega) (by omega)]

end JobChannel.HTTPS.Agent.ServiceElf.Slot
