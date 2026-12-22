import Harness.Proofs.Controller.SlotResult
import Harness.Proofs.Controller.PackedPrompt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

variable {ed : Edition} {cfg : Harness.Config}

def Success (a : Home) (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (seed : Ram) : Prop :=
  ∃ t r x d raw z u, Walk (start a img ed seed) t ∧
    WriteTrace t (Harness.request cfg []) (allAtOnce cfg) r x d raw z ∧
    d ++ z.sent = (Harness.Frame.request (Harness.request cfg [])).bytes ∧
    z.pending ++ raw = [] ∧ z.unused = [] ∧ z.returned = true ∧
    Compiled.Cursor sendCode z.state u 0x12c ∧ Advanced img t u 0x12c []

theorem success (a : Home) (seed : Ram) (f : File img ed cfg) : Success a img ed cfg seed := by
  obtain ⟨n,⟨t,path⟩,all⟩ := sends a seed f
  obtain ⟨⟨r,x,d,raw,z,trace⟩,every⟩ := (all t path).2 (allAtOnce cfg)
  have result := (every _ _ _ _ _ trace).1
  rw [entire f] at result
  obtain ⟨returned,u,tail,advance⟩ := result.endState
  exact ⟨t,r,x,d,raw,z,u,⟨n,path⟩,trace,result.sent,result.pending,
    List.map_eq_nil_iff.mp result.rest,returned,tail,advance⟩

end JobChannel.Controller.Slot2
