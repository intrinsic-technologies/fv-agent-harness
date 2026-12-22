import Harness.Proofs.Controller.ReadThrough
import Harness.Proofs.Controller.DriveLiterals
import Harness.Proofs.Controller.DriveRefresh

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

open JobChannel.Broker
variable {ed : Edition} {cfg : Harness.Config} {seed : Ram} {p w : Cpu a pages}

open Writing

theorem literals (a : Home) (ed : Edition) (seed : Ram) :
    Constants (start a (Built.image ed) ed seed) ed := by
  have loaded := installed a seed (Built.file ed)
  refine ⟨?_,?_,?_⟩
  · intro l
    obtain ⟨chunk,fit⟩ := literalStored ed l
    have eq : constantAt ed l.address = bump initialAddr (offset ed l.address) := by
      cases ed <;> cases l <;> rfl
    rw [eq]; exact loaded.stable chunk fit
  · intro tool
    obtain ⟨name,_,fit,_⟩ := nameStored ed tool
    have eq : toolAddr ed tool = bump initialAddr (offset ed (0x1a70+12*tool.tag.toNat)) := by
      cases ed <;> cases tool <;> rfl
    rw [eq]; exact loaded.stable name fit
  · intro tool
    obtain ⟨_,len,_,fit⟩ := nameStored ed tool
    have eq : bump (toolAddr ed tool) 11 =
        bump initialAddr (offset ed (0x1a70+12*tool.tag.toNat)+11) := by
      cases ed <;> cases tool <;> rfl
    rw [eq]
    apply loaded.stable (i := offset ed (0x1a70+12*tool.tag.toNat)+11) len
    rw [List.length_singleton, Nat.add_assoc]
    exact fit

end JobChannel.Controller.Slot2
