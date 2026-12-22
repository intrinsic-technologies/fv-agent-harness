import Kernel.Proofs.HighCopyStackSuccess
import Kernel.Proofs.HighCopyStackKernel
import Kernel.Proofs.HighCertBulk

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCopy (RxLog TxLog packet_at)
open Direct.RunService (Held source Reading)
open Kernel.Proofs.Direct.UserCopy.Bulk (Buffers Result)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace HighCert
open Direct.HighCert (OffKey Protects mask_buffers mask_bulk_log)
open Kernel.Proofs.Direct.UserCopy.Bulk (Success user journal)
variable {w : InitialWorld} {va len : Addr} {i : Fin 16} {m : Ram} {wr : Bool}

theorem guarded_success (hw : valid w) (ne : len ≠ 0)
    (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, UserCopy.Bulk.Request m wr i va len s ret x → user (!wr) x = k →
      Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram → OffKey w q len.toNat →
      Protects w J → (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      Guarded w D J n x (Success wr i va q len s ret x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.success ne good
  refine ⟨n,?_⟩
  intro D J k q s ret x req arg buf off safe record
  have proof := run (J := J) (mask_request hw req) arg (mask_buffers hw buf off)
    (fun a v log => record a v (mask_bulk_log hw buf.tree off log))
  apply ((proof.ofShadow hw safe).fixed hw safe).weaken
  rintro y ⟨⟨z,post,out⟩,keep⟩
  exact out.bulk_success keep hw buf.tree off post

end HighCert
highcopy_stack_rule HighCert.guarded_copy

end Kernel.Proofs.Direct.SlotModel.StackOnly
