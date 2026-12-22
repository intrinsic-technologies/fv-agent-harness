import Kernel.Proofs.HighCertBulk
import Kernel.Proofs.UserCopyRunLowPolicy

namespace Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.UserCopy.Bulk (Result user)
open Direct.HighCert (Protects)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld}

theorem guarded_low (hw : valid w) (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {D J q s ret x}, Request m wr i va len s ret x → user (!wr) x = q →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 → Low i q len s x.ram) →
      Protects w J →
      (wr = true → ∀ a v, (c6iMetalLayout.slotRange i).contains a → J a v) →
      HighCert.Guarded w D J n x (Result wr i va q len s ret x) := by
  obtain ⟨n,run⟩ := HighCert.guarded_copy hw m wr i va len
  refine ⟨n,?_⟩
  intro D J q s ret x h eq b safe record
  subst q
  exact guarded_outside (run h (fun ne ok => (b ne ok).buffers D wr)
    (fun ne ok => (b ne ok).offKey hw) (fun _ _ => Low.protects hw safe)
    (fun ne ok => (b ne ok).journal record))

theorem guarded_slot (hw : valid w) (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {q s ret x}, Request m wr i va len s ret x → user (!wr) x = q →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 → Low i q len s x.ram) →
      HighCert.Guarded w (fun _ => False) (slotStores wr i) n x
        (Result wr i va q len s ret x) := by
  obtain ⟨n,run⟩ := guarded_low hw m wr i va len
  exact ⟨n,fun h eq b => run h eq b (slotStores.protects hw wr i)
    (fun write _ _ hit => ⟨write,hit⟩)⟩

end Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk
