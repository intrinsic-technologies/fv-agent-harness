import Kernel.Proofs.ProcessPipeVisitThrough
import Kernel.Proofs.ProcessPipeCallBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem VisitThrough.attribution (all : VisitThrough) : VisitAttribution := by
  intro w e sig b k t p wr xs boot first cov event
  obtain ⟨i,j,issuer,scalarCase⟩ := all boot first cov (Nat.lt_succ_self t) event
  exact ⟨i,j,issuer,fun number => (scalarCase number).1⟩

theorem VisitThrough.receipt (all : VisitThrough) : TransferReceipt := by
  intro w e sig b k t p wr xs i j l boot
  dsimp only
  intro first cov lt event issuer number next
  have role {v d} (source : Issuer pin (traceWith e sig b) k t p wr xs v d) :
      v = owner p wr :=
    physicalOwner boot (cov.mono (Nat.le_of_lt (Nat.lt_trans source.order.2 lt)))
      ⟨source.call.1,source.call.2.1⟩ source.endpoint
  obtain ⟨v,d,found,scalarCase⟩ := all boot first cov lt event
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (uniqueIssue found issuer (role found) (role issuer))
  exact (scalarCase number).2 next

end Kernel.Proofs.Direct.ProcessPipeVisit
