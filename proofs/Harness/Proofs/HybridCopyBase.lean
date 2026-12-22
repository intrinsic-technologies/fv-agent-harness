import Harness.Proofs.HybridCopyBridge

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}
open Startup Startup.Window
variable {live : Present}

theorem Span.ofBase (pages : Sparse (homeOf who) live mem)
    (a : Startup.Window.Span live buf.toNat n) :
    Span mem who buf n d (userAt (homeOf who) buf) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have valid := mappedAfter a hj
    rw [←advancedVA a hj,mappedEntry who valid]
    exact leafRead valid pages
  · intro j hj
    change _ = some (userByte who buf j)
    rw [userByte_shift who a hj,←advancedVA a hj]
    exact mappedLeaf (mappedAfter a hj) pages
  · intro j hj _
    have valid := mappedAfter a hj
    rw [←advancedVA a hj,mappedEntry who valid,ramReadU64_eq_memLoad,leafValue valid pages]
    suffices hit : value (homeOf who) (page (buf + num j).toNat) &&& Hybrid.need false true =
        Hybrid.need false true from
      ((Hybrid.need_iff _ _ _).mp hit).2.2 rfl
    apply BitVec.eq_of_toNat_eq
    rw [value,RingThree.word,BitVec.toNat_and,BitVec.toNat_ofNat]
    change _ &&& (2^3-1) = 7
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

theorem Context.ofBase (ctx : CopyContext r k root who live buf n) :
    Context r k root who buf n d (userAt (homeOf who) buf) :=
  ⟨ctx.map,ctx.words,Span.ofBase ctx.sparse ctx.span,ctx.resident⟩

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
