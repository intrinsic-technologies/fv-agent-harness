import Harness.Proofs.ProcessDisclosureHandler
import Harness.Proofs.ProcessDisclosureSingle
import Harness.Proofs.ProcessDisclosureInputs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct Kernel.Proofs.Direct.SlotModel
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {row : Row} {e : Event} {u v t k n : Nat} {sp ret : Addr}

theorem selectedAt (read : PipeRead r row e)
    (args : ProcessPipeCall.Arguments r.state e.issue (view (r.state u)))
    (indexOf : ∀ f, FsRun.number (fsRam r u) 1 f = FsRun.number (fsRam r e.issue) 1 f)
    (fieldsOf : ∀ (f : Fin 32) (o : Fin 128), FsRun.number (fsRam r e.issue) 1 f = o.val + 1 →
      FsRun.fileKind (fsRam r u) (o.val+1) = FsRun.fileKind (fsRam r e.issue) (o.val+1) ∧
      FsRun.object (fsRam r u) (o.val+1) = FsRun.object (fsRam r e.issue) (o.val+1)) :
    ∃ o, SysRead.Used 1 (view (r.state u)) o ∧ SysRead.tag (r.state u).cpu.external o = 3 ∧
      (SysRead.object (r.state u).cpu.external o).toNat = row.val := by
  obtain ⟨_,fd,_,f,o,num,⟨index,_⟩,kind,obj⟩ := read
  obtain ⟨tag,id⟩ := fieldsOf f o index
  unfold FsRun.fileKind at tag
  unfold FsRun.object at id
  rw [Nat.add_sub_cancel] at tag id
  obtain ⟨kt,ot⟩ := ProcessPipeCall.fields (fsRam r u) o
  refine ⟨o,⟨f,?_,?_⟩,?_,ot.trans (id.trans obj)⟩
  · rw [args.fd]
    apply BitVec.eq_of_toNat_eq
    rw [bump,addr_nat (by omega : f.val < 2^64)]
    exact fd.trans num.symm
  · exact (DwordCompare.Write.slotValue (fsRam r u) 1 f).trans
      ((FsRun.slot_read _ _ _).trans ((indexOf f).trans index))
  · exact BitVec.eq_of_toNat_eq (kt.trans (tag.trans kind))

end Harness.Proofs.ProcessDisclosure.Capture
