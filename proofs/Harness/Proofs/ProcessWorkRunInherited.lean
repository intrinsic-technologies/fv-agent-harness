import Harness.Proofs.ProcessWorkRunBody
import Harness.Proofs.ProcessWorkRunVectors
import Harness.Proofs.ProcessWorkRunReceipts
import Harness.Proofs.ProcessDisclosureStart
import Harness.Proofs.ProcessDisclosureParent
import Harness.Proofs.ProcessDisclosureBefore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run (Parent)
open JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared Harness.Proofs.ProcessDisclosure
open Kernel.Spec.Guarantees
open ProcessView (User Away pid)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {s t u : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
    {k n i j birth h b : Nat} {q : Fin 16}

theorem project (entry : Entry s f a) (argv : ProcessTools.ArgvWords s.external)
    (parent : Parent a s t 0x1c56) (ds : Descriptors t)
    (here : ProcessTools.Sample r i 1 t) (pc : (r.state (i+1)).cpu.GPR[1] = pcAt 0x1c58) :
    ∃ v, Capture.ParentAtFork r i v ∧ Inherited a v := by
  let v := { t with GPR := (r.state i).cpu.GPR }
  have sp : stackPtr v = stackPtr t := Capture.projectSP here
  have bp : gpr v 5 = gpr t 5 := Capture.projectBP here
  have writer := Capture.projectWriter here ds.writer
  refine ⟨v,Capture.projectParent here parent.buf.image pc ds.readArea ds.reader,
    parent.buf.image,?_,?_,?_,writer,parent.path,
    argv.move parent.template⟩
  · rw [sp,parent.sp]; exact entry.low
  · rw [StackRoom,sp,parent.sp]; exact entry.space
  · rw [bp,sp,parent.bp]

theorem Inherited.copied (saved : Inherited a s) (atCall : Capture.AtClose r q b h s u) :
    Inherited a u := by
  have sp : stackPtr u = stackPtr s := atCall.sp
  refine ⟨?_,?_,?_,?_,atCall.writer saved.writer,?_,?_⟩
  · rw [atCall.mem]; exact saved.image
  · rw [sp]; exact saved.low
  · rw [StackRoom,sp]; exact saved.space
  · rw [atCall.bp,sp,saved.bp]
  · rw [atCall.mem]; exact saved.script
  · rw [atCall.mem]; exact saved.argv

theorem forkImage (proof : ProcessTools.RunProof Observed r k n)
    (lo : k ≤ i) (hi : i < k+n) (call : Transport.entered large r.state i 1)
    (nr : (r.state i).cpu.GPR[0].toNat = 22) :
    ∃ idx f a v, ForkAt r k idx f a i ∧ Capture.ParentAtFork r i v ∧ Inherited a v := by
  obtain ⟨idx,f,a,s,es,t,record⟩ := proof i lo hi call
    (.inl (by rw [ProcessView.nr,nr]; decide))
  obtain ⟨first,_,seen⟩ := record.facts.fork nr
  have pc : (r.state (i+1)).cpu.GPR[1] = pcAt 0x1c58 := by
    rw [record.issue.rcx,seen.parent.ip]
    rfl
  obtain ⟨v,atFork,held⟩ := project record.entry record.argv seen.parent
    seen.descriptors record.active.toSample pc
  exact ⟨idx,f,a,v,⟨lo,record.accepted,record.run,call,BitVec.eq_of_toNat_eq nr⟩,atFork,held⟩

theorem forkParents (proof : ProcessTools.RunProof Observed r k n) :
    Capture.ForkParents r k n := by
  intro i lo hi call nr
  obtain ⟨_,_,_,v,_,parent,_⟩ := forkImage proof lo hi call nr
  exact ⟨v,parent⟩

theorem forkParentsAtCuts
    (proof : ProcessWorkspace.AfterStart (ProcessTools.RunProof Observed)) :
    Capture.AtCuts Capture.ForkParents := by
  intro r ed pin t cov
  obtain ⟨lo,seen | ⟨endAt,_⟩⟩ := ProcessCut.start r t
  · exact forkParents (proof r ed pin (userStart r t) (t-userStart r t) seen
      (by rw [Nat.add_sub_of_le lo]; exact cov))
  · intro j low high
    omega

end Harness.Proofs.ProcessWorkRun
