import Harness.Proofs.ProcessTransportBioGuest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu preservedRegs)
open Kernel.Spec.Machine (gpr dword stackPtr stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j : Nat} {s u : Slot.CPU} {f : SecureForeign}

theorem Boundary.returned (entry : Boundary r i s) (leave : Boundary r j u)
    (back : mbedReturn (slotCpu r i) (slotCpu r j))
    (result : mbedResult f (slotCpu r i) (slotCpu r j)) :
    mbedReturn s u ∧ mbedResult f s u := by
  have pre := entry.projection
  have post := leave.projection
  have arg := pre.regs 2 (by decide)
  have out := post.regs 0 (by decide)
  have val : dword (slotCpu r j) 0 = dword u 0 := congrArg (fun x => x.setWidth 32) out
  have count := congrArg (fun x : BitVec 32 => x.toInt.toNat) val
  have cap := congrArg BitVec.toNat arg
  obtain ⟨saved,zero,name,write,read⟩ := result
  refine ⟨⟨post.rip.symm.trans (back.1.trans pre.top),
    post.sp.symm.trans (back.2.trans (congrArg (· + 8) pre.sp))⟩,?_,?_,?_,?_,?_⟩
  · intro g valid
    have small : ∀ g ∈ preservedRegs, g < 16 := by decide
    exact (post.regs g (small g valid)).symm.trans
      ((saved g valid).trans (pre.regs g (small g valid)))
  · intro eq a bound
    exact (post.bytes _).symm.trans (zero eq a bound)
  · intro eq present
    obtain ⟨str,atName,limit⟩ := name eq (fun bad => present (out.symm.trans bad))
    rw [← out]
    exact ⟨str,⟨post.source atName.src,atName.clean⟩,limit⟩
  · intro eq
    exact Nat.le_trans (Nat.le_of_eq count.symm) (Nat.le_trans (write eq) (Nat.le_of_eq cap))
  · intro eq
    obtain ⟨le,bs,bytes,len⟩ := read eq
    exact ⟨Nat.le_trans (Nat.le_of_eq count.symm) (Nat.le_trans le (Nat.le_of_eq cap)),
      bs,fun a bound => (post.bytes _).symm.trans (bytes a bound),len.trans count⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
