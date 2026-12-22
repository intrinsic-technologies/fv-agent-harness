import Harness.Proofs.ProcessAppSendPrepare
import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.SpecBridge.ServiceSecurity

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (writeArgs_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {i j k t : Nat} {xs : Bytes} {s u a b : Slot.CPU}

theorem sampledArgs (entry : Boundary r i s) (attempt : Secure.Attempt xs a b s) :
    _root_.Harness.Spec.ServiceSecurity.WriteArgs (slotCpu r i) (xs.take 16384) ∧
    memByte (slotCpu r i).external Secure.verifiedAddr = 1 := by
  have eq : xs.take (Secure.part xs) = xs.take 16384 := by
    rw [Secure.part,Nat.min_comm,← List.take_take,List.take_length]
  have h := (writeArgs_iff s _).mpr attempt.args
  rw [eq] at h
  have rev : Bio.Projection s (slotCpu r i) :=
    ⟨entry.projection.rip.symm,fun g small => (entry.projection.regs g small).symm,
      fun x => (entry.projection.bytes x).symm⟩
  refine ⟨⟨(entry.projection.regs 7 (by decide)).trans h.stream,?_,?_,h.bound⟩,?_⟩
  · have src := rev.source h.bytes
    rw [rev.regs 6 (by decide)] at src
    exact src
  · exact (congrArg BitVec.toNat (entry.projection.regs 2 (by decide))).trans h.size
  · have one := attempt.verified
    have byte : memLoad s.external Secure.verifiedAddr 8 =
        (memByte s.external Secure.verifiedAddr).toBitVec := by simp [memLoad]
    rw [byte] at one
    unfold memByte
    rw [entry.projection.bytes]
    exact UInt8.toBitVec_inj.mp one

theorem writeArguments (entry : Boundary r i s) (attempt : Secure.Attempt xs a b s) :
    mbedArguments .mbedtls_ssl_write (slotCpu r i) :=
  ⟨rfl,.inr (.inr (.inr ⟨rfl,_,(sampledArgs entry attempt).1⟩))⟩

theorem sampledReturn (entry : Boundary r i s) (leave : Boundary r j u)
    (lib : LibraryReturn .mbedtls_ssl_write s u) :
    mbedReturn (slotCpu r i) (slotCpu r j) ∧
    mbedResult .mbedtls_ssl_write (slotCpu r i) (slotCpu r j) := by
  have sp : stackPtr (slotCpu r i) = stackPtr s := entry.projection.sp
  refine ⟨⟨leave.rip.trans (lib.back.1.trans entry.projection.top.symm),
    leave.projection.sp.trans (lib.back.2.trans (congrArg (· + 8) sp.symm))⟩,
    ?_,by intro eq; contradiction,by intro eq; contradiction,?_,by intro eq; contradiction⟩
  · intro g ok
    have small : ∀ g ∈ preserved, g < 16 := by decide
    exact (leave.gpr g (small g ok)).trans
      ((lib.result.1 g ok).trans (entry.gpr g (small g ok)).symm)
  · intro _
    change (dword (slotCpu r j) 0).toInt.toNat ≤ (gpr (slotCpu r i) 2).toNat
    have same : gpr (slotCpu r j) 0 = gpr u 0 := leave.gpr 0 (by decide)
    have len : gpr (slotCpu r i) 2 = gpr s 2 := entry.gpr 2 (by decide)
    rw [dword,same,len]
    exact lib.result.2.2.2.1 rfl

theorem foreignReturn (lo : k ≤ i) (later : i+1 < j) (bound : j ≤ t)
    (entry : Boundary r (i+1) s) (leave : Boundary r j u)
    (hit : serviceArrival r i SecureForeign.mbedtls_ssl_write.pc = true)
    (args : mbedArguments .mbedtls_ssl_write (slotCpu r (i+1)))
    (lib : LibraryReturn .mbedtls_ssl_write s u) :
    Secure.ForeignReturn (environment r k t) .mbedtls_ssl_write s u :=
  ⟨⟨rfl,i,j,lo,later,bound,entry,leave,hit,args,sampledReturn entry leave lib⟩,
    lib.ready,lib.back.1,lib.back.2,lib.result.1,lib.ordinary (by decide),lib.flags⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
