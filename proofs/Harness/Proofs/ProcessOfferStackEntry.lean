import Harness.Proofs.ProcessOfferStackSetup
import Harness.Proofs.ProcessTransportBioGuest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu Secure
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {root a s u : Slot.CPU} {i j n : Nat} {f : SecureForeign}

theorem PostBase.writeOffset {v : Slot.CPU} (base : PostBase root)
    (dist : (stackPtr v).toNat + 64 = (stackPtr root).toNat) :
    stackPtr v + 8 + 64 = stackBuf root := by
  have sp : stackPtr v + 64 = stackPtr root := by
    apply BitVec.eq_of_toNat_eq
    have bound := (stackPtr root).isLt
    rw [BitVec.toNat_add_of_lt (by change (stackPtr v).toNat + 64 < 2^64; omega)]
    exact dist
  simp only [← base.loc,← sp,BitVec.add_assoc] <;> rfl

theorem PostBase.ofAddress (loc : stackPtr root + 8 = stackBuf root)
    (address : stackBuf root = 0x103fef980) : PostBase root := by
  exact ⟨loc,by rw [address]; decide,by rw [address]; decide⟩

theorem ApplicationBank.write (base : PostBase root)
    (site : j = 0x1bbb ∨ j = 0x1bca)
    (point : Secure.Point u 0x1e309 5 (pcAt 0x1764 :: sendBank root (pcAt j)))
    (dist : (stackPtr u).toNat + 64 = (stackPtr root).toNat)
    (bx : gpr u 3 = 0)
    (off : (stackPtr u).toNat ≤ (gpr u 6).toNat ∨
      (0x10016067c ≤ (gpr u 6).toNat ∧ (gpr u 6).toNat + (gpr u 2).toNat ≤ 0x1013e7db0)) :
    ApplicationBank .mbedtls_ssl_write u :=
  ⟨root,j,base,site,point.bank.used,base.writeOffset dist,bx,off⟩

theorem ApplicationBank.handshake (base : PostBase root) (history : StartHistory root a)
    (point : Setup.State a 0x157e) (call : Pushed a u SetupOp.handshake.fn.pc (pcAt 0x1583)) :
    ApplicationBank .mbedtls_ssl_handshake u := by
  obtain ⟨bx,loc,clear,x,y,z,bank⟩ := history.handshake point call
  exact ⟨root,x,y,z,base,bank,loc,bx,clear⟩

theorem ApplicationBank.close {w b bp : Word}
    (point : Secure.Point a 0x185e (n+1) [w,b,bp,pcAt 0x1b97])
    (call : Pushed a u 0x1e3b3 (pcAt 0x1863)) :
    ApplicationBank .mbedtls_ssl_close_notify u :=
  ⟨w,b,bp,(point.push call).1.bank.used⟩

theorem ApplicationBank.lift (bank : ApplicationBank f s) (dest : Boundary r i s) :
    ApplicationBank f (slotCpu r i) := by
  have sp : stackPtr (slotCpu r i) = stackPtr s := dest.projection.sp
  have bx : gpr (slotCpu r i) 3 = gpr s 3 := dest.liftGpr 3
  have flag : memLoad (slotCpu r i).external verifiedAddr 8 =
      memLoad s.external verifiedAddr 8 := by
    apply memLoad_congr
    intro q _
    unfold memByte
    rw [dest.projection.bytes]
  have upper {vs : List Word} (h : Upper s (stackPtr s) vs) :
      Upper (slotCpu r i) (stackPtr (slotCpu r i)) vs := by
    rw [sp]
    exact h.move dest.liftChange (Nat.zero_le _)
  cases f <;> try exact True.intro
  case mbedtls_ssl_write =>
    obtain ⟨root,j,base,site,words,loc,zero,off⟩ := bank
    refine ⟨root,j,base,site,upper words,
      (congrArg (fun p : Word => p + 8 + 64) sp).trans loc,bx.trans zero,?_⟩
    have buf : gpr (slotCpu r i) 6 = gpr s 6 := dest.liftGpr 6
    have size : gpr (slotCpu r i) 2 = gpr s 2 := dest.liftGpr 2
    have transfer {p x n : Word} (hp : p = stackPtr s) (hx : x = gpr s 6)
        (hn : n = gpr s 2) :
        p.toNat ≤ x.toNat ∨ (0x10016067c ≤ x.toNat ∧ x.toNat + n.toNat ≤ 0x1013e7db0) := by
      subst p
      subst x
      subst n
      exact off
    exact transfer sp buf size
  case mbedtls_ssl_handshake =>
    obtain ⟨root,x,y,z,base,words,loc,zero,clear⟩ := bank
    exact ⟨root,x,y,z,base,upper words,
      (congrArg (fun p : Word => p + 88) sp).trans loc,bx.trans zero,
      fun eq => clear (flag.symm.trans eq)⟩
  case mbedtls_ssl_close_notify =>
    obtain ⟨w,b,bp,words⟩ := bank
    exact ⟨w,b,bp,upper words⟩

theorem ApplicationBank.arrival (bank : ApplicationBank f s) (dest : Boundary r (i+1) s)
    (ip : s.RIP = pcAt f.pc) :
    ∀ g : SecureForeign, serviceArrival r i g.pc = true → ApplicationBank g (slotCpu r (i+1)) := by
  intro g hit
  have eq : pcAt f.pc = pcAt g.pc :=
    (dest.projection.rip.trans ip).symm.trans (arrival_iff.mp hit).2.2
  have h := bank.lift dest
  cases g <;> try exact True.intro
  all_goals
    cases f <;> first | exact h | exact (absurd eq (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
