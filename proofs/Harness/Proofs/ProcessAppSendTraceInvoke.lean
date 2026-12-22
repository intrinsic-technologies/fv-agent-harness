import Harness.Proofs.ProcessAppSendTracePath
import Harness.Proofs.ProcessTransportAppEntryActive
import Harness.Proofs.ProcessTlsEntrySpCall
import Harness.Proofs.ProcessOfferStackEntry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure Caller (root : Slot.CPU) (ra : Nat) : Prop where
  base : QueueProof.PostBase root
  sp : (stackPtr root).toNat = 0x103fef978
  site : ra = 0x1bbb ∨ ra = 0x1bca

variable {r : KernelRun} {k i t ra : Nat} {s u a b q root : Slot.CPU} {xs : Bytes}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Prepared.observation (prep : Prepared s q u (sendBank root (pcAt ra)) xs a b)
    (caller : Caller root ra) (dist : (stackPtr s).toNat + 64 = 0x103fef980)
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (arena : ArenaBefore r k i)
    (history : PostHistory r k i)
    (before : Boundary r i q) (dest : Boundary r (i+1) u) : TlsEntrySp.Observation r i := by
  have bank := QueueProof.ApplicationBank.write caller.base caller.site prep.point
    (by have := caller.sp; have := prep.distance; omega) prep.failure prep.off
  have frame := TlsEntrySp.Call.frame before dest prep.caller prep.call
    (d := 64) (by rw [prep.base]; exact dist) (by decide)
  intro k' m f site
  exact TlsEntrySp.Observation.afterPost (off := 0x1e309) frame
    (bank.arrival dest prep.point.rip) first arena history dest prep.point.rip (by decide) site

theorem TraceContext.invoke (w : TraceContext r k t)
    (h : TraceSession r k i t cfg z peer s) (caller : Caller root ra)
    (point : Secure.Point s 0x1744 6 (sendBank root (pcAt ra)))
    (dist : (stackPtr s).toNat + 64 = 0x103fef980)
    (prep : Prepared s q u (sendBank root (pcAt ra)) xs a b) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y p d, TraceSession r k m t cfg y p d ∧
        Secure.Point d 0x1764 6 (sendBank root (pcAt ra)) ∧
        WroteChunk (environment r k t) s d xs a b := by
  apply (w.path h (by rw [point.rip]; decide) (by rw [point.rip]; decide) prep.path).bind
  intro l _ _ _ current
  have change := Binary.store prep.call.mem
    (Nat.le_trans prep.caller.bank.room.low MemoryLayout.limit_le)
  rw [← prep.call.sp] at change
  have write : ProtectedWrite q u :=
    .stack change (by have := prep.distance; unfold Launch.Machine.srcEnd; omega)
  have target : ProtectedTarget u := by
    unfold ProtectedTarget
    rw [prep.point.rip]
    exact ⟨by decide,by decide,fun eq => ((by decide : pcAt 0x1e309 ≠ pcAt 0x18cc) eq).elim⟩
  have arena := current.setup.arena w.run current.hi
  apply (lowStepPrefix w.run current.lo current.hi current.here prep.step
    (by rw [prep.path.ip]; decide) (by rw [prep.path.ip]; decide) write target
    (fun lj prior pre dst => prep.observation caller dist w.run.first (arena.mono lj)
      (current.history.low lj prior) pre dst)).bind
  rintro tick le mt _ ⟨j,lj,rfl,before,dest,low⟩
  have entry := w.keep current le mt dest prep.same low
  have hit : serviceArrival r j SecureForeign.mbedtls_ssl_write.pc = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr before.user,serviceUser_iff.mpr dest.user,
      dest.agree.regs.rip.symm.trans prep.point.rip⟩
  have kj := Nat.le_trans current.lo lj
  obtain ⟨inside,outer⟩ := prep.pending w.context kj hit before.agree.regs.rip.symm dest

  have prior : CleanLow r l j := fun n ln nj => low n ln (Nat.lt_succ_of_lt nj)
  have setup := current.setup.advance lj (NoReset.low prior)
  have history := current.history.low lj prior
  have src := (low j lj (Nat.lt_succ_self j) (serviceUser_iff.mpr before.user)).2
  apply (w.calls w.run mt dest entry.reach inside outer entry.online entry.network
    prep.point.here.mapped setup).bind
  rintro m leBack bound _ ⟨y,p,d,later,last,reach,online,network,_,back,pending,returned,region⟩
  have result := foreignReturn kj later bound dest last hit inside.args back
  have resumed := setup.advance (Nat.le_trans (Nat.le_succ j) leBack)
    (NoReset.call inside outer (by unfold SetupSafe; decide) pending region src)
  have allowed : PostAllowed .mbedtls_ssl_write := by unfold PostAllowed; decide
  have post := history.call later allowed inside outer pending returned
    (serviceUser_iff.mpr last.user) region src
  exact .inr ⟨m,Nat.le_refl _,bound,.empty,y,p,d,
    ⟨by omega,bound,last,reach,online,network,resumed,post⟩,prep.returned result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
