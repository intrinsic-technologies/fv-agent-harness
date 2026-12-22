import Harness.Proofs.ProcessTransportAppFinishHistory
import Harness.Proofs.ProcessTransportConnectTraceClose

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet Regular AtCall)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

def CleanClose : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {z : Socket} {s : Slot.CPU} {vs : List Word},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Point s 0x1873 6 vs →
    CloseWait s (AppWalk.config r k) z → stackPtr s = 0x103fef960 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y u, Boundary r m u ∧ Reach (AppWalk.config r k) y ∧ SocketAt u y ∧
        y.phase = .idle ∧ (Point u 0x1878 6 vs ∧ Delta s u (stackPtr s).toNat ∧
          SameFlags s u ∧ stackPtr u = stackPtr s ∧ Kept s u) ∧ CleanLow r i m

theorem cleanClose (go : ServiceQuiet) (walk : CertQuiet)
    (tx : TraceSendSegment) (online : TracePollOnline) : CleanClose := by
  intro r k i t z s vs run lo hi b reach point wait sp
  have h := ConnectTrace.Here.beginAt lo hi b reach
  rcases h.enterClose run go point wait sp with done | ⟨l,u,_,link,entry⟩
  · exact .inl done
  rcases link.netCloseThrough run walk tx online entry.stack.frame entry.stack.high
      entry.wait with done | ⟨m,y,v,last,back,sock,idle⟩
  · exact .inl done
  exact .inr ⟨m,last.since,last.bound,last.prior,y,v,last.toBoundary,last.reach,sock,idle,
    entry.resume (n := 5) point back,last.clean⟩

variable {r : KernelRun} {k root n t : Nat} {z : Socket} {s : Slot.CPU} {vs : List Word}

theorem Visit.selectHistory (start : Visit r k root t n z s)
    (run : ServiceTrace.Run r k t) (close : CleanClose) (prior : PostHistory r k n)
    (p : Point s 0x1863 6 vs)
    (online : memLoad s.external connectedAddr 8 = 1 → CloseWait s (AppWalk.config r k) z)
    (addr : (stackPtr s).toNat = 0x103fef960) :
    Stopped r k root t ∨ ∃ m y v, n < m ∧ Visit r k root t m y v ∧ PostHistory r k m ∧
      Point v 0x1878 6 vs ∧ Selected s v y := by
  obtain ⟨u,q,walk,g,verified,ch⟩ := chooseClose p
  have diff : s.RIP ≠ u.RIP := by rw [p.rip,q.rip]; split <;> decide
  rcases Visit.progressHistory run start prior walk diff with cut | ⟨i,lt,next,hist,_⟩
  · exact .inl cut
  have step := Delta.flag ch (.inl rfl) p.top
  have sp : stackPtr u = stackPtr s := congrFun g 4
  have keep : Kept s u := fun j _ => congrFun g j
  split at q
  · rename_i yes
    have wait := preserveWait (online yes) ch (SameTransport.above ch (by decide))
    have pos : stackPtr u = 0x103fef960 := by rw [sp]; exact BitVec.eq_of_toNat_eq addr
    have path := close run next.lo next.hi next.here next.reach q wait pos
    rcases next.toPrefix.follow path with cut |
        ⟨m,le,pre,y,v,last,reach,sock,idle,⟨pv,delta,flags,spv,kept⟩,low⟩
    · exact .inl cut
    have link : Visit r k root t m y v := ⟨pre,last,reach⟩
    have later := next.later link le (by rw [q.rip,pv.rip]; decide)
    exact .inr ⟨m,y,v,Nat.lt_trans lt later,link,hist.low le low,pv,spv.trans sp,
      step.join (sp ▸ delta),thenKept keep kept,
      (flags _ (.inl rfl)).trans verified,fun _ => ⟨sock,idle⟩⟩
  · rename_i no
    exact .inr ⟨i,z,u,lt,next,hist,q,sp,step,keep,verified,fun eq => (no eq).elim⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
