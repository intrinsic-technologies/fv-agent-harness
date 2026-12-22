import Harness.Proofs.ProcessTlsEntrySpSpec
import Harness.Proofs.ProcessTransportBioGuest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {i src dst ret n : Nat} {s u : Slot.CPU} {vs : List Word}

abbrev Direct (src ret : Nat) : Prop :=
  src + 5 = ret ∧ ret < 0x4c6e

theorem Call.direct (pre : Boundary r i s) (post : Boundary r (i+1) u)
    (ip : s.RIP = pcAt src) (call : Pushed s u dst (pcAt ret))
    (low : Secure.globalEnd + 5176 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat ≤ 0x103ff0000)
    (index : Direct src ret := by decide) : Call r i := by
  have dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat := by
    rw [call.sp,pushAddr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 8 + 8 = (stackPtr s).toNat
    omega
  obtain ⟨offset,mark⟩ := index
  refine ⟨?_,?_,src,pre.projection.rip.trans ip,?_,?_,?_,?_⟩
  · rw [post.projection.sp]
    change Secure.globalEnd + 5168 ≤ (stackPtr u).toNat
    omega
  · rw [post.projection.sp]
    change (stackPtr u).toNat + 8 ≤ 0x103ff0000
    exact Nat.le_trans (Nat.le_of_eq dist) high
  · rw [post.projection.sp,pre.projection.sp]
    exact dist
  · rw [post.projection.top,offset]
    change memLoad u.external (stackPtr u) 64 = pcAt ret
    rw [call.sp]
    exact call.slot
  · rw [offset]
    exact mark
  · intro g small ne
    have keep := call.keep g (by simpa only [List.mem_singleton] using ne)
    exact ((post.liftGpr g small).trans keep).trans (pre.liftGpr g small).symm

theorem Call.start (pre : Boundary r i s) (post : Boundary r (i+1) u)
    (ip : s.RIP = pcAt src) (call : Pushed s u dst (pcAt ret))
    (sp : stackPtr s = 0x103fef930) (index : Direct src ret := by decide) : Call r i :=
  .direct pre post ip call (by rw [sp]; decide) (by rw [sp]; decide) index

theorem Call.frame (pre : Boundary r i s) (post : Boundary r (i+1) u)
    (point : Secure.Point s src n vs) (call : Pushed s u dst (pcAt ret))
    {d : Nat} (dist : (stackPtr s).toNat + d = 0x103fef980)
    (bound : d ≤ 0x1000) (index : Direct src ret := by decide) : Call r i :=
  .direct pre post point.rip call (by unfold Secure.globalEnd; omega) (by omega) index

end JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
