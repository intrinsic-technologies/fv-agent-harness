import Harness.Proofs.AppWalkRoute
import Harness.Proofs.ServiceMainDecisions

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops ServiceElf.Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem testPath : TestPath := by
  intro s h
  obtain ⟨a,pa,ga,f⟩ := (CertPath.start h).plain (op := op4aed h.wide) 0x4aef
    (pinned4aed h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op4aef h.wide) 0x4bf6 0x4af5 4
    (pinned4aef h.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := f.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  have eq : (dword s 0 == 0) = true ↔ (dword s 0).toNat = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj]; rfl
  simp only [eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem service (cold : ColdStart) (boot : HighMain.Boot) (head : HighMain.Header)
    (post : HighPost.Run) (reply : HighMain.Reply) (reject : HighMain.Rejected) :
    ServiceRoute :=
  serviceRoute (route cold boot head post testPath reply reject)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
