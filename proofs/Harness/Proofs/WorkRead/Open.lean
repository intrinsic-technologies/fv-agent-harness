import Harness.Proofs.WorkRead.Failure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1e7f body1e7fFound)

theorem openTrap : OpenTrap := by
  intro s h
  exact ProcessResults.readOpen h

theorem failedOpen : FailedOpen := by
  intro s h image neg
  obtain ⟨a,pa,ea⟩ := ProcessResults.pc1d9c h.tracked
  obtain ⟨b,pb,eb,sign⟩ := ProcessResults.pc1d9f pa
  obtain ⟨c,pc,ec⟩ := ProcessResults.pc1da2 pb
  have result : gpr a 0 = gpr s 0 := by rw [ea]; rfl
  rw [sign,result,neg,ite_eq_left rfl] at pc
  have live : Loaded c.external := by rw [pc.mem]; exact image
  have site : Binary.Site body1e7f c 0x1ec2 := ⟨pc.ready,pc.rip,wide,live.code body1e7fFound⟩
  obtain ⟨t,pt,msg,err,flag,sp,bp⟩ := openError site
  refine ⟨t,⟨c,pc.route,pt.route⟩,pt.toSite,pt.mem.trans pc.mem,msg,?_,?_,?_,?_⟩
  · rw [err,ec,eb,ea]; rfl
  · rw [flag,ec,eb,ea]; rfl
  · exact sp.trans (by change gpr c 4 = gpr s 4; rw [ec,eb,ea]; rfl)
  · rw [bp,ec,eb,ea]; rfl

end JobChannel.HTTPS.Agent.WorkRead
