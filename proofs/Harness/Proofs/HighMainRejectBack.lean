import Harness.Proofs.HighMainFrameProtectedSpec
import Harness.Proofs.HighMainRejectEraseCall
import Harness.Proofs.HighMainRejectSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem protectedQuitFailure : ProtectedQuitFailure := by
  intro s h
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4c02 h.wide) 0x4c08 13
    1 (pinned4c02 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op4c08 h.wide) 0x4bd3
    (pinned4c08 h.wide) pa.ip rfl rfl
  exact ⟨t,pt,gt.trans ga⟩

private theorem afterReject {s : Slot.CPU} (h : At s 0x4bfb) :
    ∃ t, ProtectedPath s t 0x4bd3 ∧ gpr t = gpr s := by
  obtain ⟨t,pt,gt,_⟩ := (ProtectedPath.start h).plain (op := op4bfb h.wide) 0x4bd3
    (pinned4bfb h.wide) h.ip rfl rfl
  exact ⟨t,pt,gt⟩

theorem protectedFailureBack (frame : ProtectedFrame) : ProtectedFailureBack := by
  intro root origin o s ret h here
  have target : (pcAt ret).toNat < memoryLimit Slot.Mem := by
    apply Nat.lt_of_lt_of_le _ here.wide
    rcases h.returnTo with ⟨rfl,_⟩|rfl <;> decide
  have safe : SafeReturn (pcAt ret) := by
    rcases h.returnTo with ⟨rfl,_⟩|rfl <;> decide
  obtain ⟨u,path,ip,ready,sp,saved,mem⟩ :=
    frame.failureEpilogue here h.pending.toStack target safe (by
      rcases h.returnTo with ⟨rfl,_⟩|rfl <;> simp)
  have delta := h.delta.then (.still mem)
  have hereU : At u ret := ⟨by intro i lt; rw [mem]; exact here.mapped i lt,ready,here.wide,ip⟩
  have bp := (saved 5 (by decide)).trans (h.keep _ (by decide))
  have base := h.base.move delta (by rw [←h.base.dist]; omega) (sp.trans h.call.sp) bp
  have page : Code.ClearPage u := h.page.move (fun _ _ _ => by rw [mem])
  have erase := h.erase.move delta
  rcases h.returnTo with ⟨rfl,status⟩|rfl
  · obtain ⟨t,pt,gt⟩ := afterReject hereU
    exact ⟨t,path.join pt.safe,⟨base.still pt.forget (congrFun gt 4) (congrFun gt 5),pt.toAt,
      erase.move (.still (lo := 0) (hi := 0) pt.mem),
      page.move (fun _ _ _ => by rw [pt.mem]),by rw [gt,saved _ (by decide),h.keep _ (by decide),status]; rfl,
      by rw [pt.mem,mem]; exact h.arena⟩,.same (pt.mem.trans mem)⟩
  · obtain ⟨t,pt,gt⟩ := protectedQuitFailure hereU
    exact ⟨t,path.join pt.safe,⟨base.still pt.forget (by rw [gt]; rfl) (by rw [gt]; rfl),pt.toAt,
      erase.move (.still (lo := 0) (hi := 0) pt.mem),
      page.move (fun _ _ _ => by rw [pt.mem]),by rw [gt]; rfl,
      by rw [pt.mem,mem]; exact h.arena⟩,.same (pt.mem.trans mem)⟩

theorem failureBack (back : ProtectedFailureBack) : FailureBack := by
  intro root origin o s ret h here
  obtain ⟨t,path,cleanup,_⟩ := back h here
  exact ⟨t,path.walk,cleanup⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
