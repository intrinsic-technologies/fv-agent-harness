import Harness.Proofs.ProcessToolsMainFlow
import Harness.Proofs.ProcessResultsSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open Harness.Spec.Headline Harness.Spec.Runtime ToolsShared
open _root_.JobChannel.Harness (Frame)
open ProcessResults (Saved Descriptor Payload Stop)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {s t : CPU}

structure WriteFrame (s : CPU) : Prop where
  regs : Registers s
  buf : Descriptor s

theorem WriteFrame.kept (frame : WriteFrame s) (keep : Saved s t) : WriteFrame t :=
  ⟨frame.regs.same keep.mem keep.sp keep.bp keep.cap keep.args,descriptorSame frame.buf keep.mem⟩

structure Writing (s : CPU) : Prop extends WriteFrame s where
  write : (∃ f : Frame, ProcessResults.HeaderTrap s f ∧ gpr s 14 = 1) ∨
    ∃ xs off, Payload s xs off

def AfterWrite (s : CPU) : Prop :=
  ∃ z, Path OffGate s z ∧ (ExitTrap z ∨ Writing z ∨
    (WriteFrame z ∧ Binary.Site ToolsElf.preludeCode z 0x77 ∧ gpr z 8 = 0))

theorem Writing.offer (h : Writing s) :
    gpr s 0 = 1 ∧ gpr s 7 = 1 ∧
      ∃ pc, pc ∈ syscallSites ∧ s.RIP = pcAt pc ∧ (pc = 0x25d ∨ pc = 0x2c4) := by
  rcases h.write with ⟨_,header,_⟩ | ⟨_,_,payload⟩
  · exact ⟨header.issue.call.number,header.issue.call.fd,0x25d,by decide,
      header.issue.site.rip,.inl rfl⟩
  exact ⟨payload.req.call.number,payload.req.call.fd,0x2c4,by decide,
    payload.req.site.rip,.inr rfl⟩

theorem Writing.off (h : Writing s) : OffGate s := by
  obtain ⟨_,_,pc,_,ip,which⟩ := h.offer
  apply below_gate
  rw [ip]
  rcases which with rfl | rfl <;> decide

private theorem stopped (h : Writing s) (fail : Stop s t) : AfterWrite t := by
  obtain ⟨u,back,flag,sp,mem⟩ := fail
  have image : Loaded u.external := by rw [mem]; exact h.regs.loaded
  have site : Binary.Site ToolsElf.preludeCode u 0x55 :=
    ⟨back.ready,back.rip,wide,image.code ToolsElf.preludeFound⟩
  obtain ⟨z,path,exit⟩ := exit55 site flag image (sp.trans h.regs.sp)
    (by rw [mem]; exact h.regs.ret)
  exact ⟨z,(Path.early (.ofLocal back.route)).join path,.inl exit⟩

private theorem sent (h : Writing s) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (active : Active r j 1 s) (call : Call large r.state 1 j)
    (ep : ProcessView.Endpoint r.state 1 j (Pipes.index .result) true) :
    ∃ b, Active r l 1 b ∧ AfterWrite b := by
  rcases h.write with ⟨f,header,flag⟩ | ⟨xs,off,payload⟩
  · obtain ⟨b,now,stop | ⟨_,_,u,path,body,keep⟩⟩ :=
      header.returned kernel cov pv lo hi next active call ep flag
    · exact ⟨b,now,stopped h stop⟩
    exact ⟨b,now,u,.early (.ofLocal path),
      .inr (.inl ⟨h.toWriteFrame.kept keep,.inr ⟨_,_,body⟩⟩)⟩
  obtain ⟨b,now,stop | ⟨_,_,u,path,keep,after⟩⟩ :=
    payload.returned kernel cov pv lo hi next active call ep
  · exact ⟨b,now,stopped h stop⟩
  have frame := h.toWriteFrame.kept keep
  rcases after with ⟨_,done⟩ | more
  · obtain ⟨a,z,p,q,count,saved⟩ := ProcessResults.restart done frame.regs.loaded
    have go := (Path.early (.ofLocal path)).join
      ((Path.early (.ofLocal p.route)).join (.early (.ofLocal q.route)))
    exact ⟨b,now,z,go,.inr (.inr ⟨frame.kept saved,q.toSite,count⟩)⟩
  exact ⟨b,now,u,.early (.ofLocal path),.inr (.inl ⟨frame,.inr ⟨_,_,more⟩⟩)⟩

theorem Writing.issue (h : Writing s) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : j < k+n) (active : Active r j 1 s) (prior : Channels r k j) :
    (Call large r.state 1 j → ParentCall r k j ∧ ProcessView.nr r.state j = 1 ∧
      ¬ ToolIO.FileNumber (r.state j) 1) ∧
    ∀ l ≤ k+n, Next r.state 1 j l → ∃ b, Active r l 1 b ∧ AfterWrite b := by
  obtain ⟨one,fd,pc,site,ip,_⟩ := h.offer
  rcases active.issue kernel cov pv lo hi h.regs.loaded site ip with ⟨miss,stay⟩ | issued
  · exact ⟨fun call => (miss call).elim,
      fun l bound next => ⟨s,stay l bound next,s,.nil s,.inr (.inl h)⟩⟩
  have number := active.toSample.rax.trans one
  have op : ProcessView.nr r.state j = 1 := congrArg BitVec.toNat number
  have sel : (r.state j).cpu.GPR[7] = 1 := (active.toSample.equal.regs.gpr 7).symm.trans fd
  have ep := prior.result kernel first cov pv (Nat.le_of_lt hi) issued.call sel
  have pipe := Harness.Proofs.ProcessToolFiles.endpoint_pipe ep
  have parent : ParentCall r k j := by
    refine .ordinary (by rw [op]; decide) ?_
    rw [ToolIO.NoNetwork,number]
    exact ⟨by decide,by decide,fun bad => ((by decide : (1 : Word) ≠ 30) bad).elim⟩
  refine ⟨fun _ => ⟨parent,op,?_⟩,fun _ bound next =>
    sent h kernel cov pv lo bound next active issued.call ep⟩
  unfold ToolIO.FileNumber
  rw [number]
  simp [pipe]

end JobChannel.HTTPS.Agent.ProcessTools.Main
