import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollAvailable
import Harness.Proofs.ProcessTransportProtectedCheck
import Harness.Proofs.ProcessTransportProtectedRestore
import Harness.Proofs.HighMainBootProtectReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ}
    {i j n : Nat} {vs : List Word}

theorem protectedReturnAvailable [StackModel σ]
    (p : Fr s 0x12b3 n (gpr root 5 :: pcAt 0x773 :: vs)) (access : GlobalAccess s)
    (kept : ∀ j ∈ preserved, j ≠ 5 → gpr s j = gpr root j) :
    ∃ t, Fr t 0x773 0 vs ∧ PollWalk 0 s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 8 + 8 ∧ t.external = s.external ∧
      gpr t 0 = if inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) then 1 else 0 := by
  obtain ⟨b,pb,kb,ans⟩ := SendTrace.protectedLimits ⟨p.mapped,p.ready,p.wide,p.rip⟩ access
  have sp : stackPtr b = stackPtr s := kb 4 (by decide)
  have bank := p.bank.same sp pb.mem
  have fb : Fr b 0x12d4 n (gpr root 5 :: pcAt 0x773 :: vs) :=
    ⟨pb.mapped,p.wide,pb.ready,pb.ip,bank⟩
  obtain ⟨c,r,ip,pop⟩ := (pb.toAt.site (pinned12d4 p.wide)).popReg bank.used.1
    0x12d5 5 1 (op12d4 p.wide).step (op12d4 p.wide).writes rfl rfl rfl
  have popCut := CertStep.ofStep pb.toAt (op12d4 p.wide) ⟨pb.ip,bank.used.1⟩
    (pinned12d4 p.wide) (by decide) (by rw [ip]; decide) pop.step
  have pc := fb.pop r ip pop.mem pop.rsp
  have hc : At c 0x12d5 := ⟨pc.mapped,r,p.wide,ip⟩
  obtain ⟨t,last⟩ := ret (hc.site (pinned12d5 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  have retCut := CertStep.ofStep hc (op12d5 p.wide)
    ⟨⟨ip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
    (pinned12d5 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; decide) last.step
  refine ⟨t,pc.pop last.ready (last.rip.trans pc.bank.top) last.mem last.rsp,
    ((pb.pollAt 0).join (PollWalk.read popCut pop.mem ip)).join
      (PollWalk.read retCut last.mem (last.rip.trans pc.bank.top)),?_,by rw [last.rsp,pop.rsp,sp]; rfl,
    last.mem.trans (pop.mem.trans pb.mem),by rw [last.keep 0 (by decide),pop.keep 0 (by decide),ans]⟩
  intro j hj
  rw [singleKept last.keep j hj]
  by_cases eq : j = 5
  · subst j; exact pop.set.trans bank.top
  have off : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([4,5] : List Reg) ∧ j ∉ ([0,1,2] : List Reg) := by decide
  obtain ⟨x,y⟩ := off j hj eq
  rw [pop.keep j x,kb j y,kept j hj eq]

theorem protectedAvailableBranch (p : At s 0x773) (ok : Bool)
    (answer : gpr s 0 = if ok then 1 else 0) :
    ∃ t, StablePath 0 s t (if ok then 0x77b else 0xafa) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (StablePath.start (top := 0) p).plain (op := op773 p.wide) 0x775
    (pinned773 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op775 p.wide) 0xafa 0x77b 4
    (pinned775 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,answer] at pt
  exact ⟨t,by cases ok <;> exact pt,gt.trans ga⟩

theorem protectedAvailableCall [StackModel σ] [Separate σ] (protect : StablePush)
    (env : Secure.Environment σ)
    (p : Fr s 0x76e (n+8) vs) (access : GlobalAccess s)
    (low : Launch.Machine.srcEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ x y a, PollWalk (stackPtr s).toNat s a ∧ CertClockCall x y a 0x12b3 ∧
    Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat ∧ (stackPtr x).toNat ≤ (stackPtr s).toNat ∧
    ∀ b value, env.syscall a b → Clock.Response a b value →
    ∃ t, PollWalk (stackPtr s).toNat b t ∧ At t (if proceed s value then 0x77b else 0xafa) ∧
      stackPtr t = stackPtr s ∧ Kept s t ∧ Binary.Change s t ((stackPtr s).toNat-64) (stackPtr s).toNat := by
  have h : At s 0x76e := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨v,enter⟩ := h.call p.bank.room 0x12aa 0x773 0xb37 (pinned76e p.wide)
    rfl rfl (by decide)
  have startCut := CertStep.ofStep h (op76e p.wide) ⟨p.rip,p.bank.room⟩
    (pinned76e p.wide) (by decide) (by rw [enter.rip]; decide) enter.step
  obtain ⟨fv,dv,pushRet⟩ := Clock.pushedFrame p enter
  have depthV : (stackPtr v).toNat + 8 = (stackPtr s).toNat := dv.rsp
  have hv : At v 0x12aa := ⟨fv.mapped,fv.ready,p.wide,fv.rip⟩
  obtain ⟨u,save⟩ := (hv.site (pinned12aa p.wide)).pushReg fv.bank.room
    0x12ab 5 1 (op12aa p.wide).step (op12aa p.wide).writes rfl rfl rfl
  have saveCut := CertStep.ofStep hv (op12aa p.wide) ⟨hv.ip,fv.bank.room⟩
    (pinned12aa p.wide) (by decide) (by rw [save.rip]; decide) save.step
  obtain ⟨fu,_,_⟩ := Clock.pushedFrame fv save
  have hu : At u 0x12ab := ⟨fu.mapped,fu.ready,p.wide,fu.rip⟩
  obtain ⟨x,px,gx⟩ := (StablePath.start (top := 0) hu).edit (op := op12ab p.wide) 0x12ae 5
    (gpr u 4) (pinned12ab p.wide) hu.ip rfl rfl
  have hx := startSaves fv save px.forget gx
  have depthX := hx.sp
  obtain ⟨y,call⟩ := hx.here.call hx.frame.bank.room 0x164 0x12b3 0xffffeeb1
    (pinned12ae p.wide) rfl rfl (by decide)
  have callCut := CertStep.ofStep hx.here (op12ae p.wide) ⟨hx.here.ip,hx.frame.bank.room⟩
    (pinned12ae p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have callRoom : Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat := by omega
  obtain ⟨a,pending,clock,steady⟩ := HighMain.BootTime.callTyped (zone := SiteScope.noFill) hx.frame call callCut callRoom
  have wv := PollWalk.push protect startCut enter (by omega)
  have wu := PollWalk.push protect saveCut save (by omega)
  have upper : (stackPtr x).toNat ≤ (stackPtr s).toNat := by omega
  have front := (wv.join (wu.mono (by omega))).join (px.pollAt _)
  refine ⟨x,y,a,front.join ⟨clock,steady.mono upper⟩,pending,callRoom,upper,?_⟩
  intro b value edge response
  obtain ⟨c,back,path,post⟩ := HighMain.BootTime.backTyped (zone := SiteScope.noFill) (env := env) pending hx.frame edge response
  have delta : Binary.Change s c floor (stackPtr s).toNat :=
    ((dv.delta.then (hx.delta.expand hx.frame.bank.free.low (by omega))).then
      (back.delta.expand pending.room (by omega)))
  have exactDelta : Binary.Change s c ((stackPtr s).toNat-64) (stackPtr s).toNat :=
    ((pushRet.expand (by omega) (Nat.le_refl _)).then
      (hx.delta.expand (by omega) (by omega))).then
      (back.delta.expand (by omega) (by omega))
  have kept : ∀ j ∈ preserved, j ≠ 5 → gpr c j = gpr v j := by
    intro j hj ne
    rw [back.saved j hj,hx.keep j ((show ∀ i ∈ preserved, i ≠ 5 →
      i ∉ ([4,5] : List Reg) by decide) j hj ne)]
  obtain ⟨d,fd,wd,kd,sd,md,answer⟩ := protectedReturnAvailable back.frame (access.keep delta) kept
  rw [back.answer,Secure.loadBelow (x := Secure.deadlineAddr) (n := 64) delta (by decide) (by decide),
    Secure.loadBelow (x := Secure.finishByAddr) (n := 64) delta (by decide) (by decide)] at answer
  obtain ⟨t,pt,gt⟩ := protectedAvailableBranch ⟨fd.mapped,fd.ready,fd.wide,fd.rip⟩ (proceed s value) answer
  have sp : stackPtr x = stackPtr u := by change gpr x 4 = _; rw [gx]; rfl
  have endSp : stackPtr t = stackPtr s := by
    rw [show stackPtr t = stackPtr d from congrFun gt 4,sd,back.sp,sp,save.sp,
      pushAddr,BitVec.sub_add_cancel,enter.sp,pushAddr,BitVec.sub_add_cancel]
  have reply : PollWalk (stackPtr s).toNat b c := ⟨path,post.mono upper⟩
  exact ⟨t,reply.join ((wd.join (pt.pollAt 0)).mono (Nat.zero_le _)),pt.toAt,endSp,
    thenKept (singleKept enter.keep) (fun j hj => (congrFun gt j).trans (kd j hj)),
    exactDelta.then (.still (pt.mem.trans md))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
