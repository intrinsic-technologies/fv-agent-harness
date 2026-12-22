import Harness.Proofs.ProcessTransportPollEntry
import Harness.Proofs.ProcessTransportPollLimits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ}
    {i j n : Nat} {vs : List Word}

def proceed (s : X86.State σ) (value : Clock.Reading) : Bool :=
  Secure.inTime value.ns (memLoad s.external Secure.deadlineAddr 64)
    (memLoad s.external Secure.finishByAddr 64)

theorem availableBranch (p : At s 0x773) (ok : Bool)
    (answer : gpr s 0 = if ok then 1 else 0) :
    ∃ t, CertPath s t (if ok then 0x77b else 0xafa) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (CertPath.start p).plain (op := op773 p.wide) 0x775
    (pinned773 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op775 p.wide) 0xafa 0x77b 4
    (pinned775 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,answer] at pt
  exact ⟨t,by cases ok <;> exact pt,gt.trans ga⟩

theorem availableCall [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (p : Fr s 0x76e (n+8) vs) (access : GlobalAccess s) :
    ∃ x y a, CertWalk s x ∧ CertClockCall x y a 0x12b3 ∧
    ∀ b value, env.syscall a b → Clock.Response a b value →
    ∃ t, CertWalk b t ∧ At t (if proceed s value then 0x77b else 0xafa) ∧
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
  obtain ⟨x,px,gx⟩ := (CertPath.start hu).edit (op := op12ab p.wide) 0x12ae 5
    (gpr u 4) (pinned12ab p.wide) hu.ip rfl rfl
  have hx := startSaves fv save px.forget gx
  have depthX := hx.sp
  obtain ⟨y,call⟩ := hx.here.call hx.frame.bank.room 0x164 0x12b3 0xffffeeb1
    (pinned12ae p.wide) rfl rfl (by decide)
  have callCut := CertStep.ofStep hx.here (op12ae p.wide) ⟨hx.here.ip,hx.frame.bank.room⟩
    (pinned12ae p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,pending⟩ := certClockCall hx.frame call callCut
  refine ⟨x,y,a,.cons startCut (.cons saveCut px.walk),pending,?_⟩
  intro b value edge response
  obtain ⟨c,back⟩ := pending.resume hx.frame edge response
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
  obtain ⟨d,fd,wd,kd,sd,md,answer⟩ := returnAvailable back.frame (access.keep delta) kept
  rw [back.answer,Secure.loadBelow (x := Secure.deadlineAddr) (n := 64) delta (by decide) (by decide),
    Secure.loadBelow (x := Secure.finishByAddr) (n := 64) delta (by decide) (by decide)] at answer
  obtain ⟨t,pt,gt⟩ := availableBranch ⟨fd.mapped,fd.ready,fd.wide,fd.rip⟩ (proceed s value) answer
  have sp : stackPtr x = stackPtr u := by change gpr x 4 = _; rw [gx]; rfl
  have endSp : stackPtr t = stackPtr s := by
    rw [show stackPtr t = stackPtr d from congrFun gt 4,sd,back.sp,sp,save.sp,
      pushAddr,BitVec.sub_add_cancel,enter.sp,pushAddr,BitVec.sub_add_cancel]
  exact ⟨t,back.cert.join (wd.join pt.walk),pt.toAt,endSp,
    thenKept (singleKept enter.keep) (fun j hj => (congrFun gt j).trans (kd j hj)),
    exactDelta.then (.still (pt.mem.trans md))⟩

theorem Here.afterCall {lo : Nat} (h : Here root s i n vs) (p : At t j)
    (sp : stackPtr t = stackPtr s) (saved : Kept s t)
    (d : Binary.Change s t lo (stackPtr s).toNat) :
    Here root t j n vs := by
  obtain ⟨x,y,z,f⟩ := h.frame
  exact ⟨⟨x,y,z,p.mapped,p.wide,p.ready,p.ip,f.bank.next sp d (Nat.le_refl _)⟩,
    by rw [sp]; exact h.depth,(saved 5 (by decide)).trans h.bp,
    by rw [sp]; exact d.write h.wideSlot,by rw [sp]; exact d.write h.pairSlot⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
