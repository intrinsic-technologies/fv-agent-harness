import Harness.Proofs.ProcessTransportBioTraceChecks
import Harness.Proofs.ProcessTransportBioTraceStack
import Harness.Proofs.ProcessTransportBioBack

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n cut : Nat} {vs : List Word} {ptr : Word}
variable [Separate σ] [StackModel σ]

theorem Sending.protectStart (h : Sending s cfg z peer cut ptr bs rest 0)
    (p : Fr s 0xc22 (n+7) (pcAt 0x166c :: vs)) (below : (stackPtr s).toNat ≤ cut)
    (pointer : gpr s 7 = ptr) (length : (gpr s 6).toNat = bs.length)
    (push : StablePush) (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr s).toNat) :
    ∃ t, SenderWalk cut s t ∧ (Early s t cfg z peer cut ptr bs rest ∨
      Head s t cfg z peer cut ptr bs rest 0 n vs) := by
  have state := h.socket.state
  rw [h.pending.online] at state
  obtain ⟨a,pa,ka,ax⟩ := protectStateGuard (atFrame p) h.access state
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have keep : Kept s a := by
    have free : ∀ r ∈ preserved, r ∉ ([0,1] : List Reg) := by decide
    exact fun r ok => ka r (free r ok)
  by_cases dead : memLoad s.external Global.state 32 = 4
  · rw [ite_eq_left dead] at pa
    obtain ⟨t,pt,w,st,mem,kt⟩ := protectXret (afterFrame p (callbackPath pa) sp)
      (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide) (by decide)
    have same := mem.trans pa.mem
    refine ⟨t,((readonly pa).join w).mono (Nat.zero_le _),.inl ⟨h.same same,⟨pt.ready,pt.rip.trans p.bank.top.symm,
      by rw [st,sp],?_,.still same⟩,.still same,.inl ⟨by rw [same,dead],(kt 0 (by decide)).trans ax⟩⟩⟩
    have free : ∀ r ∈ preserved, r ∉ ([4] : List Reg) := by decide
    exact fun r ok => (kt r (free r ok)).trans (keep r ok)
  rw [ite_eq_right dead] at pa
  obtain ⟨b,save,w⟩ := protectXenter (afterFrame p (callbackPath pa) sp) push (by rw [sp]; omega)
  have entered := ((readonly pa).mono (bound := cut) (Nat.zero_le _)).join
    (w.mono (by rw [sp]; exact below))
  have base := Work.begin p (callbackPath pa) sp keep save
  have ha := h.same pa.mem
  have hb := ha.scratch save.delta save.frame.bank.free.low (by rw [sp]; exact below)
  obtain ⟨c,pc,gc⟩ := protectLengthGuard save.here
  have sc : stackPtr c = stackPtr b := by change gpr c 4 = _; rw [gc]; rfl
  have hc := hb.same pc.mem
  have len : (gpr b 6).toNat = bs.length := by
    rw [save.keep 6 (by decide),ka 6 (by decide),length]
  cases zero : (gpr b 6 == 0) with
  | true =>
    rw [zero] at pc
    obtain ⟨d,pd,gd⟩ := protectZeroCode pc.toAt
    obtain ⟨t,wt,out,same,ans⟩ := (base.along (callbackPath pc) sc).protectReturnCode pd gd
    have empty : bs.length = 0 := by rw [← len,beq_iff_eq.mp zero]; rfl
    exact ⟨t,entered.join (((readonly pc).join wt).mono (Nat.zero_le _)),.inl ⟨hc.same same,out,
      (base.along (callbackPath pc) sc).writes.join (.still same),.inr ⟨empty,ans⟩⟩⟩
  | false =>
    rw [zero] at pc
    obtain ⟨t,pt,kt,src,fill,idx,buf⟩ := protectInitialArgs pc.toAt hc.access
      (hc.socket.queue hc.pending.online)
    have st : stackPtr t = stackPtr c := kt 4 (by decide)
    refine ⟨t,entered.join (((readonly pc).join (readonly pt)).mono (Nat.zero_le _)),.inr
      ⟨(base.along (callbackPath pc) sc).along (callbackPath pt) st,hc.same pt.mem,below,by rw [idx]; rfl,?_,?_,buf,fill⟩⟩
    · rw [kt 14 (by decide),gc]
      exact len
    · rw [src,gc]
      exact (save.keep 7 (by decide)).trans ((ka 7 (by decide)).trans pointer)
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n k cut i : Nat} {vs : List Word} {ptr : Word}
variable [StackModel σ]

theorem Work.protectReject (p : Work root s 0xcd1 k vs)
    (h : Sending s cfg z peer cut ptr bs rest used)
    (dead : memLoad s.external Global.state 32 = 4) :
    ∃ t, SenderWalk 0 s t ∧ Ended root t cfg z peer cut ptr bs rest used := by
  obtain ⟨a,pa,ga⟩ := protectErrorCode p.here
  obtain ⟨t,w,out,mem,ans⟩ := p.protectReturnCode pa ga
  exact ⟨t,w,h.same mem,out,p.writes.join (.still mem),.inl ⟨by rw [mem,dead],ans⟩⟩

theorem protectAfterPush (p : Work root s 0xc9f k vs)
    (h : Sending s cfg z peer cut ptr bs rest (used+n))
    (below : (stackPtr root).toNat ≤ cut) (regs : SavedLoop s ptr bs used)
    (size : gpr s 12 = BitVec.ofNat 64 n)
    (failed : (dword s 0).msb = true → memLoad s.external Global.state 32 = 4) :
    ∃ t, SenderWalk 0 s t ∧ (Ended root t cfg z peer cut ptr bs rest (used+n) ∨
      Checking root t cfg z peer cut ptr bs rest (used+n) k vs 0xca6) := by
  obtain ⟨a,pa,ga⟩ := protectPushStatus p.here
  have sa : stackPtr a = stackPtr s := congrFun ga 4
  cases sign : (dword s 0).msb with
  | true =>
    rw [sign] at pa
    obtain ⟨t,w,done⟩ := (p.along (callbackPath pa) sa).protectReject (h.same pa.mem) (by rw [pa.mem]; exact failed sign)
    exact ⟨t,(readonly pa).join w,.inl done⟩
  | false =>
    rw [sign] at pa
    obtain ⟨t,pt,gt⟩ := protectAdvance pa.toAt
    have sp : stackPtr t = stackPtr a := by change gpr t 4 = _; rw [gt]; rfl
    refine ⟨t,(readonly pa).join (readonly pt),.inr ⟨(p.along (callbackPath pa) sa).along (callbackPath pt) sp,
      h.same (pt.mem.trans pa.mem),below,?_,?_,?_,?_⟩⟩
    · have done := h.pending.done
      have bound := h.source.size
      rw [gt,ga]
      change (gpr s 13 + gpr s 12).toNat = _
      have nx : (gpr s 12).toNat = n := by
        rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add_of_lt (by rw [regs.done,nx]; omega),regs.done,nx]
    · rw [gt,ga]; exact regs.length
    · rw [gt,ga]; exact regs.pointer
    · rw [gt,ga]; exact regs.base

theorem Checking.protectAfterPoll (h : Checking root s cfg z peer cut ptr bs rest used k vs 0xcbb)
    (failed : (dword s 0).msb = true → memLoad s.external Global.state 32 = 4) :
    ∃ t, SenderWalk 0 s t ∧ (Ended root t cfg z peer cut ptr bs rest used ∨
      Checking root t cfg z peer cut ptr bs rest used k vs 0xca6) := by
  obtain ⟨a,pa,ga⟩ := protectPollStatus h.work.here
  have sa : stackPtr a = stackPtr s := congrFun ga 4
  cases sign : (dword s 0).msb with
  | true =>
    rw [sign] at pa
    obtain ⟨t,w,done⟩ := (h.work.along (callbackPath pa) sa).protectReject (h.state.same pa.mem)
      (by rw [pa.mem]; exact failed sign)
    exact ⟨t,(readonly pa).join w,.inl done⟩
  | false =>
    rw [sign] at pa
    exact ⟨a,(readonly pa),.inr ⟨h.work.along (callbackPath pa) sa,h.state.same pa.mem,h.below,
      h.regs.keep (fun r _ => congrFun ga r)⟩⟩
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t u : X86.State σ} {cfg : FilterConfig} {z z' : Socket} {peer peer' : Peer}
    {bs rest : Bytes} {used n k cut i j retPc depth : Nat} {vs : List Word} {ptr : Word}
variable [StackModel σ]

theorem BeforePush.protectResume (h : BeforePush root s cfg z peer cut ptr bs rest used n k vs)
    (back : Resumed s t cfg z' peer' cut ptr bs rest (used+n) 0xc9f) :
    ∃ u, SenderWalk 0 t u ∧ (Ended root u cfg z' peer' cut ptr bs rest (used+n) ∨
      Checking root u cfg z' peer' cut ptr bs rest (used+n) k vs 0xca6) :=
  protectAfterPush (h.work.next back.pos back.stack back.writes) back.state h.below
    (h.regs.keep back.saved) ((back.saved 12 (by decide)).trans h.size) back.failed

theorem Checking.protectResume (h : Checking root s cfg z peer cut ptr bs rest used k vs 0xcb6)
    (back : Resumed s t cfg z' peer' cut ptr bs rest used 0xcbb) :
    ∃ u, SenderWalk 0 t u ∧ (Ended root u cfg z' peer' cut ptr bs rest used ∨
      Checking root u cfg z' peer' cut ptr bs rest used k vs 0xca6) :=
  Checking.protectAfterPoll ⟨h.work.next back.pos back.stack back.writes,back.state,h.below,
    h.regs.keep back.saved⟩ back.failed
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StackModel σ]
    {root s : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used k cut : Nat} {vs : List Word} {ptr : Word}

theorem Checking.protectBranch (h : Checking root s cfg z peer cut ptr bs rest used k vs 0xca6) :
    ∃ t, SenderWalk 0 s t ∧
      ((z.q.buf.length = capacity ∧ Checking root t cfg z peer cut ptr bs rest used k vs 0xcb6) ∨
       (used < bs.length ∧ Head root t cfg z peer cut ptr bs rest used k vs) ∨
       Ended root t cfg z peer cut ptr bs rest used) := by
  have live := h.state.pending
  obtain ⟨a,pa,ga⟩ := protectFullGuard h.work.here h.state.access
    (h.state.socket.queue live.online) live.cap
  have sa : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have ha := h.state.same pa.mem
  have regs : SavedLoop a ptr bs used := by
    apply h.regs.keep
    intro r hr
    have ne : ∀ r ∈ preserved, r ≠ 7 := by decide
    rw [ga,setReg,ite_eq_right (ne r hr)]
  by_cases full : z.q.buf.length = capacity
  · rw [ite_eq_left full] at pa
    exact ⟨a,(readonly pa),.inl ⟨full,h.work.along (callbackPath pa) sa,ha,h.below,regs⟩⟩
  rw [ite_eq_right full] at pa
  obtain ⟨b,pb,gb⟩ := protectRemaining pa.toAt
  rw [regs.done,regs.length] at pb
  have sb : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have hb := ha.same pb.mem
  by_cases more : used < bs.length
  · rw [ite_eq_left more] at pb
    refine ⟨b,(readonly pa).join (readonly pb),.inr (.inl ⟨more,(h.work.along (callbackPath pa) sa).along (callbackPath pb) sb,
      hb,h.below,?_,?_,?_,?_,?_⟩)⟩
    · rw [gb]; exact regs.done
    · rw [gb]; exact regs.length
    · rw [gb]; exact regs.pointer
    · rw [gb]; exact regs.base
    · rw [gb,ga]; rfl
  rw [ite_eq_right more] at pb
  have finished := Nat.le_of_not_gt more
  have eq := Nat.le_antisymm live.done finished
  obtain ⟨c,pc,gc⟩ := protectSuccessCode pb.toAt
  obtain ⟨t,wt,out,mem,result⟩ := ((h.work.along (callbackPath pa) sa).along (callbackPath pb) sb).protectReturnCode pc gc
  refine ⟨t,(readonly pa).join ((readonly pb).join wt),.inr (.inr
    ⟨hb.same mem,out,((h.work.along (callbackPath pa) sa).along (callbackPath pb) sb).writes.join (.still mem),
      .inr ⟨eq,live.finished finished,?_⟩⟩)⟩
  rw [result,gb,← regs.length,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl
end

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
