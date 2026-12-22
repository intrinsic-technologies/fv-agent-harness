import Harness.Proofs.ProcessTransportAppReadStack
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessTransportBioGuest

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {i : Nat} {s q u t : Slot.CPU} {vs : List Word}

structure Prepared (s q u : Slot.CPU) (vs : List Word) : Prop where
  start : Point s 0x17c7 6 vs
  path : AppSend.Path s q 0x17d4
  spq : stackPtr q = stackPtr s
  push : Pushed q u SecureForeign.mbedtls_ssl_read.pc (pcAt 0x17d9)
  edge : ServiceStep q u
  same : SameTransport q u
  entry : Point u SecureForeign.mbedtls_ssl_read.pc 5 (pcAt 0x17d9 :: vs)
  args : ReadArgs u
  delta : Delta s u (stackPtr s).toNat
  flags : SameFlags s u
  sp : stackPtr u + 8 = stackPtr s
  dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat
  kept : Kept s u

theorem prepare (p : Point s 0x17c7 6 vs) (out : gpr s 15 = Secure.inBuf)
    (len : gpr s 14 = 16384) (space : WritableRange s Secure.inBuf 16384) :
    ∃ q u, Prepared s q u vs := by
  obtain ⟨x,px,gx⟩ := (AppSend.Path.start p.here).edit (op := op17c7 p.wide) 0x17ce 7 streamAddr
    (pinned17c7 p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.edit (op := op17ce p.wide) 0x17d1 6 (gpr x 15)
    (pinned17ce p.wide) px.ip rfl rfl
  obtain ⟨q,hq,gq⟩ := py.edit (op := op17d1 p.wide) 0x17d4 2 (gpr y 14)
    (pinned17d1 p.wide) py.ip rfl rfl
  have spq : stackPtr q = stackPtr s := by change gpr q 4 = _; rw [gq,gy,gx]; rfl
  have pq := p.after (.same hq.mem) hq.ready hq.ip spq
  obtain ⟨u,call⟩ := pq.here.call pq.bank.room Foreign.mbedtls_ssl_read.pc 0x17d9 0x1c92c
    (pinned17d4 p.wide) rfl rfl (by decide)
  obtain ⟨pu,du,fu,dist⟩ := pq.push call
  rw [spq] at du dist
  have delta := (Delta.same hq.mem).join du
  have args : ReadArgs u :=
    ⟨by rw [call.keep 7 (by decide),gq,gy,gx]; rfl,
     by rw [call.keep 6 (by decide),gq,gy,gx]; exact out,
     by rw [call.keep 2 (by decide),gq,gy,gx]; exact len,space.move delta.change⟩
  have edge := ServiceStep.ofStep pq.here (op17d4 p.wide) ⟨pq.rip,pq.bank.room⟩
    (pinned17d4 p.wide) call.step (flow := by rw [call.rip]; decide)
  refine ⟨q,u,p,hq,spq,call,edge,pushedSame pq call,pu,args,delta,(flags_same hq.mem).then fu,
    by rw [call.sp,pushAddr,BitVec.sub_add_cancel,spq],dist,?_⟩
  intro j hj
  have free : ∀ j ∈ preserved, j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7 := by decide
  obtain ⟨n2,n6,n7⟩ := free j hj
  rw [singleKept call.keep j hj,gq,gy,gx,setReg,ite_eq_right n2,
    setReg,ite_eq_right n6,setReg,ite_eq_right n7]

theorem Prepared.sampled (h : Prepared s q u vs) (b : Boundary r i u) :
    mbedArguments .mbedtls_ssl_read (slotCpu r i) ∧
      ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r i)) := by
  have pr := b.projection
  refine ⟨⟨rfl,.inr (.inr (.inl ⟨rfl,?_⟩))⟩,?_⟩
  · have args := h.args
    refine ⟨(pr.regs 7 (by decide)).trans args.stream,(pr.regs 6 (by decide)).trans args.out,
      (pr.regs 2 (by decide)).trans args.len,args.space.start,args.space.bound,?_⟩
    intro j lt
    have w := args.space.bytes j lt
    exact ⟨w.low,w.mem.1,fun d hd =>
      (congrArg Option.isSome (pr.bytes _)).trans (w.mem.2 d hd)⟩
  · have top : Kernel.Spec.Machine.stackTop (slotCpu r i) = pcAt 0x17d9 :=
      pr.top.trans h.entry.bank.top
    rw [top]
    decide

structure Resumed (s t : Slot.CPU) (vs : List Word) : Prop where
  point : Point t 0x17d9 6 vs
  delta : ReadDelta s t (stackPtr s).toNat
  flags : SameFlags s t
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  bound : (dword t 0).toInt.toNat ≤ 16384
  bytes : ∃ raw, Resident t.external Secure.inBuf raw ∧ raw.length = (dword t 0).toInt.toNat

theorem Prepared.restore (h : Prepared s q u vs)
    (back : LibraryReturn .mbedtls_ssl_read u t) : Resumed s t vs := by
  have room : (stackPtr u).toNat ≤ (stackPtr s).toNat := by have := h.dist; omega
  have ch := h.delta.forRead.join (back.read.widen room)
  have sp : stackPtr t = stackPtr s := back.back.2.trans h.sp
  obtain ⟨le,data⟩ := back.result.2.2.2.2 rfl
  change (dword t 0).toInt.toNat ≤ (gpr u 2).toNat at le
  rw [h.args.len] at le
  exact ⟨h.start.afterRead ch back.ready (back.back.1.trans h.entry.bank.top) sp,
    ch,h.flags.then back.flags,sp,thenKept h.kept back.result.1,le,data⟩

theorem signedLength {v : BitVec 32} (positive : 0 < v.toInt) :
    v.toInt.toNat = v.toNat := by
  have clear : v.msb = false := by rw [BitVec.msb_eq_toInt,decide_eq_false (by omega)]
  exact BitVec.toNat_toInt_of_msb _ clear

theorem Resumed.valid (h : Resumed s t vs) (positive : 0 < (dword t 0).toInt) :
    countOK (dword t 0) := ⟨positive,signedLength positive ▸ h.bound⟩

theorem Resumed.block (h : Resumed s t vs) (good : countOK (dword t 0)) :
    ∃ raw, Resident t.external Secure.inBuf raw ∧ raw.length = (dword t 0).toNat := by
  obtain ⟨raw,res,len⟩ := h.bytes
  exact ⟨raw,res,len.trans (signedLength good.1)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
