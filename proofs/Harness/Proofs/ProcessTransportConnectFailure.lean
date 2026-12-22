import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ServiceElfClockAsk

import Harness.Proofs.ProcessTransportConnectReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ]
    {s t u : X86.State σ} {i j n : Nat} {vs : List Word}

variable [StackModel σ] {pad bx bp ra r14 r15 : Word}

omit [DataModel σ] [StackModel σ] in
theorem failedCode (p : At s 0x3e4) :
    ∃ t, CertPath s t 0x3e9 ∧ gpr t = setReg (gpr s) 0 0xffffffff :=
  (CertPath.start p).edit (op := op3e4 p.wide) 0x3e9 0 0xffffffff (pinned3e4 p.wide) p.ip rfl rfl

theorem errorAddress (timeout : Bool) (p : At s (if timeout then 0x3cc else 0x3b7)) :
    ∃ t, CertPath s t 0x3d3 ∧
      gpr t = setReg (gpr s) 0 (if timeout then 0x10002761c else 0x1000271dc) := by
  cases timeout with
  | true =>
    exact (CertPath.start p).edit (op := op3cc p.wide) 0x3d3 0 0x10002761c (pinned3cc p.wide) p.ip rfl rfl
  | false =>
    obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op3b7 p.wide) 0x3be 0 0x1000271dc
      (pinned3b7 p.wide) p.ip rfl rfl
    obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op3be p.wide) 0x3d3
      (pinned3be p.wide) pa.ip rfl rfl
    exact ⟨t,pt,gt.trans ga⟩

structure FailResult (s t : X86.State σ) (timeout : Bool) (n : Nat) (vs : List Word) : Prop where
  path : CertWalk s t
  frame : Fr t 0x3e4 n vs
  keep : Keep s t [0]
  writes : ∃ u, Binary.Change s u 0x10002e000 0x10002e008 ∧
    Binary.Change u t 0x10002f2c4 0x10002f2c8
  dead : memLoad t.external 0x10002f2c4 32 = 4
  reason : memLoad t.external 0x10002e000 64 =
    if timeout then 0x10002761c else 0x1000271dc

theorem failConnect [Separate σ] (timeout : Bool)
    (p : Fr s (if timeout then 0x3cc else 0x3b7) n vs)
    (w : DataWritable s 0x10002e000 8) (state : DataWritable s 0x10002f2c4 4) :
    ∃ t, FailResult s t timeout n vs := by
  obtain ⟨a,pa,ga⟩ := errorAddress timeout ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have w' := w.of_external_eq pa.mem
  obtain ⟨b,pb,sb⟩ := packetStore pa.toAt (op := op3d3 p.wide) 0x3da 0x10002e000
    (gpr a 0) w' (by decide) (pinned3d3 p.wide) ⟨pa.ip,w'⟩ rfl rfl
  have ch : Binary.Change s b 0x10002e000 0x10002e008 :=
    (Binary.Change.still pa.mem).then sb.change
  have z := ch.write state
  obtain ⟨t,pt,st⟩ := packetStore pb (op := op3da p.wide) 0x3e4 0x10002f2c4
    (4#32) z (by decide) (pinned3da p.wide) ⟨pb.ip,z⟩ rfl rfl
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [st.regs,sb.regs,ga]; rfl
  have d : Binary.Change s t 0x10002e000 0x10002f2c8 :=
    (ch.expand (by decide) (by decide)).then (st.change.expand (by decide) (by decide))
  refine ⟨t,pa.walk.join ((CertWalk.one sb.cert).join (CertWalk.one st.cert)),
    ⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.next sp d
      (Nat.le_trans (by decide : 0x10002f2c8 ≤ floor) p.bank.free.low)⟩,?_,
    ⟨b,ch,st.change⟩,readBack st.toPutBlock rfl (by decide),?_⟩
  · intro j free
    rw [st.regs,sb.regs,ga,setReg,ite_eq_right (by simpa only [List.mem_singleton] using free)]
  · rw [loadBefore st.change 0x10002e000 64 (by decide) (by decide),readBack sb.toPutBlock rfl (by decide),ga]
    rfl

theorem exitFailure (p : Fr s 0x3e4 n (pad :: bx :: r14 :: r15 :: bp :: ra :: vs))
    (limit : ra.toNat < memoryLimit σ) :
    ∃ t, Ascent s t 6 ∧ (ra = pcAt 0x1568 → CertWalk s t) ∧ ReadyToStep t ∧ t.RIP = ra ∧ gpr t 0 = 0xffffffff ∧
      gpr t 3 = bx ∧ gpr t 14 = r14 ∧ gpr t 15 = r15 ∧ gpr t 5 = bp ∧
      Keep s t [0,4,3,14,15,5] := by
  obtain ⟨a,pa,ga⟩ := failedCode ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have qa : Fr a 0x3e9 n (pad :: bx :: r14 :: r15 :: bp :: ra :: vs) :=
    ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  obtain ⟨t,dt,ct,r,ip,b,c,d,e,k⟩ := connectReturn qa limit
  refine ⟨t,⟨pa.walk.forget.join dt.path,dt.mem.trans pa.mem,by rw [dt.rsp,sp]⟩,
    fun a => pa.walk.join (ct a),r,ip,
    by rw [k 0 (by decide),ga]; rfl,b,c,d,e,?_⟩
  intro j free
  have ne : j ≠ 0 := fun eq => free (List.mem_cons.mpr (.inl eq))
  rw [k j (fun mem => free (List.mem_cons.mpr (.inr mem))),ga,setReg,ite_eq_right ne]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
