import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceElfClockAsk

import Harness.Proofs.ServiceHttpSetup
import X86Proofs.Refine.Lemma.Norm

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

theorem randomResult (p : At s 0x2c5) :
    ∃ t, CertPath s t (if !(gpr s 0 == 6) then 0x3b7 else 0x2cf) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op2c5 p.wide) 0x2c9
    (pinned2c5 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op2c9 p.wide) 0x3b7 0x2cf 5
    (pinned2c9 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (6) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem synDeadline (p : At s 0x371) :
    ∃ t, CertPath s t (if !decide ((gpr s 0).toNat < (gpr s 15).toNat) then 0x3cc else 0x376) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op371 p.wide) 0x374
    (pinned371 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op374 p.wide) 0x3cc 0x376 3
    (pinned374 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 15) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem resendCheck (p : At s 0x379) :
    ∃ t, CertPath s t (if decide ((gpr s 0).toNat < (gpr s 14).toNat) then 0x3ac else 0x37e) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op379 p.wide) 0x37c
    (pinned379 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op37c p.wide) 0x3ac 0x37e 2
    (pinned37c p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 14) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem closeDeadline (p : At s 0xbdc) :
    ∃ t, CertPath s t (if !decide ((gpr s 0).toNat < (gpr s 3).toNat) then 0xbea else 0xbe1) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opbdc p.wide) 0xbdf
    (pinnedbdc p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbdf p.wide) 0xbea 0xbe1 3
    (pinnedbdf p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 3) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem closeDead (p : At s 0xbea) (rd : DataReadable s 0x10002f2c4 4) :
    ∃ t, CertPath s t (if (memLoad s.external 0x10002f2c4 32 == 4) then 0xc11 else 0xbf3) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opbea p.wide) 0xbf1
    (pinnedbea p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbf1 p.wide) 0xc11 0xbf3 4
    (pinnedbf1 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external 0x10002f2c4 32) (4) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem closeBuffer (p : At s 0xbf3) (rd : DataReadable s 0x10002f2a0 8) :
    ∃ t, CertPath s t (if !(memLoad s.external 0x10002f2a0 64 == 0) then 0xc11 else 0xbfd) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opbf3 p.wide) 0xbfb
    (pinnedbf3 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbfb p.wide) 0xc11 0xbfd 5
    (pinnedbfb p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external 0x10002f2a0 64) (0) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem synDispatch (p : At s 0x376) :
    ∃ t, CertPath s t
      (if (gpr s 0).toNat < (gpr s 14).toNat then 0x3ac else 0x37e) ∧
      gpr t = setReg (gpr s) 3 (gpr s 0) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op376 p.wide) 0x379 3 (gpr s 0)
    (pinned376 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := resendCheck pa.toAt
  simp only [ga,decide_eq_true_eq] at pt
  exact ⟨t,pa.join pt,gt.trans ga⟩

theorem firstSyn (p : At s 0x376) (resend : gpr s 14 = 0) :
    ∃ t, CertPath s t 0x37e ∧ gpr t = setReg (gpr s) 3 (gpr s 0) := by
  obtain ⟨t,pt,gt⟩ := synDispatch p
  rw [resend] at pt
  simp at pt
  exact ⟨t,pt,gt⟩

theorem closeRepeat (p : At s 0xbe6) :
    ∃ t, CertPath s t (if dword s 0 == 0 then 0xbc9 else 0xbea) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opbe6 p.wide) 0xbe8
    (pinnedbe6 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbe8 p.wide) 0xbc9 0xbea 4
    (pinnedbe8 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem closeDrained (p : At s 0xbc9)
    (una : DataReadable s 0x10002f2c0 4) (nxt : DataReadable s 0x10002f2bc 4) :
    let x := memLoad s.external 0x10002f2c0 32
    let y := memLoad s.external 0x10002f2bc 32
    ∃ t, CertPath s t (if x == y then 0xbea else 0xbd7) ∧
      gpr t = setReg (gpr s) 0 (x.setWidth 64) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opbc9 p.wide) 0xbcf 0
    ((memLoad s.external 0x10002f2c0 32).setWidth 64)
    (pinnedbc9 p.wide) ⟨p.ip,una⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := opbcf p.wide) 0xbd5
    (pinnedbcf p.wide) ⟨pa.ip,nxt.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := opbd5 p.wide) 0xbea 0xbd7 4
    (pinnedbd5 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b =
      cmpSpec (dword a 0) (memLoad a.external 0x10002f2bc 32) := sameFlags eb.flags
  have x : dword a 0 = memLoad s.external 0x10002f2c0 32 := by
    unfold dword
    rw [ga]
    simp [setReg]
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,x,pa.mem] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem closeStore [Separate σ] (p : At s 0xc17) (w : DataWritable s 0x10002f2c4 4) :
    ∃ t, At t 0xc21 ∧ PutBlock s t 0xc21 0x10002f2c4 (0#32) ∧
      memLoad t.external 0x10002f2c4 32 = 0 := by
  obtain ⟨t,pt,wt⟩ := p.store (op := opc17 p.wide) 0xc21 0x10002f2c4 (0#32)
    w (by decide) (pinnedc17 p.wide) ⟨p.ip,w⟩ rfl rfl
  exact ⟨t,pt,wt,readBack wt rfl (by decide)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
