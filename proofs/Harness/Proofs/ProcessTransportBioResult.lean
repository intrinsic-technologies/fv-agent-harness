import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceSecureTimeCheck

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

def answer (written offered : Word) : Word :=
  if 0 < written.toInt ∧ written.toNat ≤ offered.toNat then
    (written.setWidth 32).setWidth 64
  else 0xffff9400

private theorem nonpositive (v : Word) :
    ((v == 0) || (v.msb != false)) = decide (v.toInt ≤ 0) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt,Bool.or_eq_true,beq_iff_eq,← BitVec.toInt_inj,
    show (0 : Word).toInt = (0 : Int) by rfl,bne_iff_ne,Bool.not_eq_false,decide_eq_true_eq]
  omega

private theorem low (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

theorem answer_rejected (offered : Word) :
    answer 0xffffffffffffffff offered = 0xffff9400 :=
  ite_eq_right (fun h => (by decide : ¬ 0 < (0xffffffffffffffff : Word).toInt) h.1)

theorem answer_zero (offered : Word) : answer 0 offered = 0xffff9400 :=
  ite_eq_right (fun h => (by decide : ¬ 0 < (0 : Word).toInt) h.1)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s : X86.State σ}

theorem checkResult (p : At s 0x166c) :
    ∃ t, CertPath s t 0x1680 ∧ Keep s t [0,1,2] ∧
      gpr t 0 = answer (gpr s 0) (gpr s 3) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op166c p.wide) 0x166f 1 (gpr s 0)
    (pinned166c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op166f p.wide) 0x1672
    (pinned166f p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := CertPath.editEffect (op := op1672 p.wide) pb 0x1677 2 0xffff9400
    (pinned1672 p.wide) pb.ip rfl rfl
  have longer : cond c 7 = !decide ((gpr s 0).toNat ≤ (gpr s 3).toNat) := by
    have fc : CoreTransfer.status c = CoreTransfer.status b :=
      ec.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    have fb : CoreTransfer.status b = cmpSpec (gpr a 0) (gpr a 3) := sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_7,fc,fb,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,ga]
    rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1677 p.wide) 0x167a 0
    ((if cond c 7 then dword c 2 else dword c 0).setWidth 64)
    (pinned1677 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op167a p.wide) 0x167d
    (pinned167a p.wide) pd.ip rfl rfl
  have fail : cond e 14 = decide ((gpr s 0).toInt ≤ 0) := by
    have z : (CoreTransfer.status e).ZF = ((gpr d 1 &&& gpr d 1) == 0) := ee.flags.2.2.2.1
    have sign : (CoreTransfer.status e).SF = (gpr d 1 &&& gpr d 1).msb := ee.flags.2.2.2.2.1
    have ov : (CoreTransfer.status e).OF = false := ee.flags.2.2.2.2.2
    have ptr : gpr d 1 = gpr s 0 := by rw [gd,gc,gb,ga]; rfl
    rw [CoreTransfer.cond,condHolds_14,z,sign,ov,BitVec.and_self,nonpositive,ptr]
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op167d p.wide) 0x1680 0
    ((if cond e 14 then dword e 2 else dword e 0).setWidth 64)
    (pinned167d p.wide) pe.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,hj.1,hj.2.1,hj.2.2,ite_false]
  have first : dword e 0 = if cond c 7 then dword c 2 else dword c 0 := by
    rw [dword,ge,gd]; exact low _
  have ax : dword c 0 = (gpr s 0).setWidth 32 := by rw [dword,gc,gb,ga]; rfl
  have dx : dword c 2 = 0xffff9400 := by rw [dword,gc]; rfl
  have dx' : dword e 2 = 0xffff9400 := by rw [dword,ge,gd,gc]; rfl
  have last : gpr t 0 = (if cond e 14 then dword e 2 else dword e 0).setWidth 64 := by
    rw [gt]; rfl
  rw [last,fail,first,longer,dx',dx,ax,answer]
  by_cases pos : 0 < (gpr s 0).toInt
  · rw [decide_eq_false (by omega : ¬ (gpr s 0).toInt ≤ 0)]
    by_cases le : (gpr s 0).toNat ≤ (gpr s 3).toNat
    · rw [decide_eq_true le,ite_eq_left (show 0 < (gpr s 0).toInt ∧ (gpr s 0).toNat ≤ (gpr s 3).toNat from ⟨pos,le⟩)]; rfl
    · rw [decide_eq_false le,ite_eq_right (show ¬ (0 < (gpr s 0).toInt ∧ (gpr s 0).toNat ≤ (gpr s 3).toNat) from fun h => le h.2)]; rfl
  · rw [decide_eq_true (by omega : (gpr s 0).toInt ≤ 0),ite_eq_right (show ¬ (0 < (gpr s 0).toInt ∧ (gpr s 0).toNat ≤ (gpr s 3).toNat) from fun h => pos h.1)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
