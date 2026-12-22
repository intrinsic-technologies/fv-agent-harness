import Kernel.Proofs.SysCallAdminExit
import Kernel.Proofs.NicAdminCheck

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x y : View} {a : Addr} {h : Nat}

theorem chkIdent (ip : x.pc = 0x209eef) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (tag : x.regs[8].setWidth 32 = BitVec.ofNat 32 h) (hh : h < 13) :
    OtherCert K 3 x (Kernel.Proofs.Direct.NicAdmin.Check.Step (if memLoad x.ram a 16 = BitVec.ofNat 16 h then
      0x209ef7 else 0x209f16) x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209eef rfl unchanged rfl) with [FsRecovery.Form16.read16,FsRecovery.Form16.halfword,si]
  · simpa using buf.sub 0 2 (by decide)
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209ef2 rfl unchanged rfl) with [PrepMap.cmpReg32X]
  refine AvoidCert.jcc (markOther _ _ NicAdmin.Check.ip209ef5 rfl unchanged rfl) 0x209f16 0x209ef7 (by decide) (by decide) (by decide) rfl ?_
  refine AvoidCert.done ⟨?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,Kernel.Proofs.Direct.NicAdmin.Check.neFlag,tag,Kernel.Proofs.Direct.NicAdmin.Check.same_id _ hh]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem chkOwner (ip : x.pc = 0x209ef7) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (bx : x.regs[3].setWidth 32 = 1) :
    OtherCert K 3 x (Kernel.Proofs.Direct.NicAdmin.Check.Step (if memLoad x.ram (a+3) 8 = 1 then 0x209eff else 0x209f16) x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209ef7 rfl unchanged rfl) with [Direct.Form.read8,si]
  · exact buf.sub 3 1 (by decide)
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209efb rfl unchanged rfl) with [PrepMap.cmpReg32]
  refine AvoidCert.jcc (markOther _ _ NicAdmin.Check.ip209efd rfl unchanged rfl) 0x209f16 0x209eff (by decide) (by decide) (by decide) rfl ?_
  refine AvoidCert.done ⟨?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,Kernel.Proofs.Direct.NicAdmin.Check.neFlag,bx,Kernel.Proofs.Direct.NicAdmin.Check.same_owner]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem chkStatus (ip : x.pc = 0x209eff) (si : x.regs[6] = a) (buf : Inside Inputs a 64) :
    OtherCert K 3 x (fun y => Kernel.Proofs.Direct.NicAdmin.Check.Step (if memLoad x.ram (a+2) 8 = 0 then
      0x209f0a else 0x209f18) x y ∧ y.regs[0] = 0) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ ip209eff rfl unchanged rfl) with [ProcRecovery.Magic.cmpByte,si]
  · exact buf.sub 2 1 (by decide)
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209f03 rfl unchanged rfl) with [Direct.Form.imm32]
  refine AvoidCert.jcc (markOther _ _ NicAdmin.Check.ip209f08 rfl unchanged rfl) 0x209f18 0x209f0a (by decide) (by decide) (by decide) rfl ?_
  refine AvoidCert.done ⟨⟨?_,?_,rfl⟩,by simp⟩
  · simp [StatusFlags.ofRFLAGS_store,Kernel.Proofs.Direct.NicAdmin.Check.neFlag]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem chkReject (ip : x.pc = 0x209f16) :
    OtherCert K 1 x (fun y => Kernel.Proofs.Direct.NicAdmin.Check.Step 0x209f18 x y ∧ y.regs[0] = 0) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209f16 rfl unchanged rfl) with [Direct.Form.xor32]
  refine AvoidCert.done ⟨⟨rfl,?_,rfl⟩,by simp⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

theorem chkExtended (ip : x.pc = 0x209f0a) (si : x.regs[6] = a) (buf : Inside Inputs a 64) :
    OtherCert K 4 x (fun y => Kernel.Proofs.Direct.NicAdmin.Check.Step 0x209f18 x y ∧
      y.regs[0] = if memLoad x.ram (a+4) 16 = 0 then 1 else 0) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209f0a rfl unchanged rfl) with [Direct.Form.xor32]
  refine AvoidCert.issue (markOther _ _ WordCompare.ip209f0c rfl unchanged rfl) rfl ?_ (fun _ => .nil) fun _ => ?_
  · direct_regs [Direct.WordCompare.imm8,Direct.WordCompare.Op.imm8,Direct.WordCompare.Op.form,si]
    exact buf.sub 4 2 (by decide)
  slot_avoid_step (markOther _ _ NicAdmin.Check.ip209f11 rfl unchanged rfl) with [Direct.WordCompare.imm8,Direct.WordCompare.Op.imm8,Direct.WordCompare.Op.form,
    Direct.Form.setByte,PrepCert.Form.setByte,PrepParams.byteWrite,si]
  refine AvoidCert.issue (markOther _ _ NicAdmin.Check.ip209f14 rfl unchanged rfl) rfl (by change (0x209f18 : Addr).toNat < 2^30; decide)
    (fun _ => .nil) fun _ => ?_
  direct_regs [Direct.Form.jmp8,Direct.Form.jump]
  refine AvoidCert.done ⟨⟨rfl,?_,rfl⟩,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]
  · have low (b : Bool) : mergeGPR 8 (setccSpec b) 0#64 = if b then 1#64 else 0#64 := by
      cases b <;> rfl
    have cc (u v : BitVec 16) : condHolds 4#4 (cmpSpec u v) = (u == v) := cmpSpec_ZF u v
    simp [low,cc]

theorem chkZero (a : Addr) (h : Nat) (ip : x.pc = 0x209f16) :
    OtherCert K 1 x (Kernel.Proofs.Direct.NicAdmin.Check.Checked a h x) := by
  refine (chkReject ip).weaken ?_
  rintro y ⟨done,zero⟩
  exact ⟨done,fun nz => False.elim (nz (by rw [zero]; rfl))⟩

theorem chkStatusAll (ip : x.pc = 0x209eff) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (id : memLoad x.ram a 16 = BitVec.ofNat 16 h) (flags : memLoad x.ram (a+3) 8 = 1) :
    OtherCert K (Kernel.Proofs.Direct.NicAdmin.Check.statusCost x.ram a) x (Kernel.Proofs.Direct.NicAdmin.Check.Checked a h x) := by
  unfold Kernel.Proofs.Direct.NicAdmin.Check.statusCost
  by_cases st : memLoad x.ram (a+2) 8 = 0
  · rw [ite_eq_left st]
    refine (chkStatus ip si buf).bind (k := 4) ?_
    rintro y ⟨s,_⟩
    have pc := s.pc
    rw [ite_eq_left st] at pc
    have ptr := (s.regs 6 (by decide) (by decide)).trans si
    refine (chkExtended pc ptr buf).weaken ?_
    rintro z ⟨last,ax⟩
    refine ⟨⟨last.pc,s.regs.trans last.regs,last.ram.trans s.ram⟩,fun nz => ⟨id,st,flags,?_⟩⟩
    rw [s.ram] at ax
    split at ax
    · assumption
    · exact False.elim (nz (by rw [ax]; rfl))
  · rw [ite_eq_right st]
    refine (chkStatus ip si buf).weaken ?_
    rintro y ⟨s,zero⟩
    rw [ite_eq_right st] at s
    exact ⟨s,fun nz => False.elim (nz (by rw [zero]; rfl))⟩

theorem chkOwnerAll (ip : x.pc = 0x209ef7) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (bx : x.regs[3].setWidth 32 = 1) (id : memLoad x.ram a 16 = BitVec.ofNat 16 h) :
    OtherCert K (Kernel.Proofs.Direct.NicAdmin.Check.ownerCost x.ram a) x (Kernel.Proofs.Direct.NicAdmin.Check.Checked a h x) := by
  unfold Kernel.Proofs.Direct.NicAdmin.Check.ownerCost
  by_cases good : memLoad x.ram (a+3) 8 = 1
  · rw [ite_eq_left good]
    refine (chkOwner ip si buf bx).bind fun y s => ?_
    rw [ite_eq_left good] at s
    have ptr := (s.regs 6 (by decide) (by decide)).trans si
    have next := chkStatusAll (K := K) (h := h) s.pc ptr buf (by rw [s.ram,id]) (by rw [s.ram,good])
    rw [s.ram] at next
    exact next.weaken fun _ out => out.pre s
  · rw [ite_eq_right good]
    refine (chkOwner ip si buf bx).bind (k := 1) fun y s => ?_
    rw [ite_eq_right good] at s
    exact (chkZero a h s.pc).weaken fun _ out => out.pre s

theorem validateA (ip : x.pc = 0x209eef) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (bx : x.regs[3].setWidth 32 = 1) (tag : x.regs[8].setWidth 32 = BitVec.ofNat 32 h)
    (hh : h < 13) : OtherCert K (Kernel.Proofs.Direct.NicAdmin.Check.cost x.ram a h) x (Kernel.Proofs.Direct.NicAdmin.Check.Checked a h x) := by
  unfold Kernel.Proofs.Direct.NicAdmin.Check.cost
  by_cases id : memLoad x.ram a 16 = BitVec.ofNat 16 h
  · rw [ite_eq_left id]
    refine (chkIdent ip si buf tag hh).bind fun y s => ?_
    rw [ite_eq_left id] at s
    have ptr := (s.regs 6 (by decide) (by decide)).trans si
    have phase : y.regs[3].setWidth 32 = 1 := by rw [s.regs 3 (by decide) (by decide),bx]
    have next := chkOwnerAll (K := K) (h := h) s.pc ptr buf phase (by rw [s.ram,id])
    rw [s.ram] at next
    exact next.weaken fun _ out => out.pre s
  · rw [ite_eq_right id]
    refine (chkIdent ip si buf tag hh).bind (k := 1) fun y s => ?_
    rw [ite_eq_right id] at s
    exact (chkZero a h s.pc).weaken fun _ out => out.pre s

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
