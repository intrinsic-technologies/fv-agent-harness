import Kernel.Proofs.NicBarAckSites
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.NicBarPayloadGuard

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open EntryRestore.Nic.Link (Output)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def checkPc (p : Addr) := p+2+2
def leaPc (p : Addr) := checkPc p+3+2
def storePc (p : Addr) := leaPc p+3
def srcReg (r : BitVec 3) := gprIndex (gprNumber 0 0 r)

structure Code (p exit : Addr) (old head : Fin 32) (dst : BitVec 3) : Prop where
  cmp : ∃ m, Site p (PrepMap.cmpReg32 m) ∧
    srcReg (modrmRm m) = old ∧ srcReg (modrmReg m) = head
  skip : Site (p+2) (Form.jcc 4 11)
  same : p+2+2+(11#8).signExtend 64 = exit
  test : Site (checkPc p) (Form.cmp32 0xfa 2)
  reject : Site (checkPc p+3) (Form.jcc 5 6)
  bad : checkPc p+3+2+(6#8).signExtend 64 = exit
  low : exit.toNat < 2^30
  lea : ∃ r : BitVec 4, Site (leaPc p) (PrepMap.lea32 dst (.base r (.d8 16))) ∧
    gprIndex (r.setWidth 5) = head
  dstReg : (srcReg dst).val = 0 ∨ (srcReg dst).val = 1
  distinct : srcReg dst ≠ head
  bar : At (storePc p) exit 14 0xa8000040 Reg.aenqHead (.reg dst)
  ack : AckPc (storePc p)

theorem first : Code 0x20926f 0x20927e 0 3 0 :=
  ⟨⟨0xd8,ip20926f,rfl,rfl⟩,ip209271,by decide,ip209273,ip209276,by decide,by decide,
    ⟨3,ip209278,rfl⟩,.inl rfl,by decide,ip20927b,.inl rfl⟩

theorem second : Code 0x2093c6 0x2093d5 3 0 1 :=
  ⟨⟨0xc3,ip2093c6,rfl,rfl⟩,ip2093c8,by decide,ip2093ca,ip2093cd,by decide,by decide,
    ⟨0,ip2093cf,rfl⟩,.inr rfl,by decide,ip2093d2,.inr rfl⟩

variable {p exit : Addr} {old head : Fin 32} {dst : BitVec 3} {v : View} {h q : Nat}

private theorem narrow (a : Addr) (val : a.toNat = h) (bound : h < 2^32) :
    (a.setWidth 32).toNat = h := by
  rw [BitVec.toNat_setWidth,val,Nat.mod_eq_of_lt bound]

theorem Code.headGuard (code : Code p exit old head dst) (ip : v.pc = p)
    (prev : v.regs[old].toNat = h) (curr : v.regs[head].toNat = q)
    (lo : h ≤ q) (bound : q+16 < 0xffffffff) :
    Guard 2 v (Output (if h = q then exit else checkPc p) v.regs v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  obtain ⟨m,cmp,a,b⟩ := code.cmp
  refine .issue (mark _ _ _ (payloadSite cmp (show 0 < 2 by decide)
    (show (some 0x39 : Option UInt8) ≠ some 0x55 by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨p+2,v.regs,(cmpSpec (v.regs[srcReg (modrmRm m)].setWidth 32)
    (v.regs[srcReg (modrmReg m)].setWidth 32)).store v.flags,v.ram⟩ _
  rw [congrArg (fun k : Fin 32 => v.regs[k]) a,congrArg (fun k : Fin 32 => v.regs[k]) b]
  refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.jcc
    (mark _ _ _ (payloadSite code.skip (by decide) (by decide)) (fun _ _ => rfl))
    exit (checkPc p) code.same rfl code.low rfl (.done ⟨?_,rfl,rfl⟩)
  have eq : v.regs[old].setWidth 32 = v.regs[head].setWidth 32 ↔ h = q := by
    have lhs := narrow _ prev (by omega)
    have rhs := narrow _ curr (by omega)
    exact ⟨fun e => lhs.symm.trans ((congrArg BitVec.toNat e).trans rhs),
      fun e => BitVec.eq_of_toNat_eq (lhs.trans (e.trans rhs.symm))⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq,eq]

theorem statusEq (a : Addr) (status : a = 1 ∨ a = 2) :
    a.setWidth 32 = 2 ↔ a = 2 := by
  rcases status with rfl|rfl <;> decide

theorem Code.testGuard (code : Code p exit old head dst) (ip : v.pc = checkPc p)
    (status : v.regs[2] = 1 ∨ v.regs[2] = 2) :
    Guard 2 v (Output (if v.regs[2] ≠ 2 then exit else leaPc p) v.regs v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite code.test (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨checkPc p+3,v.regs,
    (cmpSpec (v.regs[2].setWidth 32) 2).store v.flags,v.ram⟩ _
  refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.jcc
    (mark _ _ _ (payloadSite code.reject (by decide) (by decide)) (fun _ _ => rfl))
    exit (leaPc p) code.bad rfl code.low rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
    Ne,statusEq _ status]

theorem Code.addGuard (code : Code p exit old head dst) (ip : v.pc = leaPc p)
    (curr : v.regs[head].toNat = q) (bound : q+16 < 0xffffffff) :
    Guard 1 v (Output (storePc p) (Vector.set v.regs (srcReg dst) (bump (q+16))) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  obtain ⟨r,lea,idx⟩ := code.lea
  refine .issue (mark _ _ _ (payloadSite lea (show 0 < 3 by decide)
    (show (some 0x8d : Option UInt8) ≠ some 0x55 by decide)) (fun _ _ => rfl))
    rfl trivial (fun _ => .nil) fun _ => .done ⟨rfl,?_,rfl⟩
  have addr : ((v.regs[gprIndex (r.setWidth 5)] + 16).setWidth 32).setWidth 64 =
      bump (q+16) := by
    apply BitVec.eq_of_toNat_eq
    rw [congrArg (fun k : Fin 32 => v.regs[k]) idx,bump,BitVec.toNat_ofNat,
      BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,curr,
      show (16 : Addr).toNat = 16 by rfl]
    omega
  change Vector.set v.regs (srcReg dst)
    (((v.regs[gprIndex (r.setWidth 5)] + 16).setWidth 32).setWidth 64) = _
  rw [addr]

end Kernel.Proofs.Direct.NicBar.Ack
