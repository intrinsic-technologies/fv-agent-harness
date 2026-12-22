import Kernel.Proofs.FsSyscallOpenAllocSites
import Kernel.Proofs.FsSyscallOpenCreate
import Kernel.Proofs.FsSyscallOpenAlloc

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x : View}

def openModeW (v : Addr) : Addr := ((v.setWidth 32 &&& 0x1ff#32) ||| 0x8000#32).setWidth 64

def pushRam (r : Ram) (bp r15 r14 r13 r12 bx : Addr) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore r 0x123fec0#64 bp)
    0x123feb8#64 r15) 0x123feb0#64 r14) 0x123fea8#64 r13) 0x123fea0#64 r12) 0x123fe98#64 bx

def spillRam (r : Ram) (cx dx di : Addr) : Ram :=
  memStore (memStore (memStore r 0x123fe8c#64 (cx.setWidth 32)) 0x123fe90#64 (dx.setWidth 32))
    0x123fe94#64 (di.setWidth 32)

def enterRam (x : View) : Ram :=
  spillRam (pushRam (memStore x.ram 0x123fec8#64 0x203dca#64) x.regs[5] x.regs[15] x.regs[14]
    x.regs[13] x.regs[2] x.regs[3]) x.regs[1] (openModeW x.regs[15]) x.regs[7]

structure InodeEntered (x y : View) : Prop where
  pc : y.pc = 0x203c5b ∨ y.pc = 0x203b8f
  sp : y.regs[4] = 0x123fe80
  bp : y.regs[5] = 0x123fec0
  ax : y.regs[0] = 0xffffffffffffffe4
  fd : y.regs[12] = x.regs[2]
  name : y.regs[6] = 0x629400
  bx : y.regs[3] = x.regs[3]
  r13 : y.regs[13] = x.regs[13]
  ram : y.ram = enterRam x

theorem inodeArgsA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203dae)
    (sp : x.regs[4] = 0x123fed0) :
    OtherCert K 6 x (fun y => y.pc = 0x203b60 ∧ y.regs[4] = 0x123fec8 ∧
      y.regs[12] = x.regs[2] ∧ y.regs[6] = 0x629400 ∧ y.regs[2] = openModeW x.regs[15] ∧
      KeepsRegs [2,4,6,12] x.regs y.regs ∧ y.ram = memStore x.ram 0x123fec8#64 0x203dca#64) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203dae rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203db1 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203db4 rfl unchanged rfl) with
    [Direct.PrepMemory.andImm32,Direct.UserMap.and_value]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203dba rfl unchanged rfl) with [Direct.PrepPci.orImm32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203dc0 rfl unchanged rfl) with []
  all_goals try exact trivial
  refine AvoidCert.call (markOther _ _ OpenGap.ip203dc5 rfl unchanged rfl) 0x203b60 0x203dca
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]
    exact stackInside (by decide) (by decide)
  · rw [sp]
    exact avoidStack hK _ (by decide) (by decide) _
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,by simp,?_,?_,?_⟩
  · simp [openModeW]
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (2:Nat) ≠ j by omega),
      eq_false (show (4:Nat) ≠ j by omega),eq_false (show (6:Nat) ≠ j by omega),
      eq_false (show (12:Nat) ≠ j by omega),↓reduceIte]
  · simp [sp]

theorem inodePushA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203b60)
    (sp : x.regs[4] = 0x123fec8) :
    OtherCert K 7 x (fun y => y.pc = 0x203b6d ∧ y.regs[4] = 0x123fe98 ∧
      y.regs[5] = 0x123fec0 ∧ KeepsRegs [4,5] x.regs y.regs ∧
      y.ram = pushRam x.ram x.regs[5] x.regs[15] x.regs[14] x.regs[13] x.regs[12] x.regs[3]) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b60 rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b61 rfl unchanged rfl) with [sp]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b64 rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b66 rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b68 rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b6a rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b6c rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (4:Nat) ≠ j by omega),
      eq_false (show (5:Nat) ≠ j by omega),↓reduceIte]
  · simp [pushRam]

theorem cmpRipAvoid {P : Addr → Prop} {S : Addr → Form → Prop} {here next addr value : Addr}
    {disp : BitVec 32} {imm : BitVec 8} {cost : Nat} {Q : View → Prop}
    (site : S here (Direct.Form.cmpMem8 0x48 (.rip disp) imm))
    (pc : x.pc = here) (fall : here + 8 = next) (ea : next + disp.signExtend 64 = addr)
    (num : imm.signExtend 64 = value) (read : Inside Inputs addr 8)
    (cont : AvoidCert P S cost
      ⟨next,x.regs,(cmpSpec (memLoad x.ram addr 64) value).store x.flags,x.ram⟩ Q) :
    AvoidCert P S (cost+1) x Q := by
  refine AvoidCert.issue site pc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 8 + disp.signExtend 64) 8
    rw [pc,fall,ea]
    exact read
  change AvoidCert P S cost ⟨x.pc+8,x.regs,(cmpSpec
    (memLoad x.ram (x.pc + 8 + disp.signExtend 64) 64) (imm.signExtend 64)).store x.flags,x.ram⟩ Q
  rw [pc,fall,ea,num]
  exact cont

theorem inodeFrameA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203b6d)
    (sp : x.regs[4] = 0x123fe98) (bp : x.regs[5] = 0x123fec0) :
    OtherCert K 5 x (fun y => y.pc = 0x203b81 ∧
      y.regs[4] = 0x123fe80 ∧ y.regs[5] = 0x123fec0 ∧ y.regs[0] = 0xffffffffffffffe4 ∧
      KeepsRegs [0,4] x.regs y.regs ∧ y.ram = spillRam x.ram x.regs[1] x.regs[2] x.regs[7]) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b6d rfl unchanged rfl) with 
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b71 rfl unchanged rfl) with [bp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b74 rfl unchanged rfl) with [bp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b77 rfl unchanged rfl) with [bp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ FsRun.OpenAlloc.ip203b7a rfl unchanged rfl) with []
  all_goals try exact trivial
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp [bp],by simp,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),
      eq_false (show (4:Nat) ≠ j by omega),↓reduceIte]
  · simp [spillRam]

theorem inodeCountA (pc : x.pc = 0x203b81) :
    OtherCert K 2 x (fun y => (y.pc = 0x203c5b ∨ y.pc = 0x203b8f) ∧ y.regs = x.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  refine cmpRipAvoid (markOther _ _ FsRun.OpenAlloc.ip203b81 rfl unchanged rfl) rfl (next := 0x203b89)
    (addr := 0x4292e0) (value := 0xffffffffffffffff) rfl
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · slot_guard []
  refine AvoidCert.jcc32 (markOther _ _ FsRun.OpenAlloc.ip203b89 rfl unchanged rfl) 0x203c5b 0x203b8f
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  split <;> simp

theorem inodeSpillA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203b6d)
    (sp : x.regs[4] = 0x123fe98) (bp : x.regs[5] = 0x123fec0) :
    OtherCert K 7 x (fun y => (y.pc = 0x203c5b ∨ y.pc = 0x203b8f) ∧
      y.regs[4] = 0x123fe80 ∧ y.regs[5] = 0x123fec0 ∧ y.regs[0] = 0xffffffffffffffe4 ∧
      KeepsRegs [0,4] x.regs y.regs ∧ y.ram = spillRam x.ram x.regs[1] x.regs[2] x.regs[7]) := by
  refine AvoidCert.bind (n := 5) (k := 2) (inodeFrameA hK pc sp bp) ?_
  rintro z ⟨zp,zs,zb,za,zk,zr⟩
  refine (inodeCountA zp).weaken ?_
  rintro y ⟨yp,yr,ym⟩
  rw [yr,ym]
  exact ⟨yp,zs,zb,za,zk,zr⟩

theorem inodeProA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203b60)
    (sp : x.regs[4] = 0x123fec8) :
    OtherCert K 14 x (fun y => (y.pc = 0x203c5b ∨ y.pc = 0x203b8f) ∧
      y.regs[4] = 0x123fe80 ∧ y.regs[5] = 0x123fec0 ∧ y.regs[0] = 0xffffffffffffffe4 ∧
      KeepsRegs [0,4,5] x.regs y.regs ∧
      y.ram = spillRam (pushRam x.ram x.regs[5] x.regs[15] x.regs[14] x.regs[13] x.regs[12]
        x.regs[3]) x.regs[1] x.regs[2] x.regs[7]) := by
  refine AvoidCert.bind (n := 7) (k := 7) (inodePushA hK pc sp) ?_
  rintro z ⟨zp,zs,zb,zk,zr⟩
  refine (inodeSpillA hK zp zs zb).weaken ?_
  rintro y ⟨yp,ys,yb,ya,yk,yr⟩
  have k1 := zk 1 (by decide) (by decide)
  have k2 := zk 2 (by decide) (by decide)
  have k7 := zk 7 (by decide) (by decide)
  refine ⟨yp,ys,yb,ya,?_,by rw [yr,zr,k1,k2,k7]⟩
  intro j hj keep
  simp at keep
  rw [yk j hj (by simp; omega),zk j hj (by simp; omega)]

theorem inodeEnterA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203dae)
    (sp : x.regs[4] = 0x123fed0) :
    OtherCert K 20 x (InodeEntered x) := by
  refine AvoidCert.bind (n := 6) (k := 14) (inodeArgsA hK pc sp) ?_
  rintro z ⟨zp,zs,zf,zn,zm,zk,zr⟩
  refine (inodeProA hK zp zs).weaken ?_
  rintro y ⟨yp,ys,yb,ya,yk,yr⟩
  have k3 : y.regs[3] = x.regs[3] :=
    (yk 3 (by decide) (by decide)).trans (zk 3 (by decide) (by decide))
  have k13 : y.regs[13] = x.regs[13] :=
    (yk 13 (by decide) (by decide)).trans (zk 13 (by decide) (by decide))
  refine ⟨yp,ys,yb,ya,(yk 12 (by decide) (by decide)).trans zf,
    (yk 6 (by decide) (by decide)).trans zn,k3,k13,?_⟩
  have d := fun j (a : j < 32) (b : j ∉ [2,4,6,12]) => zk j a b
  rw [yr,zr,zm,zf,d 1 (by decide) (by decide),d 7 (by decide) (by decide),
    d 5 (by decide) (by decide),d 3 (by decide) (by decide),d 13 (by decide) (by decide),
    d 14 (by decide) (by decide),d 15 (by decide) (by decide)]
  all_goals rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
