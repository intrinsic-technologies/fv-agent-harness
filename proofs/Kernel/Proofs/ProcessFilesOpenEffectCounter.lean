import Kernel.Proofs.FsSyscallOpenInode
import Kernel.Proofs.FamilyPathsMkdirLimit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x : View}

def Room (y : View) : Prop := y.pc = 0x203b8f → Paths.nextInode y.ram ≠ 0xffffffffffffffff

theorem checkCounter (pc : x.pc = 0x203b81) :
    OtherCert K 2 x (fun y => (y.pc = 0x203c5b ∨ y.pc = 0x203b8f) ∧ y.regs = x.regs ∧
      y.ram = x.ram ∧ Room y) := by
  apply AvoidCert.atPc pc
  refine cmpRipAvoid (markOther _ _ FsRun.OpenAlloc.ip203b81 rfl unchanged rfl) rfl (next := 0x203b89)
    (addr := 0x4292e0) (value := 0xffffffffffffffff) rfl
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · slot_guard []
  refine AvoidCert.jcc32 (markOther _ _ FsRun.OpenAlloc.ip203b89 rfl unchanged rfl) 0x203c5b 0x203b8f
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl,?_⟩)
  · split <;> simp
  · unfold Room Paths.nextInode
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    intro passed maxed
    rw [ite_eq_left maxed] at passed
    exact absurd passed (by decide)

theorem spillCount (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203b6d)
    (sp : x.regs[4] = 0x123fe98) (bp : x.regs[5] = 0x123fec0) :
    OtherCert K 7 x (fun y => (y.pc = 0x203c5b ∨ y.pc = 0x203b8f) ∧
      Room y ∧ y.regs[4] = 0x123fe80 ∧ y.regs[5] = 0x123fec0 ∧ y.regs[0] = 0xffffffffffffffe4 ∧
      KeepsRegs [0,4] x.regs y.regs ∧ y.ram = spillRam x.ram x.regs[1] x.regs[2] x.regs[7]) := by
  refine AvoidCert.bind (n := 5) (k := 2) (inodeFrameA hK pc sp bp) ?_
  rintro z ⟨zp,zs,zb,za,zk,zr⟩
  refine (checkCounter zp).weaken ?_
  rintro y ⟨yp,yr,ym,check⟩
  rw [yr,ym]
  exact ⟨yp,check,zs,zb,za,zk,zr⟩

theorem proCount (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203b60)
    (sp : x.regs[4] = 0x123fec8) :
    OtherCert K 14 x (fun y => (y.pc = 0x203c5b ∨ y.pc = 0x203b8f) ∧
      Room y ∧ y.regs[4] = 0x123fe80 ∧ y.regs[5] = 0x123fec0 ∧ y.regs[0] = 0xffffffffffffffe4 ∧
      KeepsRegs [0,4,5] x.regs y.regs ∧
      y.ram = spillRam (pushRam x.ram x.regs[5] x.regs[15] x.regs[14] x.regs[13] x.regs[12]
        x.regs[3]) x.regs[1] x.regs[2] x.regs[7]) := by
  refine AvoidCert.bind (n := 7) (k := 7) (inodePushA hK pc sp) ?_
  rintro z ⟨zp,zs,zb,zk,zr⟩
  refine (spillCount hK zp zs zb).weaken ?_
  rintro y ⟨yp,check,ys,yb,ya,yk,yr⟩
  have k1 := zk 1 (by decide) (by decide)
  have k2 := zk 2 (by decide) (by decide)
  have k7 := zk 7 (by decide) (by decide)
  refine ⟨yp,check,ys,yb,ya,?_,by rw [yr,zr,k1,k2,k7]⟩
  intro j hj keep
  simp at keep
  rw [yk j hj (by simp; omega),zk j hj (by simp; omega)]

theorem enterCount (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203dae)
    (sp : x.regs[4] = 0x123fed0) :
    OtherCert K 20 x (fun y => InodeEntered x y ∧ Room y) := by
  refine AvoidCert.bind (n := 6) (k := 14) (inodeArgsA hK pc sp) ?_
  rintro z ⟨zp,zs,zf,zn,zm,zk,zr⟩
  refine (proCount hK zp zs).weaken ?_
  rintro y ⟨yp,check,ys,yb,ya,yk,yr⟩
  have k3 : y.regs[3] = x.regs[3] :=
    (yk 3 (by decide) (by decide)).trans (zk 3 (by decide) (by decide))
  have k13 : y.regs[13] = x.regs[13] :=
    (yk 13 (by decide) (by decide)).trans (zk 13 (by decide) (by decide))
  refine ⟨?_,check⟩
  refine ⟨yp,ys,yb,ya,(yk 12 (by decide) (by decide)).trans zf,
    (yk 6 (by decide) (by decide)).trans zn,k3,k13,?_⟩
  have d := fun j (a : j < 32) (b : j ∉ [2,4,6,12]) => zk j a b
  rw [yr,zr,zm,zf,d 1 (by decide) (by decide),d 7 (by decide) (by decide),
    d 5 (by decide) (by decide),d 3 (by decide) (by decide),d 13 (by decide) (by decide),
    d 14 (by decide) (by decide),d 15 (by decide) (by decide)]
  all_goals rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
