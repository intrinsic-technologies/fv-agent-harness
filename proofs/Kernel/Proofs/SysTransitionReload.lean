import Kernel.Proofs.SysTransitionFallback

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule (stackTF procTF cell)
open Kernel.Proofs.Direct.SlotModel.Schedule (Restored modeAddr userIP userSP stride)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev procWord (i : Fin 16) (m : Ram) (j : Nat) := memLoad m (cell (procTF i) j) 64

def CanResume (i : Fin 16) (m : Ram) : Prop :=
  procWord i m 18 = 0x2b ∧ procWord i m 21 = 0x23 ∧ (procWord i m 17).toNat < 2^47

structure FastSelection (i : Fin 16) (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x201fc1
  strideAt : x.regs[12] = stride i
  tf : x.regs[3] = stackTF
  sp : x.regs[4] = 0x123ff20
  word : memLoad x.ram 0x123ff48 64 = ret
  jump : ret = 0x2070b2 ∨ ret = 0x2071d0
  mode : memLoad x.ram (modeAddr i) 32 = 0

structure Reloaded (i : Fin 16) (ret : Addr) (x z : View) : Prop where
  copied : ∃ y, Restored i ret x y ∧ Prepared y.ram z

variable {x y z : View} {i : Fin 16} {ret : Addr}

theorem restored_valid (h : Restored i ret x y) :
    ValidReturn y.ram ↔ CanResume i x.ram := by
  have cs : Schedule.userCS y.ram = procWord i x.ram 18 := (h.words 18 (by decide)).read
  have ss : Schedule.userSS y.ram = procWord i x.ram 21 := (h.words 21 (by decide)).read
  have ip : userIP y.ram = procWord i x.ram 17 := (h.words 17 (by decide)).read
  unfold ValidReturn CanResume
  rw [cs,ss,ip]

theorem FastSelection.restore (a : FastSelection i ret x) : Cert 121 x (Restored i ret x) := by
  apply Schedule.schedule_return a.pc a.strideAt a.tf a.sp a.word
  rcases a.jump with h | h <;> rw [h] <;> decide

theorem FastSelection.reload (a : FastSelection i ret x) (ok : CanResume i x.ram) :
    Cert 152 x (Reloaded i ret x) := by
  refine a.restore.bind (m := 31) fun y h => ?_
  have zero : y.regs[0] = 0 := by rw [h.mode,a.mode]; rfl
  exact (selected_sysret h a.jump zero ((restored_valid h).mpr ok)).weaken fun _ p =>
    ⟨y,h,p⟩

theorem Reloaded.tables (p : Reloaded i ret x z) : Frame BootPT.area x.ram z.ram := by
  obtain ⟨y,h,r⟩ := p.copied
  rw [r.ram]
  exact h.tables

theorem Reloaded.ready (p : Reloaded i ret x z) : ReturnView z (procWord i x.ram 19) := by
  obtain ⟨y,h,r⟩ := p.copied
  have fl : userFlags y.ram = procWord i x.ram 19 := (h.words 19 (by decide)).read
  rw [← fl]
  exact r.ready

theorem Reloaded.rax (p : Reloaded i ret x z) :
    z.regs[0] = memLoad x.ram (procTF i + 112) 64 := by
  obtain ⟨_,h,r⟩ := p.copied
  exact r.rax h

theorem Reloaded.rcx (p : Reloaded i ret x z) : z.regs[1] = procWord i x.ram 17 := by
  obtain ⟨_,h,r⟩ := p.copied
  exact r.regs.r1.trans (h.words 17 (by decide)).read

theorem Reloaded.rsp (p : Reloaded i ret x z) : z.regs[4] = procWord i x.ram 20 := by
  obtain ⟨_,h,r⟩ := p.copied
  exact r.regs.r4.trans (h.words 20 (by decide)).read

end Kernel.Proofs.Direct.SlotModel.SysTransition
