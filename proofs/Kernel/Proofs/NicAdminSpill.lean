import Kernel.Proofs.NicAdminSubmitSites

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec EntryRestore.Nic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View} {r : Regs} {m n : Ram}

def Slot (s : Addr) : Prop := s = 0x123fd58 ∨ s = 0x123fde8 ∨ s = 0x123fe88

structure Saved (s ret : Addr) (r : Regs) (m : Ram) : Prop where
  bx : memLoad m (s-48) 64 = r[3]
  r12 : memLoad m (s-40) 64 = r[12]
  r13 : memLoad m (s-32) 64 = r[13]
  r14 : memLoad m (s-24) 64 = r[14]
  r15 : memLoad m (s-16) 64 = r[15]
  bp : memLoad m (s-8) 64 = r[5]
  ret : memLoad m s 64 = ret

theorem spill_saved (hs : Slot s) (back : memLoad x.ram s 64 = ret) :
    Saved s ret x.regs (Wait.spill s x) := by
  rcases hs with rfl | rfl | rfl <;> constructor <;> direct_readback [Wait.spill]
  all_goals exact back

theorem spill_frame (hs : Slot s) (x : View) :
    Frame (fun p => ¬ Window (s-48).toNat 48 p) x.ram (Wait.spill s x) := by
  rcases hs with rfl | rfl | rfl <;> direct_frame [Wait.spill]

theorem Saved.frame (h : Saved s ret r m) (hs : Slot s)
    (fr : Frame (Window (s-48).toNat 56) m n) : Saved s ret r n := by
  refine ⟨(fr.load ?_).trans h.bx,(fr.load ?_).trans h.r12,(fr.load ?_).trans h.r13,
    (fr.load ?_).trans h.r14,(fr.load ?_).trans h.r15,(fr.load ?_).trans h.bp,
    (fr.load ?_).trans h.ret⟩
  all_goals
    rcases hs with rfl | rfl | rfl <;> refine ⟨by decide,by decide,?_⟩
    all_goals
      intro p lo hi
      unfold Window
      simp only [BitVec.reduceSub, BitVec.reduceToNat,Nat.reduceDiv] at lo hi ⊢
      omega

structure Spilled (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x209d81
  sp : y.regs[4] = s-72
  bp : y.regs[5] = s-8
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = Wait.spill s x

macro "admin_spill " pc:term:max sp:term:max : tactic => `(tactic|
  (apply GuardCert.atPc $pc
   guard_step ip209d70 with [$sp]
   · direct_guard [$sp]
   guard_step ip209d71 with [$sp]
   guard_step ip209d74 with [$sp]
   · direct_guard [$sp]
   guard_step ip209d76 with [$sp]
   · direct_guard [$sp]
   guard_step ip209d78 with [$sp]
   · direct_guard [$sp]
   guard_step ip209d7a with [$sp]
   · direct_guard [$sp]
   guard_step ip209d7c with [$sp]
   · direct_guard [$sp]
   guard_step ip209d7d with [Form.subImm8,Form.sub_value]
   apply GuardCert.done
   refine ⟨rfl,?_,?_,?_,?_⟩
   case refine_3 =>
     intro j hj ok
     simp at ok
     simp [Ne.symm ok.1,Ne.symm ok.2]
   all_goals simp [Wait.spill]))

theorem saveAttributes (pc : x.pc = 0x209d70) (sp : x.regs[4] = 0x123fd58) :
    GuardCert 8 x (Spilled 0x123fd58 x) := by
  admin_spill pc sp

theorem saveQueue (pc : x.pc = 0x209d70) (sp : x.regs[4] = 0x123fde8) :
    GuardCert 8 x (Spilled 0x123fde8 x) := by
  admin_spill pc sp

theorem saveDisable (pc : x.pc = 0x209d70) (sp : x.regs[4] = 0x123fe88) :
    GuardCert 8 x (Spilled 0x123fe88 x) := by
  admin_spill pc sp

theorem save (hs : Slot s) (pc : x.pc = 0x209d70) (sp : x.regs[4] = s) :
    GuardCert 8 x (Spilled s x) := by
  rcases hs with rfl | rfl | rfl
  · exact saveAttributes pc sp
  · exact saveQueue pc sp
  · exact saveDisable pc sp

end Kernel.Proofs.Direct.NicAdmin.Submit
