import Kernel.Proofs.EntryRestoreNicWaitSites

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View} {r : Regs} {m n : Ram}

def Slot (s : Addr) : Prop := s = 0x123fe68 ∨ s = 0x123fe88

def spill (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    (s-8) x.regs[5]) (s-16) x.regs[15]) (s-24) x.regs[14])
    (s-32) x.regs[13]) (s-40) x.regs[12]) (s-48) x.regs[3]

def placed (s : Addr) (x : View) : Ram :=
  memStore (memStore (spill s x) (s-56) (x.regs[6].setWidth 32)) (s-52) (x.regs[7].setWidth 32)

structure Saved (s ret : Addr) (r : Regs) (m : Ram) : Prop where
  want : memLoad m (s-56) 32 = r[6].setWidth 32
  mask : memLoad m (s-52) 32 = r[7].setWidth 32
  bx : memLoad m (s-48) 64 = r[3]
  r12 : memLoad m (s-40) 64 = r[12]
  r13 : memLoad m (s-32) 64 = r[13]
  r14 : memLoad m (s-24) 64 = r[14]
  r15 : memLoad m (s-16) 64 = r[15]
  bp : memLoad m (s-8) 64 = r[5]
  ret : memLoad m s 64 = ret

theorem placed_saved (hs : Slot s) (back : memLoad x.ram s 64 = ret) :
    Saved s ret x.regs (placed s x) := by
  rcases hs with rfl | rfl <;> constructor <;> direct_readback [placed,spill]
  all_goals exact back

theorem placed_frame (hs : Slot s) (x : View) :
    Frame (fun p => ¬ Window (s-96).toNat 96 p) x.ram (placed s x) := by
  rcases hs with rfl | rfl <;> direct_frame [placed,spill]

theorem Saved.slice (h : Saved s ret r m) (hs : Slot s)
    (fr : Frame (Window (s-56).toNat 64) m n) : Saved s ret r n := by
  rcases hs with rfl | rfl <;> refine ⟨(fr.load ?_).trans h.want,(fr.load ?_).trans h.mask,
    (fr.load ?_).trans h.bx,(fr.load ?_).trans h.r12,(fr.load ?_).trans h.r13,
    (fr.load ?_).trans h.r14,(fr.load ?_).trans h.r15,(fr.load ?_).trans h.bp,
    (fr.load ?_).trans h.ret⟩
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    unfold Window
    simp only [BitVec.reduceSub, BitVec.reduceToNat,Nat.reduceDiv] at lo hi ⊢
    omega

structure Spilled (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x209c3d
  sp : y.regs[4] = s-48
  bp : y.regs[5] = s-8
  si : y.regs[6] = x.regs[6]
  di : y.regs[7] = x.regs[7]
  ram : y.ram = spill s x
  keep : KeepsRegs [4,5] x.regs y.regs

macro "aws_wait_pushes " pc:term:max sp:term:max : tactic => `(tactic|
  (apply GuardCert.atPc $pc
   guard_step ip209c30 with [$sp]
   · direct_guard [$sp]
   guard_step ip209c31 with [$sp]
   guard_step ip209c34 with [$sp]
   · direct_guard [$sp]
   guard_step ip209c36 with [$sp]
   · direct_guard [$sp]
   guard_step ip209c38 with [$sp]
   · direct_guard [$sp]
   guard_step ip209c3a with [$sp]
   · direct_guard [$sp]
   guard_step ip209c3c with [$sp]
   · direct_guard [$sp]
   apply GuardCert.done
   refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
   case refine_6 =>
     intro j hj hj'
     simp at hj'
     simp [Ne.symm hj'.1,Ne.symm hj'.2]
   all_goals simp [spill]))

theorem save_stop (pc : x.pc = 0x209c30) (sp : x.regs[4] = 0x123fe68) :
    GuardCert 7 x (Spilled 0x123fe68 x) := by
  aws_wait_pushes pc sp

theorem save_init (pc : x.pc = 0x209c30) (sp : x.regs[4] = 0x123fe88) :
    GuardCert 7 x (Spilled 0x123fe88 x) := by
  aws_wait_pushes pc sp

theorem save (hs : Slot s) (pc : x.pc = 0x209c30) (sp : x.regs[4] = s) :
    GuardCert 7 x (Spilled s x) := by
  rcases hs with rfl | rfl
  · exact save_stop pc sp
  · exact save_init pc sp

structure Setup (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x209c4a
  sp : y.regs[4] = s-72
  bp : y.regs[5] = s-8
  count : y.regs[15] = 0
  ram : y.ram = placed s x
  keep : KeepsRegs [4,5,15] x.regs y.regs

theorem setup (hs : Slot s) (h : Spilled s x y) :
    GuardCert 4 y (Setup s x) := by
  rcases hs with rfl | rfl
  all_goals
    apply GuardCert.atPc h.pc
    guard_step ip209c3d with [Form.subImm8,Form.sub_value,h.sp]
    guard_step ip209c41 with [h.bp,h.si]
    · direct_guard [h.bp]
    guard_step ip209c44 with [h.bp,h.di]
    · direct_guard [h.bp]
    guard_step ip209c47 with [PrepCert.Form.xor32X]
    apply GuardCert.done
    refine ⟨rfl,?_,?_,?_,?_,?_⟩
    case refine_5 =>
      intro j hj hj'
      simp at hj'
      simp [Ne.symm hj'.1,Ne.symm hj'.2.2]
      exact h.keep j hj (by simp [hj'.1,hj'.2.1])
    all_goals simp [h.bp,h.ram,placed]

end Kernel.Proofs.Direct.EntryRestore.Nic.Wait
