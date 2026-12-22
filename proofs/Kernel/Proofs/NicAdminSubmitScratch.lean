import Kernel.Proofs.NicAdminSubmitDecision
import Kernel.Proofs.NicAdminMark
import Kernel.Proofs.NicAdminPublish
import Kernel.Proofs.NicAdminSpill
import Kernel.Proofs.ShiftFamilyRegs

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s dst : Addr} {x y : View} {m : Ram} {h : Nat}

def scratch (s dst : Addr) (h : Nat) (m : Ram) : Ram :=
  memStore (memStore m (s-64) dst) (s-56) (bump h)

theorem scratchValues (hs : Slot s) (dst : Addr) (h : Nat) (m : Ram) :
    memLoad (scratch s dst h m) (s-64) 64 = dst ∧
      memLoad (scratch s dst h m) (s-56) 64 = bump h := by
  rcases hs with rfl | rfl | rfl <;> constructor <;> direct_readback [scratch]

theorem scratchFrame (hs : Slot s) (dst : Addr) (h : Nat) (m : Ram) :
    Frame (fun p => ¬ Window (s-64).toNat 16 p) m (scratch s dst h m) := by
  rcases hs with rfl | rfl | rfl <;> direct_frame [scratch]

theorem writeScratch (hs : Slot s) (ip : x.pc = 0x209e31) (bp : x.regs[5] = s-8)
    (ptr : x.regs[12] = dst) (tag : x.regs[2] = bump h) :
    GuardCert 2 x (fun y => y.pc = 0x209e39 ∧ y.regs = x.regs ∧
      y.ram = scratch s dst h x.ram) := by
  rcases hs with rfl | rfl | rfl
  all_goals
    apply GuardCert.atPc ip
    guard_step ip209e31 with [Form.store64,bp,ptr]
    · direct_guard [bp]
    guard_step ip209e35 with [Form.store64,bp,tag]
    · direct_guard [bp]
    exact .done ⟨rfl,rfl,rfl⟩

theorem acqOffset (ip : x.pc = 0x209e39) (tag : x.regs[2] = bump h) (hh : h < 13) :
    GuardCert 2 x (fun y => y.pc = 0x209e3e ∧ y.regs[0] = bump (h*64) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc ip
  guard_step ip209e39 with [tag]
  guard_step ip209e3b with [Form.shl32,PrepPci.shl32]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact shifted hh _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem acqOwnerAddress (hh : h < 13) :
    0x1601000#64 + bump (h*64) + 0x1003#64 = bump (slot h) + 3 := by
  have all : ∀ n : Fin 13, 0x1601000#64 + bump (n.val*64) + 0x1003#64 =
      bump (slot n.val) + 3 := by decide +kernel
  exact all ⟨h,hh⟩

theorem setOwnerAddress (ip : x.pc = 0x209e3e) (hh : h < 13)
    (off : x.regs[0] = bump (h*64)) (base : x.regs[1] = 0x1601000) :
    GuardCert 2 x (fun y => y.pc = 0x209e49 ∧ y.regs[12] = bump (slot h) + 3 ∧
      KeepsRegs [12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc ip
  guard_step ip209e3e with [off,base]
  guard_step ip209e42 with []
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simpa using acqOwnerAddress hh
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem startCount (ip : x.pc = 0x209e49) :
    GuardCert 2 x (fun y => y.pc = 0x209e50 ∧
      y.regs[14] = (x.regs[14].setWidth 32 - 1#32).setWidth 64 ∧
      KeepsRegs [14] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc ip
  guard_step ip209e49 with [Form.dec32X,Form.unary32X,Form.dec_bits]
  guard_step ip209e4c with [Form.nop]
  refine .done ⟨rfl,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

structure PreparedPoll (s dst : Addr) (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209e50
  owner : y.regs[12] = bump (slot h) + 3
  time : y.regs[13] = x.regs[0]
  left : y.regs[14] = (x.regs[14].setWidth 32 - 1#32).setWidth 64
  keep : KeepsRegs [0,1,2,12,13,14] x.regs y.regs
  ram : y.ram = scratch s dst h x.ram

theorem preparePoll (hs : Slot s) (hh : h < 13) (ip : x.pc = 0x209e1b)
    (bp : x.regs[5] = s-8) (ptr : x.regs[12] = dst) (tag : x.regs[13] = bump h)
    (nz : x.regs[14].setWidth 32 ≠ 0) :
    GuardCert 14 x (PreparedPoll s dst h x) := by
  refine (startTimer ip nz).bind (m := 8) fun u init => ?_
  refine (writeScratch (x := u) hs init.pc
    ((init.keep 5 (by decide) (by decide)).trans bp)
    ((init.keep 12 (by decide) (by decide)).trans ptr)
    (init.tag.trans tag)).bind (m := 6) ?_
  rintro v ⟨pc,regs,mem⟩
  refine (acqOffset (x := v) (h := h) pc (by rw [regs,init.tag,tag]) hh).bind (m := 4) ?_
  rintro z ⟨next,off,keep,ram⟩
  refine (setOwnerAddress next hh off ((keep 1 (by decide) (by decide)).trans
    (by rw [regs,init.cx]))).bind (m := 2) ?_
  rintro t ⟨dec,addr,pres,eq⟩
  refine (startCount dec).weaken ?_
  rintro y ⟨load,left,last,same⟩
  rw [regs] at keep
  have mid : KeepsRegs [0,1,2,12,13] x.regs t.regs :=
    (init.keep.mono (by simp)).trans ((keep.mono (by simp)).trans (pres.mono (by simp)))
  refine ⟨load,(last 12 (by decide) (by decide)).trans addr,?_,?_,
    (mid.mono (by simp)).trans (last.mono (by simp)),?_⟩
  · rw [last 13 (by decide) (by decide),pres 13 (by decide) (by decide),
      keep 13 (by decide) (by decide),init.time]
  · rw [left,mid 14 (by decide) (by decide)]
  · rw [same,eq,ram,mem,init.ram]

end Kernel.Proofs.Direct.NicAdmin.Submit

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Submit.preparePoll
end Kernel.Proofs.Direct.LoaderBoundary.Direction
