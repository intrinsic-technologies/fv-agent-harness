import Kernel.Proofs.FsRunResolveGather

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Parsed (x y : View) (s : Addr) (cur : BitVec 32) (k n : Nat) (z : View) : Prop
    extends Cursor x s cur (k+n) z where
  pc : z.pc = 0x204038
  ram : z.ram = terminate y.ram x.regs[2] x.regs[9] k n

def parseCost (m : Ram) (a : Addr) (k n : Nat) : Nat :=
  (4+12*n) + ((if memLoad m (a+bump (k+n)) 8 = 0 then 3 else 5) + 3)

variable {x y z : View} {s : Addr} {cur : BitVec 32} {k n : Nat}

theorem parse (pc : y.pc = 0x203fe2) (h : Cursor x s cur k y)
    (buf : Buffer x.regs[2]) (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61)
    (c : Component y.ram x.regs[2] k n) (fit : n ≤ 60) :
    Cert (parseCost y.ram x.regs[2] k n) y (Parsed x y s cur k n) := by
  unfold parseCost
  refine (gather pc h buf name sep c (Nat.le_refl n) fit).bind fun _ a => ?_
  have byte := a.byte buf name sep fit c.small
  refine (probe_stop a.pc a.toCollecting buf c.small byte c.endByte).bind fun _ p => ?_
  refine (end_name p name fit).weaken ?_
  rintro u ⟨ip,regs,ram⟩
  exact ⟨regs,ip,by rw [ram,a.ram,terminate]⟩

theorem overlong (pc : y.pc = 0x203fe2) (h : Cursor x s cur k y)
    (buf : Buffer x.regs[2]) (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61)
    (c : Component y.ram x.regs[2] k n) (long : 60 < n) :
    Cert (4+12*60+7) y (fun z => z.pc = 0x203f80 ∧ z.regs[4] = s+80 ∧
      z.ram = assemble y.ram x.regs[2] x.regs[9] k 60) := by
  have lim := c.small
  refine (gather pc h buf name sep c (Nat.le_of_lt long) (Nat.le_refl 60)).bind fun _ a => ?_
  have val := a.byte buf name sep (Nat.le_refl 60) (by omega)
  refine (probe_letter a.pc a.toCollecting buf (by omega) (Nat.le_refl 60) val
    (c.bytes 60 long)).weaken fun _ p => ?_
  exact ⟨p.pc.trans (ite_eq_left rfl),p.sp,p.ram.trans a.ram⟩

theorem Parsed.frame (h : Parsed x y s cur k n z) (name : NameBuf x.regs[9]) (fit : n ≤ 60) :
    Frame (fun p => ¬ Window x.regs[9].toNat 61 p) y.ram z.ram := by
  rw [h.ram]
  exact terminate_frame _ _ _ name fit

theorem Parsed.path (h : Parsed x y s cur k n z) (name : NameBuf x.regs[9])
    (sep : Separate x.regs[2] 256 x.regs[9] 61) (fit : n ≤ 60) :
    Frame (Window x.regs[2].toNat 256) y.ram z.ram := by
  apply (h.frame name fit).mono
  intro p hp
  unfold Separate at sep
  unfold Window at hp ⊢
  omega

theorem Parsed.nameBytes (h : Parsed x y s cur k n z) (name : NameBuf x.regs[9])
    (fit : n ≤ 60) :
    memLoad z.ram (x.regs[9]+bump n) 8 = 0 ∧
      ∀ i, i < n → memLoad z.ram (x.regs[9]+bump i) 8 =
        memLoad y.ram (x.regs[2]+bump (k+i)) 8 := by
  rw [h.ram]
  exact ⟨terminate_zero _ _ _ _ _,fun _ hi => terminate_byte _ _ _ name fit hi⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
