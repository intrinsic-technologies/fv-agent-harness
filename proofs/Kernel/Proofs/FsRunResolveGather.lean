import Kernel.Proofs.FsRunResolveProbe
import Kernel.Proofs.SlotEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s : Addr} {cur : BitVec 32} {k t : Nat} {m : Ram} {b : BitVec 8}

theorem copy_letter (h : Probe x s cur k t m b 0x204008 y)
    (name : NameBuf x.regs[9]) (fit : t < 60) (hi : k+1 < 256) :
    Cert 5 y (fun z => z.pc = 0x203ff0 ∧ Collecting x s cur (k+1) (t+1) z ∧
      z.ram = memStore m (x.regs[9]+bump t) b) := by
  apply Cert.atPc h.pc
  slot_step ip204008 with [h.pos,bump_next]
  slot_step ip20400b with [h.name,h.count,h.dl,h.ram]
  · exact name.area.sub t 1 (by omega)
  slot_step ip20400e with [h.count,bump_next]
  slot_step ip204011 with [bump_next]
  refine Cert.jcc ip204018 0x203ff0 0x20401a (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact (bump_branch (limit := 256) (k+1) (by omega) (by decide) _ _).trans
      (ite_eq_right (Nat.ne_of_lt hi))
  all_goals simp [h.sp,h.bp,h.buf,h.name,h.curReg,h.ino,h.dir]

theorem end_name (h : Probe x s cur k t m b 0x204030 y)
    (name : NameBuf x.regs[9]) (fit : t ≤ 60) :
    Cert 3 y (fun z => z.pc = 0x204038 ∧ Cursor x s cur k z ∧
      z.ram = memStore m (x.regs[9]+bump t) 0#8) := by
  have low := SlotInit.move_low (k := t) (by omega)
  apply Cert.atPc h.pc
  slot_step ip204030 with [h.count,low]
  slot_step ip204032 with [low]
  slot_step ip204034 with [Form.legacyStoreImm8,h.name,h.ram]
  · exact name.area.sub t 1 (by omega)
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [h.sp,h.bp,h.buf,h.name,h.curReg,h.pos,h.ino,h.dir]

structure Gather (x y : View) (s : Addr) (cur : BitVec 32) (k t : Nat) (z : View) : Prop
    extends Collecting x s cur (k+t) t z where
  pc : z.pc = 0x203ff0
  ram : z.ram = assemble y.ram x.regs[2] x.regs[9] k t

theorem Gather.byte (h : Gather x y s cur k t z) (buf : Buffer x.regs[2])
    (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61)
    (fit : t ≤ 60) (lim : k+t < 256) :
    memLoad z.ram (x.regs[2]+bump (k+t)) 8 = memLoad y.ram (x.regs[2]+bump (k+t)) 8 := by
  rw [h.ram]
  refine path_load buf ((assemble_frame y.ram x.regs[2] k name fit).mono ?_) lim
  intro p hp
  unfold Window at hp ⊢
  unfold Separate at sep
  omega

theorem gather (pc : y.pc = 0x203fe2) (h : Cursor x s cur k y)
    (buf : Buffer x.regs[2]) (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61)
    {n : Nat} (c : Component y.ram x.regs[2] k n) (len : t ≤ n) (fit : t ≤ 60) :
    Cert (4+12*t) y (Gather x y s cur k t) := by
  induction t with
  | zero =>
    refine (collect pc h).weaken ?_
    rintro z ⟨ip,regs,ram⟩
    exact ⟨regs,ip,ram⟩
  | succ t ih =>
    have bound := c.small
    rw [show 4+12*(t+1) = (4+12*t)+(7+5) by omega]
    refine (ih (by omega) (by omega)).bind fun _ a => ?_
    have val := a.byte buf name sep (by omega) (by omega)
    have test := probe_letter a.pc a.toCollecting buf (by omega) (by omega) val (c.bytes t len)
    rw [ite_eq_right (by omega : t ≠ 60)] at test
    refine test.bind fun _ p => ?_
    refine (copy_letter p name fit (by omega)).weaken ?_
    rintro u ⟨ip,regs,ram⟩
    exact ⟨regs,ip,by rw [ram,a.ram,assemble]⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
