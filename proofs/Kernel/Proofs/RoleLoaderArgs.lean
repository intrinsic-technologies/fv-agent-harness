import Kernel.Proofs.RoleLoaderArgSites
import Kernel.Proofs.RoleLoaderLength
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip201622 : Site 0x201622 (Form.legacyStoreImm32 (.rip 0xf4e4) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20162c : Site 0x20162c (Form.legacyStoreImm32 (.rip 0xf4de) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

def emptyArgs (m : Ram) :=
  let m := memStore m 0x210b18 0#64
  let m := memStore m 0x210b10 0#32
  memStore m 0x210b14 0#32

structure EmptyArgs (m : Ram) : Prop where
  argc : memLoad m 0x210b10 32 = 0
  envc : memLoad m 0x210b14 32 = 0
  len : memLoad m 0x210b18 64 = 0

def ArgKeep (p : Addr) := ¬ Window 0x210b10 16 p ∧ ¬ Window 0x123ff40 16 p

structure NameCall (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x206ff0
  sp : y.regs[4] = 0x123ff48
  bp : y.regs[5] = x.regs[5]
  bx : y.regs[3] = x.regs[3]
  di : y.regs[7] = r.argv0
  si : y.regs[6] = 63
  r14 : y.regs[14] = r.argv0
  mem : y.ram = memStore (emptyArgs x.ram) 0x123ff48 0x201643#64

structure ArgReady (r : Role) (x z : View) : Prop where
  pc : z.pc = 0x201643
  size : z.regs[0] = bump r.nameSize
  sp : z.regs[4] = 0x123ff50
  bp : z.regs[5] = x.regs[5]
  bx : z.regs[3] = x.regs[3]
  r14 : z.regs[14] = r.argv0
  empty : EmptyArgs z.ram
  frame : Frame ArgKeep x.ram z.ram

variable {r : Role} {x y z : View} {m n : Ram}

theorem clear_args (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0) :
    Cert 5 x (fun y => y.pc = 0x201636 ∧ y.regs = x.regs ∧ y.ram = emptyArgs x.ram) := by
  apply Cert.atPc pc
  loader_validate_ok [ok]
  loader_zero_length []
  reg_step ip201622 with [Form.legacyStoreImm32]
  · direct_bounds
  reg_step ip20162c with [Form.legacyStoreImm32]
  · direct_bounds
  exact .done ⟨rfl,rfl,rfl⟩

theorem name_call (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (namePtr : x.regs[14] = r.argv0) :
    Cert 8 x (NameCall r x) := by
  refine (clear_args pc ok).bind (m := 3) fun y h => ?_
  obtain ⟨ip,regs,mem⟩ := h
  have push : y.regs[4] - 8#64 = 0x123ff48#64 := by rw [regs,sp]; decide
  apply Cert.atPc ip
  loader_str_call [push]
  rw [push,mem]
  apply Cert.done
  exact ⟨rfl,by simp,by simp [regs],by simp [regs],by simp [regs,namePtr],
    by simp,by simp [regs,namePtr],rfl⟩

theorem emptyArgs_ok (m : Ram) : EmptyArgs (emptyArgs m) := by
  constructor <;> unfold emptyArgs <;> simp (disch := decide) only [read_back,read_past] <;> rfl

theorem EmptyArgs.frame (h : EmptyArgs m) (f : Frame (Window 0x210b10 16) m n) :
    EmptyArgs n := by
  refine ⟨(f.load ?_).trans h.argc,(f.load ?_).trans h.envc,(f.load ?_).trans h.len⟩
  all_goals simp [Inside,Window]; intros; omega

theorem emptyArgs_frame (m : Ram) : Frame ArgKeep m (emptyArgs m) := by
  unfold emptyArgs
  iterate 3
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 =>
      intro p hp lo hi
      have := hp.1
      unfold Window at this
      simp only [BitVec.reduceToNat] at lo hi
      omega
  exact Frame.refl _

theorem NameCall.done (call : NameCall r x y) (h : Measured r y z) : ArgReady r x z := by
  have saves : Frame (fun p => ¬ Window 0x123ff40 16 p) (emptyArgs x.ram) z.ram := by
    refine Frame.trans (m' := y.ram) ?_ (h.frame.mono ?_)
    · rw [call.mem]
      refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
      intro p hp lo hi
      unfold Window at hp
      simp only [BitVec.reduceToNat] at lo hi
      omega
    · intro p hp; unfold Window at hp ⊢; omega
  refine ⟨h.pc,h.size,h.sp,h.bp.trans call.bp,h.bx.trans call.bx,h.r14.trans call.r14,
    (emptyArgs_ok _).frame (saves.mono ?_),(emptyArgs_frame _).trans (saves.mono fun _ hp => hp.2)⟩
  intro p hp
  unfold Window at hp ⊢
  omega

theorem measure_args (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (namePtr : x.regs[14] = r.argv0) :
    Cert (8+nameCost r) x (ArgReady r x) := by
  refine (name_call pc ok sp namePtr).bind fun y c => ?_
  have ret : memLoad y.ram 0x123ff48 64 = 0x201643 := by rw [c.mem,word64_at]; rfl
  exact (kstrnlen c.pc c.sp c.di c.si ret).weaken fun _ h => c.done h

end Kernel.Proofs.Direct.RoleLoader
