import Kernel.Proofs.RoleLoaderValidateSites
import Kernel.Proofs.RoleLoaderInvoke
import Kernel.Proofs.ProcRecoveryValidateBoot
import X86Proofs.Refine.Lemma.Store

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.ElfLoader
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def descriptorRam (m : Ram) (pa size : Addr) :=
  let m := memStore m 0x123ff68 0#64
  let m := memStore m 0x123ff70 pa
  let m := memStore m 0x123ff78 size
  memStore m 0x123ff48 0x20160e#64

def validateRam (x : View) :=
  let m := memStore x.ram 0x123ff90 x.regs[5]
  let m := memStore m 0x123ff88 x.regs[14]
  let m := memStore m 0x123ff80 x.regs[3]
  descriptorRam m x.regs[6] x.regs[2]

structure ValidateCall (r : Role) (x y : View) : Prop where
  caller : ProcRecovery.Validate.Caller 0x123feb0 0x20160e 0x123ff68 0x123ff50 y
  bp : y.regs[5] = 0x123ff90
  bx : y.regs[3] = proc r.slot
  namePtr : y.regs[14] = r.argv0
  mem : y.ram = validateRam x

variable {w : InitialWorld} {r : Role} {x y a : View} {m : Ram}

theorem validate_call (h : BootImageCall w r a x) : Cert 13 x (ValidateCall r x) := by
  have sp : x.regs[4] = 0x123ff98#64 := h.sp
  apply Cert.atPc h.pc
  loader_image_push [sp]
  loader_image_src [sp]
  apply Cert.done
  refine ⟨ProcRecovery.Validate.Caller.boot rfl (by simp) ?_ (by simp) (by simp),
    by simp,?_,?_,?_⟩
  · exact word64_at _ _ _
  · simpa using h.arg
  · simpa using h.namePtr
  · simp [validateRam,descriptorRam]

theorem descriptor_kind (m : Ram) (pa size : Addr) :
    elfSrcKind (descriptorRam m pa size) 0x123ff68 = 0 := by
  unfold elfSrcKind descriptorRam
  iterate 3 rw [read_past _ _ _ _ _ (by decide)]
  rw [X86Proofs.Refine.memLoad_memStore_within _ _ 32 0 (BitVec.add_zero _).symm
    (by decide) (by decide) (by decide)]
  rfl

theorem descriptor_pa (m : Ram) (pa size : Addr) :
    elfSrcPa (descriptorRam m pa size) 0x123ff68 = pa := by
  change memLoad (descriptorRam m pa size) 0x123ff70 64 = _
  unfold descriptorRam
  rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),word64_at]

theorem descriptor_size (m : Ram) (pa size : Addr) :
    elfSrcSize (descriptorRam m pa size) 0x123ff68 = size := by
  change memLoad (descriptorRam m pa size) 0x123ff78 64 = _
  unfold descriptorRam
  rw [read_past _ _ _ _ _ (by decide),word64_at]

theorem ValidateCall.frame (c : ValidateCall r x y) :
    Frame (fun p => ¬ Window 0x123ff48 80 p) x.ram y.ram := by
  rw [c.mem]
  unfold validateRam descriptorRam
  iterate 7
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 =>
      intro p hp lo hi
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window at hp
      omega
  exact Frame.refl _

theorem ValidateCall.source (c : ValidateCall r x y) (h : BootImageCall w r a x) :
    ProcRecovery.Source.Module w r 0x123ff68 y.ram := by
  refine ⟨h.image.frame (c.frame.mono ?_),?_,?_,?_⟩
  · intro p hp
    have := region_area r p hp
    unfold Area at this
    unfold Window
    omega
  · rw [c.mem,validateRam]; exact descriptor_kind _ _ _
  · rw [c.mem,validateRam,descriptor_pa,h.src]
  · rw [c.mem,validateRam,descriptor_size,h.len]
    exact addr_nat (by have := h.image.elf.2.1; omega)

theorem ValidateCall.returnPc (c : ValidateCall r x y) (h : BootImageCall w r a x) :
    memLoad y.ram 0x123ff98 64 = 0x2081d4 := by
  refine (c.frame.load ?_).trans h.ret
  simp [Inside,Window]; intros; omega

theorem ValidateCall.words (c : ValidateCall r x y) (h : BootImageCall w r a x) :
    SpillWords a r.next y.ram := by
  refine h.words.frame (c.frame.mono ?_)
  intro p hp
  unfold Window at hp ⊢
  omega

end Kernel.Proofs.Direct.RoleLoader
