import Kernel.Proofs.UserImageRunSubpage
import Kernel.Proofs.UserImageRunTest

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {s d : Fin 16} {x y : View} {i : Nat}

theorem SmallRegs.call (r : SmallRegs s d i x) (hi : i < 16384)
    (pc : x.pc = 0x20bc86) (word : x.regs[6] = small s i ||| 0x67#64) :
    Cert 4 x (Invoked 0x20bc9b (small d i) (small s i) x) := by
  apply Cert.atPc pc
  image_small_mask [word]
  reg_step ip20bc90 with [UserMap.and64,UserMap.and_value,word,mask_small s hi]
  image_small_call [r.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · simp [r.base]
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [r.sp]

theorem SmallRegs.returned (r : SmallRegs s d i x)
    (post : Returned 0x20bc9b (small d i) (small s i) x y) : SmallRegs s d i y :=
  ⟨post.sp,(post.regs 5 (by decide) (by decide)).trans r.bp,
    (post.regs 3 (by decide) (by decide)).trans r.base,
    (post.regs 12 (by decide) (by decide)).trans r.src,
    (post.regs 13 (by decide) (by decide)).trans r.dst,
    (post.regs 14 (by decide) (by decide)).trans r.limit,
    (post.regs 15 (by decide) (by decide)).trans r.index⟩

def publishSmall (m : Ram) (d : Fin 16) (i : Nat) : Ram :=
  memStore m (flat d 3 i) (small d i ||| 0x67)

theorem SmallRegs.publish (r : SmallRegs s d i x) (hi : i < 16384) (pc : x.pc = 0x20bc9b) :
    Cert 4 x (fun y => y.pc = 0x20bc60 ∧ SmallRegs s d i y ∧
      y.ram = publishSmall x.ram d i) := by
  have dest := flat_valid d (.inl rfl) hi
  unfold flat at dest
  apply Cert.atPc pc
  image_small_store [r.dst,r.index,r.base,scaled]
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [r.dst,r.index,r.base,r.sp,r.bp,r.src,r.limit,scaled,publishSmall,flat]

theorem SmallRegs.copy (r : SmallRegs s d i x) (hi : i < 16384)
    (pc : x.pc = 0x20bc86) (word : x.regs[6] = small s i ||| 0x67#64)
    (ne : s ≠ d) (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    Track (fun _ => False) (journal d) 2585 x (fun y =>
      y.pc = 0x20bc60 ∧ SmallRegs s d i y ∧ ∃ m,
        Transfer (small d i) (small s i) 4096 x.ram m ∧ y.ram = publishSmall m d i) := by
  refine (Track.ofDirect (r.call hi pc word)).bind (k := 2581) fun _ invoked => ?_
  refine (invoked.copy (by decide) (small_slice s hi) (small_slice d hi) ne parent child).bind
    (k := 4) fun y ret => ?_
  exact Track.ofDirect (((r.returned ret).publish hi ret.pc).weaken fun _ post =>
    ⟨post.1,post.2.1,y.ram,ret.transfer,post.2.2⟩)

end Kernel.Proofs.Direct.UserImage
