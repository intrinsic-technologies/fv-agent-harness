import Kernel.Proofs.PrepMemoryHostBase
import Kernel.Proofs.PrepCopyCalls

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r : Ram}

structure HostStack (w : InitialWorld) (l : Loader) (m : Ram) : Prop where
  key : KeySaved w m
  ptr : memLoad m 0x123ffa8 64 = source l 2

theorem HostStack.frame (h : HostStack w l m) (fr : Frame topFrame m r) : HostStack w l r :=
  ⟨h.key.frame fr,(top_load fr (by decide) (by decide)).trans h.ptr⟩

theorem Files.ptr_spill (h : Files w l e r x) (key : KeySaved w x.ram)
    (sp : y.regs[4] = 0x123fef0) (regs : KeepsRegs [0,1,2,4,6,7,12,13] x.regs y.regs)
    (ram : y.ram = memStore x.ram 0x123ffa8 (source l 2)) :
    Files w l e r y ∧ HostStack w l y.ram := by
  refine ⟨h.spill sp regs _ ram (by decide) (by decide),?_,?_⟩
  · rw [KeySaved,ram,read_past _ _ _ _ _ (by unfold Separate; decide)]
    exact key
  · rw [ram,word64_at]

theorem host_source (ne : (w.payload 3).size ≠ 0)
    (ip : x.pc = 0x20abed) (ptr : x.regs[12] = 0xffff800100000000)
    (h : Files w l e m x) (key : KeySaved w x.ram) :
    PrepCert.Cert w l 2 x (fun y => y.pc = 0x20abf7 ∧ y.regs[12] = 0xffff800100000000 ∧
      y.regs[6] = source l 2 ∧ Files w l e m y ∧ HostStack w l y.ram) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20abed with [h.bp]
  · exact PrepRam.stack_read h.bank (by decide) (by decide)
  prep_step ip20abf3 with [h.bp]
  · exact PrepRam.stack_store h.bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  refine .done ⟨rfl,?_,?_,h.ptr_spill key ?_ ?_ ?_⟩
  · simpa using ptr
  · simpa using h.slots.host ne
  · simpa using h.sp
  · intro j hj keep
    have n6 : j ≠ 6 := by simp at keep; exact keep.2.2.2.2.1
    simp [Ne.symm n6]
  · simpa using congrArg (fun v : Addr => memStore x.ram 0x123ffa8 v) (h.slots.host ne)

theorem host_args (hw : valid w) (back : HighBank m)
    (src : LoaderSpan.Module l w m 2 (source l 2) (w.payload 3))
    (ip : x.pc = 0x20abf7) (ptr : x.regs[12] = 0xffff800100000000)
    (arg : x.regs[6] = source l 2) (h : Files w l e m x) (stack : HostStack w l x.ram) :
    PrepCert.Cert w l 3 x (fun y =>
      PrepCopy.CallInput 0x20ac01 0xffff800100000000 0x100000000 (source l 2) (w.payload 3).size y ∧
      y.regs[12] = 0xffff800100000000 ∧ y.regs[13] = bump (w.payload 3).size ∧
      Files w l e m y ∧ HostStack w l y.ram) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20abf7
  prep_step ip20abfa with [h.bp]
  · exact PrepRam.stack_read h.bank (by decide) (by decide)
  prep_step ip20abfe
  refine .done ⟨PrepCopy.CallInput.of_banks h.bank (h.high back) (.of_module src)
    (PrepCopy.host_target hw src).1 rfl ?_ ?_ ?_ ?_,?_,?_,
    ⟨?_,?_,?_,?_,?_,h.slots,h.image,h.bank⟩,stack⟩
  · simpa using h.sp
  · simpa using ptr
  · simpa using arg
  · simpa [KeySaved] using stack.key
  · simpa using ptr
  · simpa [KeySaved] using stack.key
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

theorem neg_low (a : BitVec 32) : (negSpec a).1 = -a := rfl
theorem and_low (af : Bool) (a b : BitVec 32) : (andSpec af a b).1 = a &&& b := rfl

theorem pad_args (ip : x.pc = 0x20ac06) (ptr : x.regs[12] = 0xffff800100000000)
    (len : x.regs[13] = bump (w.payload 3).size) (h : Files w l e r x)
    (stack : HostStack w l x.ram) (high : HighBank x.ram) :
    PrepCert.Cert w l 6 x (fun y =>
      ClearArgs 0x20ac19 (0xffff800100000000 + bump (w.payload 3).size)
        (keyPad (w.payload 3).size) y ∧ y.regs[13] = bump (w.payload 3).size ∧
      Files w l e r y ∧ HostStack w l y.ram ∧ HighBank y.ram) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20ac06 with [ptr,len]
  prep_step ip20ac09 with [len]
  prep_step ip20ac0c with [neg32,neg_low]
  prep_step ip20ac0e with [andImm32,and_low]
  prep_step ip20ac14
  prep_step ip20ac17
  refine .done ⟨⟨rfl,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_,h.slots,h.image,h.bank⟩,stack,high⟩
  · simpa using h.sp
  · simp
  · simp
  · simpa [bump] using PrepRam.pad_register (w.payload 3).size
  · simpa using len
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

theorem scrub_key_args (ip : x.pc = 0x20ac1e) (len : x.regs[13] = bump (w.payload 3).size)
    (h : Files w l e r x) (stack : HostStack w l x.ram) :
    PrepCert.Cert w l 3 x (fun y =>
      ClearArgs 0x20ac27 (source l 2) (w.payload 3).size y ∧
      Files w l e r y ∧ KeySaved w y.ram) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20ac1e with [h.bp]
  · exact PrepRam.stack_read h.bank (by decide) (by decide)
  prep_step ip20ac22
  prep_step ip20ac24
  refine .done ⟨⟨rfl,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,h.slots,h.image,h.bank⟩,stack.key⟩
  · simpa using h.sp
  · simpa using stack.ptr
  · simp
  · simpa using len
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

end Kernel.Proofs.Direct.PrepMemory
