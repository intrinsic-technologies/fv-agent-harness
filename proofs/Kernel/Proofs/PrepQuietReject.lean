import Kernel.Proofs.PrepQuietUnwind

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {x y : View} {m : Ram} {w : InitialWorld} {l : Loader}

theorem setup (ip : x.pc = 0x20ae4e) (sp : x.regs[4] = 0x123fef0) :
    PrepCert.Cert w l 3 x (Args x.ram) := by
  have next : x.pc+5 = 0x20ae53 := by rw [ip] <;> decide
  have last : x.pc+5+5 = 0x20ae58 := by rw [next] <;> decide
  refine .issue ip20ae4e ip trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText (x.pc+5)
    rw [next]
    unfold inText
    decide
  refine .issue ip20ae53 next trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText (x.pc+5+5)
    rw [last]
    unfold inText
    decide
  refine .issue ip20ae58 last trivial fun a => ⟨?_,trivial,.done (prepare ip sp a)⟩
  change inText (x.pc+5+5+2)
  rw [last]
  unfold inText
  decide

theorem Args.call (h : Args m x) (bank : Bank m) :
    PrepCert.Cert w l 1 x (fun z => ∃ b, z = called x b) := by
  have dst : x.pc+5+(0xffffc091#32).signExtend 64 = 0x206ef0 := by
    rw [h.ip] <;> decide +kernel
  refine .issue ip20ae5a h.ip ⟨h.push bank,?_⟩ fun b => ⟨?_,h.permit,.done ⟨b,rfl⟩⟩
  · change (x.pc+5+(0xffffc091#32).signExtend 64).toNat < 2^30
    rw [dst]
    decide
  · change inText (x.pc+5+(0xffffc091#32).signExtend 64)
    rw [dst]
    unfold inText
    decide

theorem return_error (ip : x.pc = 0x20ae5f) (sp : x.regs[4] = 0x123fef0) :
    PrepCert.Cert w l 2 x (Cursor x.ram 0xffffffffffffffff 0x20aad8 0x123fef0) := by
  refine PrepCert.Cert.jmpNear ip20ae5f 0x20aad1 (by decide +kernel)
    (by unfold inText; decide) ip ?_
  refine .issue ip20aad1 rfl trivial fun a =>
    ⟨?_,trivial,.done (sentinel (x := {x with pc := 0x20aad1}) rfl sp a)⟩
  change inText 0x20aad8
  unfold inText
  decide

structure Halted (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x2074a0
  frame : Frame retained m x.ram
  zero : LoaderSpan.Zeroed x.ram bootScratch

theorem after_cleanup (h : Args m x) (bank : Bank m)
    (fetch : memLoad m 0x123fff8 64 = 0x20034b) (a : Sample)
    (done : Clear.Post 0x123fee0 0x20ae5f 0x800000 0x800000 0x4000 (called x a) y) :
    PrepCert.Cert w l 12 y (Halted m) := by
  obtain ⟨fr,zero⟩ := h.cleanup a done
  have stack : y.regs[4] = 0x123fef0 := done.sp
  have low := h.backed bank a done
  have ret := cleanup_return fr fetch
  apply (return_error done.pc stack).bind (k := 10)
  intro z unw
  apply (failure low ret unw).weaken
  intro u post
  refine ⟨post.ip,?_,?_⟩
  · rw [post.ram]
    exact fr
  · rw [post.ram]
    exact zero

end Kernel.Proofs.Direct.PrepQuiet
