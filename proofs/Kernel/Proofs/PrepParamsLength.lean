import Kernel.Proofs.PrepParamsLengthCycle
import Kernel.Proofs.PrepRamGuards
import Kernel.Proofs.PrepCert

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}

theorem length_entry (h : Entry w l e x) :
    PrepCert.Cert w l 9 x (LengthLoop l x 0) := by
  have bank : Bank (memStore x.ram 0x123fee8 (0x20a94a#64)) :=
    LoaderSpan.backed_store h.bank _ _
  apply PrepCert.Cert.atPc h.pc
  prep_step ip20a93d
  prep_step ip20a942 with [h.cmd]
  prep_call ip20a945 to 0x206ff0 return 0x20a94a
  · rw [h.sp]
    exact PrepRam.stack_store h.bank (by decide) (by decide)
  · rw [h.sp]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip206ff0 with [h.sp,h.bp]
  · exact PrepRam.stack_store bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip206ff1
  prep_step ip206ff4
  prep_step ip206ff6
  prep_jcc ip206ff9 to 0x207011 else 0x206ffb
  have test (af : Bool) : condHolds 4#4 (testSpec af 256#64 256#64) = false :=
    (test_je af 256#64).trans (by decide)
  simp only [test,Bool.false_eq_true,ite_false]
  prep_step ip206ffb
  apply PrepCert.Cert.done
  refine ⟨rfl,by simp [bump],by simp,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  obtain ⟨na,ns,nb,n6,n7⟩ := keep
  simp [Ne.symm na,Ne.symm ns,Ne.symm nb,Ne.symm n6,Ne.symm n7]

theorem length_exit (h : Entry w l e x) (s : LengthLoop l x l.command.size y) :
    PrepCert.Cert w l 6 y (Measured l x) := by
  obtain ⟨wr,bp,ret⟩ := length_slots x.ram
  rw [← s.mem] at wr bp ret
  have bank := wr.backed h.bank
  refine LengthLoop.check h s (Nat.le_refl _) true (h.at_end s) ?_
  intro flags
  have saved : memLoad y.ram 0x123fee0#64 64 = 0x123fff0#64 := bp.read
  prep_step ip207011 with [s.sp,saved]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  refine PrepCert.Cert.retTo ip207012 0x20a94a (by unfold inText; decide) rfl ?_ ?_ ?_
  · prep_regs []
    exact PrepRam.stack_read bank (by decide) (by decide)
  · prep_regs []
    exact ret.read
  prep_step ip20a94a
  prep_step ip20a94d
  exact .done (LengthLoop.returned h s _ _)

def lengthCost (l : Loader) := 9 + (5 * l.command.size + 6)

theorem kstrnlen (h : Entry w l e x) :
    PrepCert.Cert w l (lengthCost l) x (Measured l x) := by
  refine (length_entry h).bind (k := 5 * l.command.size + 6) ?_
  intro y start
  have scan := PrepCert.Cert.iterate (limit := l.command.size) (cost := 5)
    (LengthLoop l x) (fun lt s => LengthLoop.cycle h s lt)
    l.command.size (Nat.zero_add _) start
  exact scan.bind fun _ s => length_exit h s

end Kernel.Proofs.Direct.PrepParams
