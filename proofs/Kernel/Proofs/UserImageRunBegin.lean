import Kernel.Proofs.UserImageRunTables
import Kernel.Proofs.UserImageRunNext
import Kernel.Proofs.PrepCertExtra

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem ip20bc4c : Site 0x20bc4c (PrepCert.Form.xor32X 0x45 0xff) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20bd32 : Site 0x20bd32 (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def savedSmall (s d : Fin 16) (x : View) : Ram :=
  memStore (pointers s d (stored x)) 0x123fe78 (c6iMetalLayout.slotBase d)

structure Begin (s d : Fin 16) (x y : View) : Prop extends SmallRegs s d 0 y where
  pc : y.pc = 0x20bc73
  mem : y.ram = savedSmall s d x

variable {s d : Fin 16} {x y : View}

theorem Tables.beginLoop (t : Tables s d x y) : Cert 3 y (Begin s d x) := by
  apply Cert.atPc t.pc
  reg_step ip20bc4c with [PrepCert.Form.xor32X]
  image_dst_save [t.bp]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [t.sp,t.bp,t.base,t.src,t.dst,t.limit,t.mem,savedSmall,small,bump]

theorem savedSmall_frame (s d : Fin 16) (x : View) :
    Frame (fun p => ¬Window 0x123fe70 72 p) x.ram (savedSmall s d x) := by
  direct_frame [savedSmall,pointers,stored]

end Kernel.Proofs.Direct.UserImage
