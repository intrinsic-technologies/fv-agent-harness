import Kernel.Proofs.RoleLoaderInvokeSites
import Kernel.Proofs.RoleLoaderEnter
import Kernel.Proofs.RoleLoaderPipeExit
import Kernel.Proofs.LoaderBoundaryDescriptor

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2081a2 : Site 0x2081a2 (PrepCert.Form.move32X 0x41 0xfe) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2081a7 : Site 0x2081a7 (PrepCert.Form.move32X 0x44 0xc2) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2081aa : Site 0x2081aa (PrepCert.Form.move32X 0x44 0xc9) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2081ad : Site 0x2081ad (PrepCert.Form.move32X 0x45 0xc8) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2081b5 : Site 0x2081b5 (PrepCert.Form.move32X 0x44 0xf0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2081c6 : Site 0x2081c6 (PrepCert.Form.move32X 0x44 0xfe) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2081c9 : Site 0x2081c9 (PrepCert.Form.move32X 0x44 0xe2) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure ImageRegs (w : InitialWorld) (r : Role) (y : View) : Prop where
  bp : y.regs[5] = 0x123ffc0
  namePtr : y.regs[3] = r.argv0
  slot : y.regs[14] = bump r.slot.val
  src : y.regs[15] = r.source
  len : y.regs[12] = bump (r.bytes w).size

structure InitCall (w : InitialWorld) (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x200de0
  sp : y.regs[4] = 0x123ff98
  ret : memLoad y.ram 0x123ff98 64 = 0x2081b5
  regs : ImageRegs w r y
  slot : y.regs[7] = bump r.slot.val
  uid : y.regs[6] = r.uid
  net : y.regs[2] = r.net
  fs : y.regs[1] = r.fs
  fork : y.regs[8] = r.fs
  words : SpillWords x r.next y.ram
  frame : Frame (fun p => ¬ Window 0x123ff98 56 p) x.ram y.ram

structure BootImageCall (w : InitialWorld) (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x2015e0
  sp : y.regs[4] = 0x123ff98
  bp : y.regs[5] = 0x123ffc0
  arg : y.regs[7] = proc r.slot
  src : y.regs[6] = r.source
  len : y.regs[2] = bump (r.bytes w).size
  namePtr : y.regs[1] = r.argv0
  ret : memLoad y.ram 0x123ff98 64 = 0x2081d4
  words : SpillWords x r.next y.ram
  image : Image w r y.ram

variable {r : Role} {x y z : View} {w : InitialWorld} {m : Ram}

theorem nested_frame (m : Ram) (ret : Addr) :
    Frame (fun p => ¬ Window 0x123ff98 8 p) m (memStore m 0x123ff98 ret) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp l u => hp ⟨l,u⟩

theorem SpillWords.nested (h : SpillWords x r.next m) (ret : Addr) :
    SpillWords x r.next (memStore m 0x123ff98 ret) := by
  refine h.frame ((nested_frame _ _).mono ?_)
  intro a ha
  unfold Window at ha ⊢
  omega

theorem Image.nested (h : Image w r m) (ret : Addr) :
    Image w r (memStore m 0x123ff98 ret) := by
  refine h.frame ((nested_frame _ _).mono ?_)
  intro a ha
  have := region_area r a ha
  unfold Area at this
  unfold Window
  omega

theorem AtDescriptor.nested (h : AtDescriptor r x y) :
    Frame (fun p => ¬ Window 0x123ff98 56 p) x.ram (memStore y.ram 0x123ff98 0x2081b5#64) := by
  refine (h.frame.mono ?_).trans ((nested_frame _ _).mono ?_)
  all_goals intro a ha; unfold Window at ha ⊢; omega

theorem InitCall.image (h : InitCall w r x y) (old : Image w r x.ram) :
    Image w r y.ram := by
  refine old.frame (h.frame.mono ?_)
  intro a ha
  have := region_area r a ha
  unfold Area at this
  unfold Window
  omega

theorem invoke_init (h : AtDescriptor r x y) (d : LoaderBoundary.Descriptor w r y z) :
    Cert 7 z (InitCall w r x) := by
  have rest := d.rest
  have sp := (rest 4 (by decide) (by decide) (by decide) (by decide)).trans h.sp
  have bp := (rest 5 (by decide) (by decide) (by decide) (by decide)).trans h.bp
  have namePtr := (rest 2 (by decide) (by decide) (by decide) (by decide)).trans h.namePtr
  have slot := (rest 7 (by decide) (by decide) (by decide) (by decide)).trans h.slot
  have uid := (rest 1 (by decide) (by decide) (by decide) (by decide)).trans h.uid
  have net := (rest 8 (by decide) (by decide) (by decide) (by decide)).trans h.net
  have fs := (rest 9 (by decide) (by decide) (by decide) (by decide)).trans h.fs
  have addr : z.regs[4]-8#64 = 0x123ff98#64 := by rw [sp]; decide
  apply Cert.atPc d.pc
  loader_name []
  reg_step ip2081a2 with [PrepCert.Form.move32X]
  loader_uid [uid]
  reg_step ip2081a7 with [PrepCert.Form.move32X]
  reg_step ip2081aa with [PrepCert.Form.move32X]
  reg_step ip2081ad with [PrepCert.Form.move32X]
  loader_init_call [addr]
  rw [addr,d.ram]
  apply Cert.done
  refine ⟨rfl,by simp,word64_at _ _ _,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,
    h.words.nested _,h.nested⟩
  · simpa using bp
  · simpa using namePtr
  · simpa [slot] using pipe_cast r.slot (by decide)
  · simpa using d.src
  · simpa [bump] using d.len
  · simpa using slot
  · simp; cases r <;> rfl
  · simp [net]; cases r <;> rfl
  · simp [fs]; cases r <;> rfl
  · simp [fs]; cases r <;> rfl

theorem begin_role (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (img : Image w r x.ram) : LoaderBoundary.Cert 31 x (InitCall w r x) := by
  refine (LoaderBoundary.Cert.ofDirect (role_entry r pc sp)).bind (k := 18) fun y h => ?_
  refine (LoaderBoundary.checkDescriptor r (h.image img) h.pc h.slot h.desc).bind
    (k := 7) fun _ d => ?_
  exact LoaderBoundary.Cert.ofDirect (invoke_init h d)

theorem proc_pointer (i : Fin 16) : bump (912*i.val) + 0x20d210#64 = proc i := by
  rw [BitVec.add_comm]
  change BitVec.ofNat 64 0x20d210 + BitVec.ofNat 64 (912*i.val) = _
  rw [← BitVec.ofNat_add]
  rfl

end Kernel.Proofs.Direct.RoleLoader
