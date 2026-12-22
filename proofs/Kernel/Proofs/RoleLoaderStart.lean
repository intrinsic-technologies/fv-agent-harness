import Kernel.Proofs.RoleLoaderInit
import Kernel.Proofs.RoleLoaderValidate

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def BeforeValidate (r : Role) (p : Addr) :=
  ¬ Window (proc r.slot).toNat 912 p ∧ ¬ Window 0x123ff48 136 p ∧ ¬ Window 0x20d1f4 4 p

def ValidateKeep (r : Role) (p : Addr) :=
  BeforeValidate r p ∧ ¬ Window 0x222b00 4 p

structure Validating (w : InitialWorld) (r : Role) (x y : View) : Prop where
  caller : ProcRecovery.Validate.Caller 0x123feb0 0x20160e 0x123ff68 0x123ff50 y
  module : ProcRecovery.Source.Module w r 0x123ff68 y.ram
  bp : y.regs[5] = 0x123ff90
  bx : y.regs[3] = proc r.slot
  namePtr : y.regs[14] = r.argv0
  ret : memLoad y.ram 0x123ff98 64 = 0x2081d4
  words : SpillWords x r.next y.ram
  root : memLoad y.ram (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot
  loading : Registry.Loading (r.slot.val+1) y.ram
  refs : ∃ m, Frame (BeforeValidate r) x.ram m ∧ Frame (BeforeValidate r) (rootRef m) y.ram

variable {w : InitialWorld} {r : Role} {x y t u v : View}

theorem InitCall.inputs [Kernel.Proofs.NetworkConfig] (call : InitCall w r x t)
    (layout : UserMap.LayoutWords x.ram) (code : Immutable x.ram)
    (loading : Registry.Loading r.slot.val x.ram) :
    UserMap.LayoutWords t.ram ∧ Immutable t.ram ∧ Registry.Loading r.slot.val t.ram := by
  refine ⟨layout.frame (call.frame.mono ?_),code.frame (call.frame.mono ?_),
    loading.frame (call.frame.mono ?_)⟩
  · intro p hp; unfold UserMap.layoutArea Window at hp; unfold Window; omega
  · intro p hp; unfold imm inRO inText at hp; unfold Window; omega
  · intro p hp; have := Registry.loading_bounds hp; unfold Window; omega

theorem Initialized.invoke (init : Initialized w r t u) (call : InitCall w r x t)
    (old : Image w r x.ram) : Cert 7 u (fun v => BootImageCall w r x v ∧
      Frame (fun p => ¬ Window 0x123ff98 8 p) u.ram v.ram) := by
  have img := init.image (call.image old)
  have words := init.words call
  have h := init.regs
  have addr : u.regs[4]-8#64 = 0x123ff98#64 := by rw [init.sp]; decide
  have small := img.elf.2.1
  have count : ((bump (r.bytes w).size).setWidth 32).setWidth 64 = bump (r.bytes w).size := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  apply Cert.atPc init.pc
  reg_step ip2081b5 with [PrepCert.Form.move32X]
  loader_proc_ptr [h.slot,pipe_stride,proc_pointer]
  reg_step ip2081c6 with [PrepCert.Form.move32X]
  reg_step ip2081c9 with [PrepCert.Form.move32X]
  loader_image_call [addr]
  rw [addr]
  apply Cert.done
  refine ⟨⟨rfl,by simp,?_,?_,?_,?_,?_,word64_at _ _ _,words.nested _,img.nested _⟩,
    nested_frame _ _⟩
  · simpa using h.bp
  · simp
  · simp [h.src]; cases r <;> rfl
  · simpa [h.len] using count
  · simpa using h.namePtr

theorem ValidateCall.start (c : ValidateCall r v y) (arg : BootImageCall w r x v)
    (f : Frame (fun p => ¬ Window 0x123ff98 8 p) u.ram v.ram)
    (init : Initialized w r t u) (call : InitCall w r x t) : Validating w r x y := by
  have stack : Frame (fun p => ¬ Window 0x123ff48 88 p) u.ram y.ram := by
    refine (f.mono ?_).trans (c.frame.mono ?_)
    all_goals intro p hp; unfold Window at hp ⊢; omega
  refine ⟨c.caller,c.source arg,c.bp,c.bx,c.namePtr,c.returnPc arg,c.words arg,
    (stack.load ?_).trans init.root,init.loading.frame (stack.mono ?_),?_⟩
  · have := proc_nat r.slot
    have pos : (proc r.slot + 728).toNat = (proc r.slot).toNat + 728 := addr_sum _ 728 (by omega)
    exact ⟨by omega,by omega,fun p lo hi => by unfold Window; omega⟩
  · intro p hp; have := Registry.loading_bounds hp; unfold Window; omega
  · obtain ⟨m,pre,post⟩ := init.refs
    refine ⟨m,(call.frame.mono ?_).trans (pre.mono ?_),(post.mono ?_).trans (stack.mono ?_)⟩
    all_goals
      intro p hp
      unfold BeforeValidate Window at hp
      first | unfold BeforeRef InitKeep | unfold InitKeep | skip
      unfold Window
      omega

theorem Validating.frame (h : Validating w r x y) : Frame (ValidateKeep r) x.ram y.ram := by
  obtain ⟨m,pre,post⟩ := h.refs
  refine ((pre.mono fun _ hp => hp.1).trans ?_).trans (post.mono fun _ hp => hp.1)
  unfold rootRef
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem start_image [Kernel.Proofs.NetworkConfig] (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (img : Image w r x.ram) (layout : UserMap.LayoutWords x.ram)
    (code : Immutable x.ram) (loading : Registry.Loading r.slot.val x.ram) :
    LoaderBoundary.Cert 6330 x (Validating w r x) := by
  refine (begin_role r pc sp img).bind (k := 6299) fun t call => ?_
  obtain ⟨l,rom,rows⟩ := call.inputs layout code loading
  refine (proc_init_boot call l rom rows).bind (k := 20) fun u init => ?_
  apply LoaderBoundary.Cert.ofDirect
  refine (init.invoke call img).bind (m := 13) fun v post => ?_
  exact (validate_call post.1).weaken fun _ c => c.start post.1 post.2 init call

end Kernel.Proofs.Direct.RoleLoader
