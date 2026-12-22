import Kernel.Proofs.RoleLoaderEnterSites
import Kernel.Proofs.RoleLoaderWrapper
import Kernel.Proofs.RoleLoaderFields
import Kernel.Proofs.NicExecJoin
import Kernel.Proofs.PrepCertExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip20805b : Site 0x20805b (PrepCert.Form.xor32X 0x45 0xc9) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208077 : Site 0x208077 (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208099 : Site 0x208099 (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20809c : Site 0x20809c (PrepCert.Form.xor32X 0x45 0xc9) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def Role.start : Role → Addr
  | .service => 0x208044
  | .tools => 0x208063
  | .core => 0x208085

def Role.next : Role → Addr
  | .service => 0x208063
  | .tools => 0x208085
  | .core => 0x2080a4

def Role.argv0 : Role → Addr
  | .service => 0x20c4ef
  | .tools => 0x20c3d8
  | .core => 0x20c463

def Role.uid (r : Role) := bump (r.slot.val+1)
def Role.net (r : Role) : Addr := if r.slot.val = 0 then 1 else 0
def Role.fs (r : Role) : Addr := if r.slot.val = 1 then 1 else 0

theorem Role.target (r : Role) : r.next.toNat < 2^30 := by cases r <;> decide

structure Entered (x y : View) : Prop where
  pc : y.pc = 0x208044
  sp : y.regs[4] = 0x123ffd0
  bp : y.regs[5] = 0x123ffd0
  mem : y.ram = memStore x.ram 0x123ffd0 x.regs[5]

structure RoleArgs (r : Role) (y : View) : Prop where
  slot : y.regs[7] = bump r.slot.val
  desc : y.regs[6] = r.desc
  namePtr : y.regs[2] = r.argv0
  uid : y.regs[1] = r.uid
  net : y.regs[8] = r.net
  fs : y.regs[9] = r.fs

structure RoleCall (r : Role) (x y : View) : Prop extends RoleArgs r y where
  pc : y.pc = 0x208170
  sp : y.regs[4] = 0x123ffc8
  keep : KeepsRegs [1,2,4,6,7,8,9] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123ffc8 r.next

structure AtDescriptor (r : Role) (x y : View) : Prop extends RoleArgs r y where
  pc : y.pc = 0x20817b
  sp : y.regs[4] = 0x123ffa0
  bp : y.regs[5] = 0x123ffc0
  words : SpillWords x r.next y.ram
  frame : Frame (fun p => ¬ Window 0x123ffa0 48 p) x.ram y.ram

variable {x y z : View} {r : Role} {w : InitialWorld}

theorem enter_roles (pc : x.pc = 0x208040) (sp : x.regs[4] = 0x123ffd8) :
    Cert 2 x (Entered x) := by
  apply Cert.atPc pc
  loader_enter [sp]
  apply Cert.done
  exact ⟨rfl,by simp [sp],by simp [sp],by simp [sp]⟩

theorem Entered.frame (h : Entered x y) :
    Frame (fun p => ¬ Window 0x123ffd0 8 p) x.ram y.ram := by
  rw [h.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp l u => hp ⟨l,u⟩

macro "close_loader_args" : tactic => `(tactic|
  (apply Cert.done
   refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,by simp,?_,rfl⟩
   case refine_7 =>
     intro j hj keep
     simp at keep
     simp (disch := omega)
   all_goals
     first | rfl | (simp; try rfl)))

theorem role_call (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0) :
    Cert 7 x (RoleCall r x) := by
  have push : x.regs[4]-8#64 = 0x123ffc8#64 := by rw [sp]; decide
  cases r
  all_goals apply Cert.atPc pc
  · loader_service [Form.xor_self]
    reg_step ip20805b with [PrepCert.Form.xor32X]
    loader_service_call [push]
    rw [push]
    close_loader_args
  · loader_tools []
    reg_step ip208077 with [PrepCert.Form.xor32X]
    loader_tools_call [push]
    rw [push]
    close_loader_args
  · loader_core []
    reg_step ip208099 with [PrepCert.Form.xor32X]
    reg_step ip20809c with [PrepCert.Form.xor32X]
    loader_core_call [push]
    rw [push]
    close_loader_args

theorem RoleCall.saved (h : RoleCall r x y) (spillState : Spilled .role y z) :
    AtDescriptor r x z := by
  have w := spill_words (x := y) (ret := r.next) (by rw [h.mem,word64_at])
  refine ⟨⟨(spillState.regs 7 (by decide) (by decide)).trans h.slot,
    (spillState.regs 6 (by decide) (by decide)).trans h.desc,
    (spillState.regs 2 (by decide) (by decide)).trans h.namePtr,
    (spillState.regs 1 (by decide) (by decide)).trans h.uid,
    (spillState.regs 8 (by decide) (by decide)).trans h.net,
    (spillState.regs 9 (by decide) (by decide)).trans h.fs⟩,
    spillState.pc,spillState.sp,spillState.bp,?_,?_⟩
  · rw [spillState.mem]
    exact ⟨w.bx.trans (h.keep 3 (by decide) (by decide)),
      w.r12.trans (h.keep 12 (by decide) (by decide)),
      w.r14.trans (h.keep 14 (by decide) (by decide)),
      w.r15.trans (h.keep 15 (by decide) (by decide)),
      w.bp.trans (h.keep 5 (by decide) (by decide)),w.target⟩
  · rw [spillState.mem]
    refine Frame.trans (m' := y.ram) ?_ ((spill_frame y).mono ?_)
    · rw [h.mem]
      refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
      intro a outside lo hi
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window at outside
      omega
    · intro a ha
      unfold Window at ha ⊢
      omega

theorem role_entry (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0) :
    Cert 13 x (AtDescriptor r x) := by
  refine (role_call r pc sp).bind (m := 6) fun y h => ?_
  exact (Wrapper.save .role h.pc h.sp).weaken fun _ s => h.saved s

theorem AtDescriptor.image (call : AtDescriptor r x y) (img : Image w r x.ram) :
    Image w r y.ram := by
  apply img.frame
  apply call.frame.mono
  intro p hp
  have := region_area r p hp
  unfold Area at this
  unfold Window
  omega

end Kernel.Proofs.Direct.RoleLoader
