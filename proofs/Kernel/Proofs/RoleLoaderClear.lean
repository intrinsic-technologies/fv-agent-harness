import Kernel.Proofs.RoleLoaderInvoke
import Kernel.Proofs.RoleLoaderClearSites
import Kernel.Proofs.RoleLoaderStack
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip200df5 : Site 0x200df5 (PrepCert.Form.move32X 0x41 0xd4) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip200df8 : Site 0x200df8 (PrepCert.Form.move32X 0x41 0xf5) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip200dfb : Site 0x200dfb (PrepCert.Form.move32X 0x41 0xfe) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def clearMem (x : View) (r : Role) : Ram :=
  let m := memStore (UserCopy.saved 0x123ff68 x) 0x123ff60 x.regs[0]
  let m := memStore m 0x123ff60 (r.fs.setWidth 32)
  let m := memStore m 0x123ff64 (r.fs.setWidth 32)
  memStore m 0x123ff58 0x200e1d#64

structure InitRegs (r : Role) (y : View) : Prop where
  bp : y.regs[5] = 0x123ff90
  bx : y.regs[3] = proc r.slot
  offset : y.regs[15] = bump (912*r.slot.val)
  slot : y.regs[14] = bump r.slot.val
  uid : y.regs[13] = r.uid
  net : y.regs[12] = r.net

structure ClearCall (r : Role) (x y : View) : Prop where
  regs : InitRegs r y
  pc : y.pc = 0x206ef0
  sp : y.regs[4] = 0x123ff58
  dst : y.regs[7] = proc r.slot
  byte : y.regs[6] = 0
  len : y.regs[2] = bump 912
  mem : y.ram = clearMem x r

def InitKeep (r : Role) (p : Addr) :=
  ¬ Window (proc r.slot).toNat 912 p ∧ ¬ Window 0x123ff50 72 p

structure Cleared (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x200e1d
  sp : y.regs[4] = 0x123ff60
  regs : InitRegs r y
  zero : Bytes y.ram (proc r.slot).toNat 912 (fun _ => 0)
  fs : memLoad y.ram 0x123ff64 32 = r.fs.setWidth 32
  fork : memLoad y.ram 0x123ff60 32 = r.fs.setWidth 32
  words : UserCopy.Words 0x123ff68 0x2081b5 x y.ram
  frame : Frame (InitKeep r) x.ram y.ram

variable {r : Role} {w : InitialWorld} {x y z t : View}

theorem init_area : Inside Workspace 0x123ff68 56 := by direct_bounds

theorem clear_setup (h : InitCall w r t x) (p : UserCopy.Pushed 0x200de0 0x123ff68 x y) :
    Cert 13 y (ClearCall r x) := by
  have pc : y.pc = 0x200ded := p.pc
  have bp : y.regs[5] = 0x123ff90#64 := p.bp
  have old := p.regs 0 (by decide) (by decide)
  have fs := (p.regs 1 (by decide) (by decide)).trans h.fs
  have net := (p.regs 2 (by decide) (by decide)).trans h.net
  have uid := (p.regs 6 (by decide) (by decide)).trans h.uid
  have slot := (p.regs 7 (by decide) (by decide)).trans h.slot
  have fork := (p.regs 8 (by decide) (by decide)).trans h.fork
  apply Cert.atPc pc
  loader_save_perms [p.sp,bp,old,fork]
  reg_step ip200df5 with [PrepCert.Form.move32X,fs,bp]
  reg_step ip200df8 with [PrepCert.Form.move32X]
  reg_step ip200dfb with [PrepCert.Form.move32X]
  loader_clear_args [slot,pipe_stride,proc_pointer]
  rw [p.mem]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simpa using bp
  · simp
  · simp
  · simpa using pipe_cast r.slot (by decide)
  · simp [uid]; cases r <;> rfl
  · simp [net]; cases r <;> rfl
  · simp
  · simp
  · simp [Form.xor_self]
  · simp; rfl
  · simp [clearMem]

theorem clear_call (h : InitCall w r t x) : Cert 20 x (ClearCall r x) :=
  (UserCopy.saveAt (s := 0x123ff68) init_pushes h.pc h.sp init_area).bind (m := 13)
    fun _ p => clear_setup h p

theorem ClearCall.caller (h : ClearCall r x y) :
    Fill.Caller 0x123ff50 0x200e1d (proc r.slot) 912 y := by
  refine ⟨h.pc,h.sp,h.dst,h.len,fun _ => proc_inside _,by direct_bounds,?_,by decide,?_⟩
  · intro _
    have := proc_nat r.slot
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rw [h.mem]
    exact word64_at _ _ _

theorem clear_frame (x : View) (r : Role) :
    Frame (fun p => ¬ Window 0x123ff58 64 p) x.ram (clearMem x r) := by
  unfold clearMem
  iterate 4
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 => simp [Window]; intros; omega
  refine (UserCopy.saved_frame init_area x).mono ?_
  intro a ha
  unfold Window at ha ⊢
  simp only [BitVec.reduceToNat]
  omega

theorem clear_words (x : View) (r : Role) (ret : memLoad x.ram 0x123ff98 64 = 0x2081b5) :
    UserCopy.Words 0x123ff68 0x2081b5 x (clearMem x r) := by
  apply (UserCopy.saved_words (x := x) init_area ret).frame init_area
  unfold clearMem
  iterate 4
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 => simp [Window]; intros; omega
  exact Frame.refl _

theorem ClearCall.permissions (h : ClearCall r x y) :
    memLoad y.ram 0x123ff64 32 = r.fs.setWidth 32 ∧
    memLoad y.ram 0x123ff60 32 = r.fs.setWidth 32 := by
  rw [h.mem]
  constructor <;> simp (disch := decide +kernel) only [clearMem,read_past,read_back]

theorem ClearCall.finish (h : ClearCall r x y) (ret : memLoad x.ram 0x123ff98 64 = 0x2081b5)
    (p : Fill.Post 0x123ff50 0x200e1d (proc r.slot) 912 y z) : Cleared r x z := by
  have keep : Frame (Window 0x123ff60 64) y.ram z.ram := by
    apply p.frame.mono
    intro a ha
    have := proc_nat r.slot
    unfold Window at ha
    unfold Fill.outside Fill.away Window
    simp only [BitVec.reduceToNat]
    omega
  have perm (a : Addr) (lo : 0x123ff60 ≤ a.toNat) (hi : a.toNat ≤ 0x123ff64) :
      memLoad z.ram a 32 = memLoad y.ram a 32 := by
    apply keep.load
    exact ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩
  refine ⟨p.pc,p.sp,⟨(p.regs 5 (by decide) (by decide)).trans h.regs.bp,
    (p.regs 3 (by decide) (by decide)).trans h.regs.bx,
    (p.regs 15 (by decide) (by decide)).trans h.regs.offset,
    (p.regs 14 (by decide) (by decide)).trans h.regs.slot,
    (p.regs 13 (by decide) (by decide)).trans h.regs.uid,
    (p.regs 12 (by decide) (by decide)).trans h.regs.net⟩,?_,
    (perm _ (by decide) (by decide)).trans h.permissions.1,
    (perm _ (by decide) (by decide)).trans h.permissions.2,?_,?_⟩
  · simpa [Fill.value,h.byte] using p.filled
  · have pre : UserCopy.Words 0x123ff68 0x2081b5 x y.ram := by
      rw [h.mem]; exact clear_words x r ret
    apply pre.frame init_area
    refine keep.mono ?_
    intro a ha
    unfold Window at ha ⊢
    simp only [BitVec.reduceToNat] at ha
    omega
  · refine Frame.trans (m' := y.ram) ?_ (p.frame.mono ?_)
    · rw [h.mem]
      refine (clear_frame x r).mono ?_
      intro a ha
      have := ha.2
      unfold Window at this ⊢
      omega
    · intro a ha
      refine ⟨ha.1,?_⟩
      have := ha.2
      unfold Window at this ⊢
      simp only [BitVec.reduceToNat]
      omega

theorem clear_record (h : InitCall w r t x) : Cert 3677 x (Cleared r x) := by
  refine (clear_call h).bind (m := Fill.cost 912) fun _ call => ?_
  exact (Fill.run call.caller).weaken fun _ post => call.finish h.ret post

end Kernel.Proofs.Direct.RoleLoader
