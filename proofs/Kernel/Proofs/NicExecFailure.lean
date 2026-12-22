import Kernel.Proofs.NicExecDispatch
import Kernel.Proofs.NicExecStop
import Kernel.Proofs.BorrowFormsBoot

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y : View}

def failureCount (x : View) : Nat :=
  if memLoad x.ram 0x62a9dc 32 = 4 then 7 else 11

def failureCode (x : View) : BitVec 32 :=
  if memLoad x.ram 0x62a9dc 32 = 4 then 4 else Borrow.result x

def failureMemory (x : View) : Ram :=
  if memLoad x.ram 0x62a9dc 32 = 4 then x.ram else memStore x.ram 0x62a9dc (Borrow.result x)

theorem failureMemory.read (x : View) :
    memLoad (failureMemory x) 0x62a9dc 32 = failureCode x := by
  unfold failureCode failureMemory
  split
  · assumption
  · exact read_back _ _ _ (by decide) (by decide)

theorem failureMemory.frame (x : View) :
    Frame (fun p => ¬ Window 0x62a9dc 4 p) x.ram (failureMemory x) := by
  unfold failureMemory
  split
  · exact .refl _
  · exact Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp ⟨lo,hi⟩)

structure Failure (x y : View) : Prop where
  pc : y.pc = 0x209420
  sp : y.regs[4] = 0x123fe88
  arg : y.regs[7] = 0
  read : memLoad y.ram 0x123fe88 64 = 0x208f0d
  ram : y.ram = memStore (failureMemory x) 0x123fe88 0x208f0d#64

theorem Failure.code (h : Failure x y) :
    memLoad y.ram 0x62a9dc 32 = failureCode x := by
  rw [h.ram,read_past _ _ _ _ _ (by decide),failureMemory.read]

theorem Failure.frame (h : Failure x y) :
    Frame (fun p => ¬ Window 0x123fe88 8 p ∧ ¬ Window 0x62a9dc 4 p) x.ram y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _ ((failureMemory.frame x).mono fun _ hp => hp.2)
    (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)

theorem offlineCall (pc : x.pc = 0x208ed0) (sp : x.regs[4] = 0x123fe90)
    (down : memLoad x.ram 0x62a9d8 32 = 0) :
    GuardCert (failureCount x) x (Failure x) := by
  let v := resultView (dispatchView x)
  have vt : v.regs[4] = 0x123fe90 := by
    change ((dispatchView x).put 0 _)[4] = 0x123fe90
    simp [View.put,dispatchView,sp]
  have branch : v.pc = (if memLoad x.ram 0x62a9dc 32 = 4 then 0x208f06 else 0x208ef0) := rfl
  unfold failureCount
  split
  next eq =>
    apply (offline pc down).bind (m := 2)
    rintro _ rfl
    refine (stopCall (x := v) (branch.trans (ite_eq_left eq)) vt).weaken ?_
    intro y call
    refine ⟨call.pc,call.sp,call.arg,call.read,?_⟩
    rw [failureMemory,ite_eq_left eq]
    exact call.ram
  next ne =>
    apply (offline pc down).bind (m := 6)
    rintro _ rfl
    apply (Borrow.boot (x := v) (branch.trans (ite_eq_right ne))).bind (m := 2)
    intro a boot
    refine (stopCall boot.pc ((boot.keep 4 (by decide) (by decide)).trans vt)).weaken ?_
    intro y call
    refine ⟨call.pc,call.sp,call.arg,call.read,?_⟩
    rw [failureMemory,ite_eq_right ne,call.ram,boot.ram]
    rfl

end Kernel.Proofs.Direct.NicExec
