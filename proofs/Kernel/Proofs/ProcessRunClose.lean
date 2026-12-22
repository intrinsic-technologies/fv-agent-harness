import Kernel.Proofs.ProcessRunDrop
import Kernel.Proofs.UserFaultResources
import Kernel.Proofs.UserFaultUnmapSelect
import Kernel.Proofs.FsRecoveryCloseRuntime

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open FsRecovery.Close (Room Valid save3 sweepCost sweepMemory Result)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources records)
open Direct.FsRun (poolWords pool_size)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {i : Fin 16} {a ret : Addr} {x y z : View} {m n : Ram}

theorem exit_room (ha : ExitStack a) : Room a 80 := by
  have := ha.lo
  have := ha.hi
  unfold Room
  omega

theorem exit_area (ha : ExitStack a) : ExitArea a := by
  have := ha.lo
  have := ha.hi
  constructor <;> omega

def closeRam (x : View) (a : Addr) := memStore (exitStack x a) (a-8) 0x200f9b#64

def exitStatus (x : View) := x.regs[6].setWidth 32

def closeLocals (x : View) (i : Fin 16) (a : Addr) :=
  save3 (closeRam x a) (a-8) (a+32) ((exitStatus x).setWidth 64) (entryAddr i)

def closeCost (x : View) (i : Fin 16) (a : Addr) :=
  7 + (sweepCost (closeLocals x i a) false (a-8-8-8-8) (a-8-8) i 32 + 4)

def closedRam (x : View) (i : Fin 16) (a : Addr) :=
  sweepMemory (closeLocals x i a) false (a-8-8-8-8) (a-8-8) i 32

theorem close_frame (ha : ExitStack a) (x : View) :
    Frame (fun p => ¬ Window (a-8).toNat 48 p) x.ram (closeRam x a) := by
  have := ha.lo
  have := ha.hi
  have := ha.word
  have e8 : (a+8).toNat = a.toNat + 8 := addr_sum a 8 (by omega)
  have e16 : (a+16).toNat = a.toNat + 16 := addr_sum a 16 (by omega)
  have e24 : (a+24).toNat = a.toNat + 24 := addr_sum a 24 (by omega)
  have e32 : (a+32).toNat = a.toNat + 32 := addr_sum a 32 (by omega)
  unfold closeRam exitStack
  refine Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
      (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
        (by omega) ?_) (by omega) ?_) (by omega) ?_) (by omega) ?_) (by omega) ?_
  all_goals
    intro q h lo hi
    unfold Window at h
    omega

theorem close_resources (ha : ExitStack a) (h : Resources i x.ram) :
    Resources i (closeRam x a) := by
  apply h.frame
  apply (close_frame ha x).mono
  intro q hq
  have := ha.lo
  have := ha.word
  unfold records at hq
  unfold Window
  omega

structure AtClose (x : View) (i : Fin 16) (a ret : Addr) (y : View) : Prop where
  pc : y.pc = 0x2022c0
  sp : y.regs[4] = a-8
  arg : y.regs[7] = entryAddr i
  regs : ExitRegs i (exitStatus x) y.regs
  bp : y.regs[5] = a+32
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  ram : y.ram = closeRam x a
  word : memLoad y.ram (a-8) 64 = 0x200f9b
  saved : ExitSaved x.regs a ret y.ram

theorem exit_prologue (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret) :
    Cert 14 x (AtClose x i a ret) := by
  apply (exit_push pc sp (exit_area ha) fetch).bind (m := 8)
  intro y hy
  have dst := (hy.keep 7 (by decide) (by decide)).trans arg
  apply (exit_close_call hy.pc hy.sp dst (exit_room ha)).weaken
  intro z hz
  refine ⟨hz.pc,hz.sp,hz.arg,?_,hz.bp.trans hy.bp,hz.r12.trans (hy.keep 12 (by decide) (by decide)),
    hz.r13.trans (hy.keep 13 (by decide) (by decide)),?_,hz.ret,?_⟩
  · have h := hz.regs
    rw [hy.keep 6 (by decide) (by decide)] at h
    exact h
  · rw [hz.ram,hy.ram]; rfl
  · apply hy.saved.frame (exit_area ha)
    rw [hz.ram]
    apply Frame.afterWrite _ _ _ (.refl _) (Nat.le_trans ha.safe.1 (by decide))
    intro p h _ hi
    have := ha.word
    have := ha.lo
    unfold Window at h
    omega

structure HandlesDone (x : View) (i : Fin 16) (a ret : Addr) (z : View) : Prop where
  pc : z.pc = 0x200f9b
  sp : z.regs[4] = a
  regs : ExitRegs i (exitStatus x) z.regs
  bp : z.regs[5] = a+32
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  saved : ExitSaved x.regs a ret z.ram
  ram : z.ram = closedRam x i a
  effect : Result (closeRam x a) false (a-8) (a+32) ((exitStatus x).setWidth 64)
    (entryAddr i) i poolWords z.ram

theorem AtClose.sweep (h : AtClose x i a ret y) (ha : ExitStack a) (r : Resources i x.ram) :
    Cert (closeCost x i a) y (HandlesDone x i a ret) := by
  have st := Room.next (n := 72) (exit_room ha)
  have v : Valid poolWords y.ram := by
    have hv := close_resources ha r
    rw [h.ram]
    exact ⟨hv.fd,hv.balanced,hv.ramfs⟩
  have step := FsRecovery.Close.fd_close_all (i := i) (dest := 0x200f9b)
    v (Nat.le_of_lt pool_size.2.2) st (by decide) h.pc h.sp h.arg h.word
  rw [FsRecovery.Close.cost,h.ram,h.bp,h.regs.statusWord,h.regs.proc] at step
  apply step.weaken
  intro z hz
  refine ⟨hz.pc,by simpa only [BitVec.sub_add_cancel] using hz.sp,h.regs.keep hz.keep,
    (hz.keep 5 (by decide) (by decide)).trans h.bp,(hz.keep 12 (by decide) (by decide)).trans h.r12,
    (hz.keep 13 (by decide) (by decide)).trans h.r13,?_,?_,?_⟩
  · apply h.saved.frame (exit_area ha)
    apply (hz.effect.stack st).mono
    intro p hp
    have := ha.word
    unfold Window at hp
    omega
  · have eq := hz.ram
    rw [FsRecovery.Close.output,h.ram,h.bp,h.regs.statusWord,h.regs.proc] at eq
    exact eq
  · have e := hz.effect
    rw [h.ram,h.bp,h.regs.statusWord,h.regs.proc] at e
    exact e

theorem exit_handles (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret)
    (r : Resources i x.ram) :
    Cert (14 + closeCost x i a) x (HandlesDone x i a ret) :=
  (exit_prologue pc sp arg ha fetch).bind fun _ h => h.sweep ha r

end Kernel.Proofs.Direct.SlotModel.ProcessRun
