import Kernel.Proofs.FsSyscallOpenInodeScan
import Kernel.Proofs.FamilyPathsMkdirClear
import Kernel.Proofs.NicAdminMacFillRxCheck
import Kernel.Proofs.FamilyPathsResolveRxCheck

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k i : Nat} {m : Ram} {x y z : View}

structure OpenFill (m : Ram) (i : Nat) (x : View) : Prop where
  fill : SlotModel.Fill.Caller 0x123fe70 0x203bce (inodeAddr i) 8296 x
  value : Direct.Fill.value x = 0
  bp : x.regs[5] = 0x123fec0
  bx : x.regs[3] = BitVec.ofNat 64 (8296*i)
  name : x.regs[12] = 0x629400
  idx : x.regs[14] = bump i
  field : x.regs[15] = Resolve.nameField i
  id : x.regs[13] = 0
  ram : x.ram = memStore (memStore m 0x123fe80#64 (inodeAddr i)) 0x123fe78#64 0x203bce#64

theorem OpenFill.actual (h : OpenFill m i x) (mt : Matches x y) :
    SlotModel.Fill.Caller 0x123fe70 0x203bce (inodeAddr i) 8296 y := by
  have c := h.fill
  refine ⟨mt.pc.trans c.pc,by rw [mt.regs,c.sp],by rw [mt.regs,c.arg],by rw [mt.regs,c.len],
    c.area,c.stack,c.disjoint,c.target,?_⟩
  refine (mt.mem.load (n := 64) ?_).trans c.fetch
  slot_guard []

def openClearOutside (i : Nat) (p : Addr) : Prop :=
  Inputs p ∧ ¬ Window 0x123fe70 24 p ∧ ¬ Window (inodeAddr i).toNat 8296 p

structure OpenCleared (m : Ram) (i : Nat) (z : View) : Prop where
  pc : z.pc = 0x203bce
  sp : z.regs[4] = 0x123fe80
  bp : z.regs[5] = 0x123fec0
  bx : z.regs[3] = BitVec.ofNat 64 (8296*i)
  name : z.regs[12] = 0x629400
  idx : z.regs[14] = bump i
  field : z.regs[15] = Resolve.nameField i
  id : z.regs[13] = 0
  saved : memLoad z.ram 0x123fe80#64 64 = inodeAddr i
  filled : Bytes z.ram (inodeAddr i).toNat 8296 (fun _ => 0)
  frame : Frame (openClearOutside i) m z.ram

theorem savedWord (m : Ram) (u v : BitVec 64) :
    memLoad (memStore (memStore m 0x123fe80#64 u) 0x123fe78#64 v) 0x123fe80#64 64 = u := by
  have f : Frame (fun q => ¬ Window 0x123fe78 8 q) (memStore m 0x123fe80#64 u)
      (memStore (memStore m 0x123fe80#64 u) 0x123fe78#64 v) :=
    Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun q hq lo hi =>
      hq ⟨by simpa using lo,by simpa using hi⟩
  have g : Inside (fun q => ¬ Window 0x123fe78 8 q) 0x123fe80#64 (64/8) := by
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    unfold Window
    simp only [BitVec.reduceToNat] at lo hi ⊢
    omega
  rw [f.load g,word64_at]

theorem OpenFill.cleared (h : OpenFill m i x) (mt : Matches x y) (hi : i < 256)
    (p : Direct.Fill.Post 0x123fe70 0x203bce (inodeAddr i) 8296 y z) :
    OpenCleared m i z := by
  have bounds := inodeAddr_bounds hi
  have keep : KeepsRegs [0,1,4] x.regs z.regs := mt.regs ▸ p.regs
  have value : Direct.Fill.value y = 0 := by
    unfold Direct.Fill.value
    rw [mt.regs]
    exact h.value
  have inner : Frame (fun q => Inputs q ∧ ¬ Window 0x123fe70 16 q ∧
      ¬ Window (inodeAddr i).toNat 8296 q) y.ram z.ram := by
    refine p.frame.mono fun q hq => ⟨hq.2.2,fun hit => hq.2.1 ?_⟩
    unfold Window at *
    simp only [BitVec.reduceToNat] at hit
    omega
  have outer : Frame (fun q => Inputs q ∧ ¬ Window 0x123fe70 16 q ∧
      ¬ Window (inodeAddr i).toNat 8296 q) x.ram z.ram :=
    (mt.mem.mono fun _ hp => hp.1).trans inner
  have g : Inside (fun q => Inputs q ∧ ¬ Window 0x123fe70 16 q ∧
      ¬ Window (inodeAddr i).toNat 8296 q) 0x123fe80#64 (64/8) := by
    have gi : Inside Inputs 0x123fe80#64 8 := by slot_guard []
    refine ⟨gi.1,gi.2.1,fun q lo hi' => ⟨gi.2.2 q lo hi',?_,?_⟩⟩
    all_goals
      unfold Window
      simp only [BitVec.reduceToNat] at lo hi' ⊢
      omega
  refine ⟨p.pc,p.sp,(keep 5 (by decide) (by decide)).trans h.bp,
    (keep 3 (by decide) (by decide)).trans h.bx,(keep 12 (by decide) (by decide)).trans h.name,
    (keep 14 (by decide) (by decide)).trans h.idx,(keep 15 (by decide) (by decide)).trans h.field,
    (keep 13 (by decide) (by decide)).trans h.id,?_,by simpa only [value] using p.filled,?_⟩
  · rw [outer.load g,h.ram,savedWord]
  · refine Frame.trans (m' := x.ram) ?_
      (outer.mono fun q hq => ⟨hq.1,fun hit => hq.2.1 ⟨hit.1,by have := hit.2; omega⟩,hq.2.2⟩)
    rw [h.ram]
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
      (by decide) ?_
    · intro q hq lo hi'
      simp only [BitVec.reduceToNat] at lo hi'
      exact hq.2.1 ⟨by omega,by omega⟩
    · intro q hq lo hi'
      simp only [BitVec.reduceToNat] at lo hi'
      exact hq.2.1 ⟨by omega,by omega⟩

theorem OpenFill.clearTrack (h : OpenFill m i x) (mt : Matches x y) (hi : i < 256) :
    Resolve.CopyTrackX w (Direct.Fill.cost 8296) y (OpenCleared m i) := by
  have call := h.actual mt
  have bounds := inodeAddr_bounds hi
  have save : ∀ j, j < 8 → ¬ StackCopy.PhysKeep (y.regs[4] - 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [call.sp]
    change ¬ StackCopy.PhysKeep (0x123fe70 + BitVec.ofNat 64 j)
    have ea := addr_sum 0x123fe70 j (by simp only [BitVec.reduceToNat]; omega)
    simp only [BitVec.reduceToNat] at ea
    exact Resolve.physOff (by omega) (.inr (by omega))
  have dest : ∀ j, j < 8296 → ¬ StackCopy.PhysKeep (inodeAddr i + bump j) := by
    intro j hj
    have ea : (inodeAddr i + bump j).toNat = (inodeAddr i).toNat + j :=
      addr_sum _ j (by omega)
    exact Resolve.physOff (by omega) (.inl (by omega))
  refine (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (w := w) (C := True) (D := fun _ => False) (J := fun _ _ => False)
    call (by decide) (by decide) (fun _ => by omega) (fun _ => by omega) save dest).weaken ?_
  exact fun _ post => h.cleared mt hi post.1

variable [Kernel.Proofs.NetworkConfig]

theorem OpenFill.clearPlan (h : OpenFill m i x) (mt : Matches x (view a)) (hi : i < 256)
    (handler : KernelHandler w e sig) (rd : HighCert.Ready w e a) (ks : KernelState a) :
    Resume.PlanCost e sig (Resolve.CopyTickX w e sig) (Direct.Fill.cost 8296) k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a (OpenCleared m i)) :=
  Resolve.copyFollowX handler rd ks (.refl _) (.refl _) (h.clearTrack mt hi)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
