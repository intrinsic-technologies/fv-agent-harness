import Kernel.Proofs.FamilyVmGrowJournal
import Kernel.Proofs.FamilyVmMapLoggedPlan
import Kernel.Proofs.FamilyVmBrkRow
import Kernel.Proofs.ColdGuardFillAllocState
import Kernel.Proofs.NicAdminMacStrongSteps
import Kernel.Proofs.FamilyVmMunmap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat kept brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent LivePage MapCaller LayoutWords layoutArea offMap bottom
  countAddr count_nat Small)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
open SlotModel.UserAlloc.Brk (oldTop newTop stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {x : View} {m n : Ram} {p : Addr} {i : Nat}

structure GrowInv (s : Fin 16) (x : View) (m : Ram) : Prop where
  layout : LayoutWords m
  frame : Frame (fun p => kept s p ∧ Inputs p) x.ram m
  brk : Frame (brkArea s) x.ram m
  saves : Frame (Window 0x123fee8 56) (stack x) m
  saved : memLoad m 0x123fee0 64 = x.regs[6]

omit [Kernel.Proofs.NetworkConfig] in
theorem stackInput (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat + 8 ≤ 0x1240000) : Inputs p :=
  SlotModel.Workspace.input ((SlotModel.UserAlloc.stack8 (p := p) lo hi).2.2 p
    (Nat.le_refl _) (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem GrowInv.transfer (g : GrowInv s x m) (f : Frame Inputs m n) : GrowInv s x n := by
  refine ⟨g.layout.frame (f.mono fun _ h => layoutInput h),g.frame.trans (f.mono fun _ h => h.2),
    g.brk.trans (f.mono fun _ h => brkAreaInput h),
    g.saves.trans (f.mono fun _ h => by unfold Window at h; exact stackInput (by omega) (by omega)),?_⟩
  refine (f.load ⟨by decide,by decide,fun q lo hi => ?_⟩).trans g.saved
  simp only [BitVec.reduceToNat] at lo hi
  exact stackInput (by omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem GrowInv.low (g : GrowInv s x m) (f : Frame (fun p => ¬ Window 0x123fe18 200 p) m n) :
    GrowInv s x n := by
  have sl := s.isLt
  refine ⟨g.layout.frame (f.mono fun _ h => by unfold layoutArea Window at h; unfold Window; omega),
    g.frame.trans (f.mono fun _ h => fun hw2 => h.1.1 (by unfold Window at hw2 ⊢; omega)),
    g.brk.trans (f.mono fun _ h => by unfold brkArea Window at h; unfold Window; omega),
    g.saves.trans (f.mono fun _ h => by unfold Window at h ⊢; omega),?_⟩
  refine (f.load ⟨by decide,by decide,fun q lo hi => ?_⟩).trans g.saved
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem GrowInv.push (g : GrowInv s x m) (v : Addr) : GrowInv s x (memStore m 0x123fed8 v) := by
  refine g.low (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
  intro q hq lo up
  simp only [BitVec.reduceToNat] at lo up
  unfold Window at hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bottomGrow : (bottom (0x123fed8 : Addr)).toNat = 0x123fea0 := by decide

omit [Kernel.Proofs.NetworkConfig] in
theorem lowOff (hi : i < 16384)
    (lo : p.toNat < 0x123fea0 ∨ (0x123fed8 ≤ p.toNat ∧ p.toNat < 0x1a00000))
    (cnt : ¬ Window (countAddr s).toNat 8 p) : offMap s (cursor4K i) 0x123fed8 p := by
  have fl := (SlotModel.UserAlloc.smallCursor hi).frame_lo s
  have pl := (SlotModel.UserAlloc.smallCursor hi).pte_lo s
  unfold offMap
  refine ⟨?_,?_,?_,cnt⟩ <;> unfold Window <;> (try rw [bottomGrow]) <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keptOff (hi : i < 16384) (h : kept s p) : offMap s (cursor4K i) 0x123fed8 p := by
  have o := SlotModel.UserAlloc.offIteration.kept hi h
  unfold offMap
  refine ⟨?_,o.2.1,o.2.2.1,o.2.2.2⟩
  intro hw
  apply h.1
  unfold Window at hw ⊢
  rw [bottomGrow] at hw
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem GrowInv.mapped (g : GrowInv s x m) (hw : valid w) (hi : i < 16384)
    (fr : Frame (fun p => Resume.StableByte w p ∧ offMap s (cursor4K i) 0x123fed8 p) m n)
    (lay : LayoutWords n) : GrowInv s x n := by
  have sl := s.isLt
  have cn := count_nat s
  refine ⟨lay,g.frame.trans (fr.mono fun _ h => ⟨Direct.Inputs.stable hw h.2,keptOff hi h.1⟩),
    g.brk.trans (fr.mono fun _ h => ⟨Direct.Inputs.stable hw (brkAreaInput h),?_⟩),
    g.saves.trans (fr.mono fun _ h => ⟨Direct.Inputs.stable hw
      (by unfold Window at h; exact stackInput (by omega) (by omega)),?_⟩),?_⟩
  · unfold brkArea Window at h
    exact lowOff hi (by omega) (by unfold Window; omega)
  · unfold Window at h
    exact lowOff hi (by omega) (by unfold Window; omega)
  · refine (fr.load ⟨by decide,by decide,fun q lo up => ?_⟩).trans g.saved
    simp only [BitVec.reduceToNat] at lo up
    exact ⟨Direct.Inputs.stable hw (stackInput (by omega) (by omega)),
      lowOff hi (by omega) (by unfold Window; omega)⟩

theorem imageVia {c : PlatformState} (img : UserState.Image m) (tbl : Frame BootPT.area m c.cpu.external)
    (ready : SlotModel.Ready w e c) : UserState.Image c.cpu.external :=
  ⟨img.boot.frame tbl,img.devices.frame tbl,
    fun j => (img.slots j).frame (tbl.mono (UserState.pages_area j)),ready.tables.installed⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stackTables (v : Addr) : Frame BootPT.area m (memStore m 0x123fed8 v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro q hq lo up
  simp only [BitVec.reduceToNat] at lo up
  unfold BootPT.area at hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem matchTables {z : View} {c : PlatformState} (mt : Matches z (view c)) :
    Frame BootPT.area z.ram c.cpu.external :=
  mt.mem.mono fun _ a => Direct.Inputs.tables a

theorem restrictedSpan {k l : Nat} {a d : PlatformState}
    (path : Span e sig (CheckedTick w e sig model) k a l d) (mem : restricted w a.cpu.external) :
    restricted w d.cpu.external :=
  path.fold (fun _ z => restricted w z.cpu.external) mem
    fun _ _ _ _ old _ hit => old.frame (hit.1.step.frame.mono fun _ hp => .inr (.inr hp))

theorem dmaSpan {k l : Nat} {a d : PlatformState}
    (path : Span e sig (VmLog w e sig model) k a l d) (dma : FlowCert.DmaBacked a.cpu.external) :
    FlowCert.DmaBacked d.cpu.external :=
  FaultDispatch.CleanupStep.aperture (path.map fun _ _ _ _ _ h => .inl h.step.1) dma

omit [Kernel.Proofs.NetworkConfig] in
theorem stackInside {a : Addr} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Inside Inputs a 8 :=
  (SlotModel.UserAlloc.stack8 lo hi).mono fun _ => SlotModel.Workspace.input

omit [Kernel.Proofs.NetworkConfig] in
theorem GrowHead.matches {c : Addr} {z : View} {d : PlatformState} (h : GrowHead s x c z)
    (mt : Matches z (view d)) : GrowHead s x c (view d) :=
  ⟨⟨by rw [mt.regs]; exact h.bp,by rw [mt.regs]; exact h.proc,by rw [mt.regs]; exact h.future,
    by rw [mt.regs]; exact h.prior⟩,by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,
    by rw [mt.regs]; exact h.cursor⟩

structure GrowAt (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20116f
  sp : y.regs[4] = 0x123fee0
  proc : y.regs[3] = entryAddr s
  arg : y.regs[6] = x.regs[6]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
