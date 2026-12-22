import Kernel.Proofs.FamilyVmMmapSmallLoopJournal
import Kernel.Proofs.FamilyVmGrowLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open SlotMap
open Kernel.Proofs.Direct.UserAlloc (cursor4K kept brkArea)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea offMap bottom countAddr count_nat leaves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {s : Fin 16} {u : View} {m n : Ram} {p : Addr} {i : Nat}

structure StackWords (u : View) (m : Ram) : Prop where
  proc : memLoad m 0x123fee0#64 64 = u.regs[7]
  bx : memLoad m 0x123fee8#64 64 = u.regs[3]
  r12 : memLoad m 0x123fef0#64 64 = u.regs[12]
  r13 : memLoad m 0x123fef8#64 64 = u.regs[13]
  r14 : memLoad m 0x123ff00#64 64 = u.regs[14]
  r15 : memLoad m 0x123ff08#64 64 = u.regs[15]
  bp : memLoad m 0x123ff10#64 64 = u.regs[5]
  ret : memLoad m 0x123ff18#64 64 = 0x200cae

omit [Kernel.Proofs.NetworkConfig] in
theorem StackWords.frame {P : Addr → Prop} (h : StackWords u m) (f : Frame P m n)
    (sub : ∀ q, Window 0x123fee0 64 q → P q) : StackWords u n := by
  have ld (a : Addr) (lo : 0x123fee0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad n a 64 = memLoad m a 64 :=
    f.load ⟨by omega,by omega,fun q l2 h2 => sub q (by unfold Window; omega)⟩
  exact ⟨(ld _ (by decide) (by decide)).trans h.proc,(ld _ (by decide) (by decide)).trans h.bx,
    (ld _ (by decide) (by decide)).trans h.r12,(ld _ (by decide) (by decide)).trans h.r13,
    (ld _ (by decide) (by decide)).trans h.r14,(ld _ (by decide) (by decide)).trans h.r15,
    (ld _ (by decide) (by decide)).trans h.bp,(ld _ (by decide) (by decide)).trans h.ret⟩

structure FixInv (s : Fin 16) (u : View) (m : Ram) : Prop where
  layout : LayoutWords m
  frame : Frame (fun p => kept s p ∧ Inputs p) u.ram m
  brk : Frame (brkArea s) u.ram m
  words : StackWords u m

omit [Kernel.Proofs.NetworkConfig] in
theorem wordsInput (hp : Window 0x123fee0 64 p) : Inputs p := by
  unfold Window at hp
  exact stackInput (by omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem FixInv.transfer (g : FixInv s u m) (f : Frame Inputs m n) : FixInv s u n :=
  ⟨g.layout.frame (f.mono fun _ h => layoutInput h),g.frame.trans (f.mono fun _ h => h.2),
    g.brk.trans (f.mono fun _ h => brkAreaInput h),g.words.frame f fun _ h => wordsInput h⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem FixInv.low (g : FixInv s u m) (f : Frame (fun p => ¬ Window 0x123fe18 200 p) m n) :
    FixInv s u n := by
  have sl := s.isLt
  refine ⟨g.layout.frame (f.mono fun _ h => by unfold layoutArea Window at h; unfold Window; omega),
    g.frame.trans (f.mono fun _ h => fun hw2 => h.1.1 (by unfold Window at hw2 ⊢; omega)),
    g.brk.trans (f.mono fun _ h => by unfold brkArea Window at h; unfold Window; omega),
    g.words.frame f fun _ h => by unfold Window at h ⊢; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bottomSmall : (bottom (0x123feb8 : Addr)).toNat = 0x123fe80 := by decide

omit [Kernel.Proofs.NetworkConfig] in
theorem smallOff (hi : i < 16384)
    (lo : p.toNat < 0x123fe80 ∨ (0x123feb8 ≤ p.toNat ∧ p.toNat < 0x1a00000))
    (cnt : ¬ Window (countAddr s).toNat 8 p) : offMap s (cursor4K i) 0x123feb8 p := by
  have fl := (SlotModel.UserAlloc.smallCursor hi).frame_lo s
  have pl := (SlotModel.UserAlloc.smallCursor hi).pte_lo s
  unfold offMap
  refine ⟨?_,?_,?_,cnt⟩ <;> unfold Window <;> (try rw [bottomSmall]) <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keptSmall (hi : i < 16384) (h : kept s p) : offMap s (cursor4K i) 0x123feb8 p := by
  have o := SlotModel.UserAlloc.offIteration.kept hi h
  unfold offMap
  refine ⟨?_,o.2.1,o.2.2.1,o.2.2.2⟩
  intro hw
  apply o.1
  unfold Window at hw ⊢
  rw [bottomSmall] at hw
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem FixInv.mapped (g : FixInv s u m) (hw : valid w) (hi : i < 16384)
    (fr : Frame (fun p => Resume.StableByte w p ∧ offMap s (cursor4K i) 0x123feb8 p) m n)
    (lay : LayoutWords n) : FixInv s u n := by
  have sl := s.isLt
  have cn := count_nat s
  refine ⟨lay,g.frame.trans (fr.mono fun _ h => ⟨Direct.Inputs.stable hw h.2,keptSmall hi h.1⟩),
    g.brk.trans (fr.mono fun _ h => ⟨Direct.Inputs.stable hw (brkAreaInput h),?_⟩),
    g.words.frame fr fun _ h => ⟨Direct.Inputs.stable hw (wordsInput h),?_⟩⟩
  · unfold brkArea Window at h
    exact smallOff hi (by omega) (by unfold Window; omega)
  · unfold Window at h
    exact smallOff hi (by omega) (by unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem stackFree (lo : 0x123feb8 ≤ p.toNat) (hi : p.toNat < 0x123ff20) :
    rangeFree s 0x123fea8 p := by
  have tbl := (BootPT.slot_bounds s).1
  have base := (table_geometry s (p := 3) (by decide)).1
  have cnt := count_nat s
  unfold rangeFree scratchFree outside leaves Window
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keptFree (h : kept s p) : rangeFree s 0x123fea8 p :=
  ⟨fun hw => h.1 (by unfold Window at hw ⊢; simp only [BitVec.reduceToNat] at hw; omega),outside_kept s h⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
