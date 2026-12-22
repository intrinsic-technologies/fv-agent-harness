import Kernel.Proofs.RunServiceRamfsWriteStack
import Kernel.Proofs.ColdGuardRngWriteAllocSites

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def scratch (y : View) (s : Addr) : Ram :=
  memStore (memStore y.ram (s+56) y.regs[2]) (s+40) y.regs[12]

variable {x y : View} {s : Addr} {i k : Nat} {m : Ram}

theorem scratch_layout (st : Stack s) (layout : LayoutWord y.ram) :
    memLoad (scratch y s) 0x20d008#64 64 = bump (43*2^30) := by
  have := st.lo
  have := st.hi
  unfold scratch
  rw [read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega),
    read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega)]
  exact layout

theorem layout_large :
    condHolds 2#4 (cmpSpec (bump (43*2^30)) ((0x40000#32).signExtend 64)) = false := by
  decide +kernel

theorem cmp_layout_len :
    (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).bytes.length = 11 := by
  decide

theorem cmp_layout_ea (v : View) (pc : v.pc = 0x203625) :
    v.ea (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).am
      (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).bytes.length = 0x20d008#64 := by
  rw [cmp_layout_len]
  change v.pc + BitVec.ofNat 64 11 + (0x99d8#32).signExtend 64 = 0x20d008#64
  rw [pc]
  decide +kernel

theorem cmp_layout_guard (v : View) (pc : v.pc = 0x203625) :
    (Direct.Form.cmpMem64Imm32 0x48 (.rip 0x99d8) 0x40000).guard v := by
  change Inside Inputs (v.ea (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).am
    (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).bytes.length)
    ((Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).width / 8)
  rw [cmp_layout_ea v pc,show (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).width = 64
    from rfl]
  refine ⟨by decide,by decide,fun p a b => Records.input ?_⟩
  change 0x20d008 ≤ p.toNat at a
  change p.toNat < 0x20d008+64/8 at b
  unfold Records
  omega

theorem cmp_layout_flags (v : View) (pc : v.pc = 0x203625) (q : Sample) :
    ((Direct.Form.cmpMem64Imm32 0x48 (.rip 0x99d8) 0x40000).eval v q).flags =
      (cmpSpec (memLoad v.ram 0x20d008#64 64) ((0x40000#32).signExtend 64)).store v.flags := by
  change ((Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).flags v.regs
      (memLoad v.ram (v.ea (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).am
        (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).bytes.length)
        (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).width)).store v.flags = _
  rw [cmp_layout_ea v pc]
  all_goals rfl

theorem cmp_layout_pc : (0x203625 : Addr) + BitVec.ofNat 64 11 = 0x203630 := by
  decide +kernel

theorem cmp_layout_view (v : View) (pc : v.pc = 0x203625) (q : Sample) :
    ((Direct.Form.cmpMem64Imm32 0x48 (.rip 0x99d8) 0x40000).eval v q).apply v =
      ⟨0x203630,v.regs,
        (cmpSpec (memLoad v.ram 0x20d008#64 64) ((0x40000#32).signExtend 64)).store v.flags,
        v.ram⟩ := by
  change (⟨v.pc + BitVec.ofNat 64
      (Direct.Form.memCmpImm32Rex 64 0x48 (.rip 0x99d8) 0x40000).bytes.length,v.regs,
      ((Direct.Form.cmpMem64Imm32 0x48 (.rip 0x99d8) 0x40000).eval v q).flags,v.ram⟩ : View) = _
  rw [cmp_layout_flags v pc q,cmp_layout_len,pc,cmp_layout_pc]

theorem layout_cond (f : Addr) :
    condHolds 2 (StatusFlags.ofRFLAGS
      ((cmpSpec (bump (43*2^30)) ((0x40000#32).signExtend 64)).store f)) = false := by
  rw [StatusFlags.ofRFLAGS_store]
  exact layout_large

theorem layout_branch {n : Nat} {Q : View → Prop} (v : View) (pc : v.pc = 0x203625)
    (hl : memLoad v.ram 0x20d008#64 64 = bump (43*2^30))
    (cont : SCert n ⟨0x203636,v.regs,
      (cmpSpec (bump (43*2^30)) ((0x40000#32).signExtend 64)).store v.flags,v.ram⟩ Q) :
    SCert (n+2) v Q := by
  refine SCert.issue ip203625 pc (cmp_layout_guard v pc) (fun _ => InStack.nil)
    (tame_auto ip203625 bool_true_rfl mxField_rfl) (fun q => ?_)
  rw [cmp_layout_view v pc q,hl]
  refine Rules.jcc32 ip203630 0x203740 0x203636 (by decide +kernel) (by decide) (by decide) rfl ?_
  have hc := layout_cond v.flags
  try dsimp only
  first
  | (simp only [hc,Bool.false_eq_true,↓reduceIte]; exact cont)
  | (rw [hc]; exact cont)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
