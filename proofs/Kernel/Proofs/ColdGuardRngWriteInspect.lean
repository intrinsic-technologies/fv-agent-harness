import Kernel.Proofs.ColdGuardRngWriteGapExit

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

instance (x : View) (i : Nat) : Decidable (NeedsFill x i) := by
  unfold NeedsFill
  infer_instance

def inspectCost (x : View) (i : Nat) :=
  if x.regs[6].toNat ≤ fileEnd x i then 6 else
  if fileEnd x i%4096 = 0 then 9 else
  if finalBlock x i = 0 then 15 else 32

def Inspected (w : InitialWorld) (x : View) (s : Addr) (i : Nat) :=
  if NeedsFill x i then FillArgs x s i else GapExit w x s i

variable {w : InitialWorld} {x y : View} {s : Addr} {i : Nat}

theorem inspect (h : Limited x s y) (st : Stack s) (hi : i < 256)
    (room : x.regs[6].toNat + x.regs[1].toNat ≤ 0x800000)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (base : poolBase x.ram = 0x100000000) :
    Cert (inspectCost x i) y (Inspected w x s i) := by
  have start := compareSize st hi h room arg
  unfold inspectCost Inspected
  by_cases short : x.regs[6].toNat ≤ fileEnd x i
  · have no : ¬ NeedsFill x i := fun fill => Nat.not_lt_of_le short fill.1
    rw [ite_eq_left short,ite_eq_right no]
    exact start.weaken fun _ u =>
      GapExit.skip u.toGapRegs (u.pc.trans (ite_eq_left short)) u.ram no
  rw [ite_eq_right short]
  have gap := Nat.lt_of_not_ge short
  have mask : Cert 9 y (Masked x s i) := start.bind (m := 3) fun _ u => maskSize u gap
  by_cases aligned : fileEnd x i%4096 = 0
  · have no : ¬ NeedsFill x i := fun fill => fill.2.1 aligned
    rw [ite_eq_left aligned,ite_eq_right no]
    exact mask.weaken fun _ u =>
      GapExit.skip u.toGapRegs (u.pc.trans (ite_eq_left aligned)) u.ram no
  rw [ite_eq_right aligned]
  have idx : fileEnd x i/4096 < 2048 := by omega
  have loc : Cert 15 y (Located x s i) :=
    mask.bind (m := 6) fun _ u => locateGap st hi u idx aligned
  by_cases hole : finalBlock x i = 0
  · have no : ¬ NeedsFill x i := fun fill => fill.2.2 hole
    rw [ite_eq_left hole,ite_eq_right no]
    exact loc.weaken fun _ u =>
      GapExit.skip u.toGapRegs (u.pc.trans (ite_eq_left hole)) u.ram no
  have yes : NeedsFill x i := ⟨gap,aligned,hole⟩
  rw [ite_eq_right hole,ite_eq_left yes]
  refine loc.bind (m := 17) fun _ u => ?_
  exact (boundGap u hole idx).bind (m := 12) fun _ v => fillArgs v st base gap

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
