import Kernel.Proofs.WordCompareOpenRoute
import Kernel.Proofs.WordCompareOpenCut

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Route
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y : View} {i words : Nat}

abbrev Need (m : Ram) (i : Nat) (flags created : Addr) : Prop :=
  flags.setWidth 32 &&& 0x200 ≠ 0 ∧ created.setWidth 32 = 0 ∧ Mode.bits m i ≠ 0x4000

def tests (flags created : Addr) : Nat :=
  if flags.setWidth 32 &&& 0x200 = 0 then 2
  else 2 + (if created.setWidth 32 = 0 then 2 + 5 else 2)

structure Checked (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if Need x.ram i x.regs[3] x.regs[13] then 0x203e9e else 0x203eac
  keep : KeepsRegs [1,2] x.regs y.regs
  ram : y.ram = x.ram

theorem choose (hi : i < 256) (pc : x.pc = 0x203e7a)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i)) :
    Cert (tests x.regs[3] x.regs[13]) x (Checked x i) := by
  unfold tests
  by_cases skip : x.regs[3].setWidth 32 &&& 0x200 = 0
  · rw [ite_eq_left skip]
    apply (flag pc).weaken
    intro y h
    refine ⟨?_,?_,h.ram⟩
    · have no : ¬ Need x.ram i x.regs[3] x.regs[13] := fun need => need.1 skip
      rw [h.pc,ite_eq_left skip,ite_eq_right no]
    · rw [h.regs]; exact KeepsRegs.refl _ _
  rw [ite_eq_right skip]
  apply (flag pc).bind
  rintro a ⟨pa,ra,ma⟩
  rw [ite_eq_right skip] at pa
  by_cases old : x.regs[13].setWidth 32 = 0
  · rw [ite_eq_left old]
    refine (existing pa).bind (m := 5) ?_
    rintro b ⟨pb,rb,mb⟩
    rw [ra,ite_eq_left old] at pb
    have addr : b.regs[12] = BitVec.ofNat 64 (8296*i) := by rw [rb,ra,base]
    apply (directory hi pb addr).weaken
    rintro y ⟨ip,keep,ram⟩
    refine ⟨?_,?_,ram.trans (mb.trans ma)⟩
    · rw [ip,mb,ma]
      by_cases dir : Mode.bits x.ram i = 0x4000
      · have no : ¬ Need x.ram i x.regs[3] x.regs[13] := fun need => need.2.2 dir
        rw [ite_eq_left dir,ite_eq_right no]
      · have yes : Need x.ram i x.regs[3] x.regs[13] := ⟨skip,old,dir⟩
        rw [ite_eq_right dir,ite_eq_left yes]
    · rw [rb,ra] at keep; exact keep
  · rw [ite_eq_right old]
    apply (existing pa).weaken
    intro y h
    refine ⟨?_,?_,h.ram.trans ma⟩
    · have no : ¬ Need x.ram i x.regs[3] x.regs[13] := fun need => old need.2.1
      rw [h.pc,ra,ite_eq_right old,ite_eq_right no]
    · rw [h.regs,ra]; exact KeepsRegs.refl _ _

structure Ready (x : View) (words i : Nat) (y : View) : Prop where
  pc : y.pc = 0x203eac
  sp : y.regs[4] = 0x123fed0
  file : y.regs[0] = x.regs[0]
  bp : y.regs[5] = x.regs[5]
  proc : y.regs[14] = x.regs[14]
  flags : y.regs[3] = x.regs[3]
  effects : if Need x.ram i x.regs[3] x.regs[13] then
      Truncate.Effects words i (pushed x.ram 0x203ea9) x.regs[5] y.ram
    else y.ram = x.ram

def cost (m : Ram) (i : Nat) (flags created : Addr) : Nat :=
  tests flags created + (if Need m i flags created then Cut.cost m i else 0)

theorem run (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e7a) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Cert (cost x.ram i x.regs[3] x.regs[13]) x (Ready x words i) := by
  unfold cost
  apply (choose hi pc base).bind
  rintro y ⟨next,keep,ram⟩
  have sp' := (keep 4 (by decide) (by decide)).trans sp
  have ax := keep 0 (by decide) (by decide)
  have bp := keep 5 (by decide) (by decide)
  have proc := keep 14 (by decide) (by decide)
  have flags := keep 3 (by decide) (by decide)
  by_cases cut : Need x.ram i x.regs[3] x.regs[13]
  · rw [ite_eq_left cut] at next ⊢
    have arg : y.regs[15].setWidth 32 = BitVec.ofNat 32 i := by
      rw [keep 15 (by decide) (by decide),ino]
    have inv' : RamfsInv words y.ram := by rw [ram]; exact inv
    have steps := Cut.run hi hw inv' next sp' arg
    rw [ram] at steps
    apply steps.weaken
    intro z h
    refine ⟨h.pc,h.sp,h.file.trans ax,h.bp.trans bp,h.proc.trans proc,h.flags.trans flags,?_⟩
    rw [ite_eq_left cut,← ram,← bp]
    exact h.effects
  · rw [ite_eq_right cut] at next ⊢
    exact .done ⟨next,sp',ax,bp,proc,flags,by rw [ite_eq_right cut]; exact ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Route
