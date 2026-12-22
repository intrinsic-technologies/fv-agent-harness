import Kernel.Proofs.WordCompareOpenCall
import Kernel.Proofs.WordCompareOpenRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe ForkTables
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv inodeAddr_bounds)
open Direct.FsRecovery.Inode (saved)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x y z : View} {i words : Nat} {r : Option Nat}

def arguments (x : View) (i : Nat) : OpenArgs.Args :=
  ⟨(kind (bits x.ram i)).setWidth 32,BitVec.ofNat 32 i,x.regs[3].setWidth 32 &&& 0x403⟩

def output (x : View) (i : Nat) : Option Nat → Ram
  | none => saved (stack x) 0x123fec8 x.regs[5]
  | some j => Ofile.installed (arguments x i) (saved (stack x) 0x123fec8 x.regs[5]) i j

theorem Entry.output (h : Entry x i y) (r : Option Nat) :
    Ofile.finalRam y i r = Mode.output x i r := by
  have args : Ofile.args y = arguments x i := by
    unfold Ofile.args arguments
    rw [h.tag,h.obj,h.flags]
  have push : Ofile.push y = saved (stack x) 0x123fec8 x.regs[5] := by
    rw [Ofile.push,h.ram,h.keep 5 (by decide) (by decide)]
  cases r with
  | none => exact push
  | some j => rw [Ofile.finalRam,Mode.output,args,push]

theorem high : ∀ w ∈ writes, 0x629300 ≤ w.start := by
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  decide

theorem allocator_low {m : Ram} (hi : i < 256) (h : Ofile.Effects y i r m) :
    ∀ w ∈ (⟨0x123fec0,8⟩ :: Ofile.changes i r), w.start + w.size ≤ 0x123fec8 := by
  intro w hw
  rcases List.mem_cons.mp hw with e | hw
  · subst w; decide
  cases r with
  | none => cases hw
  | some j =>
    have hj := (h.selected j rfl).1
    have := ofileAddr_nat j hj
    have := inodeAddr_bounds hi
    simp only [Ofile.changes,List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega

structure After (x : View) (i : Nat) (r : Option Nat) (z : View) : Prop where
  pc : z.pc = if r = none then 0x203ece else 0x203e7a
  sp : z.regs[4] = 0x123fed0
  bp : z.regs[5] = x.regs[5]
  flags : z.regs[3] = x.regs[3]
  created : z.regs[13] = x.regs[13]
  proc : z.regs[14] = x.regs[14]
  ax : z.regs[0] = Ofile.value r
  base : z.regs[12] = BitVec.ofNat 64 (8296*i)
  ino : z.regs[15].setWidth 32 = BitVec.ofNat 32 i
  effect : ∃ y, Entry x i y ∧ Ofile.Effects y i r z.ram

theorem After.ram (h : After x i r z) : z.ram = output x i r := by
  obtain ⟨y,g,e⟩ := h.effect
  exact e.exactRam.trans (g.output r)

theorem After.inv (h : After x i r z) (hi : i < 256) (before : RamfsInv words x.ram) :
    RamfsInv words z.ram := by
  obtain ⟨y,g,e⟩ := h.effect
  apply e.inv hi
  rw [g.ram]
  exact before.frame_high (frame x) high

theorem After.fd (h : After x i r z) (hi : i < 256) :
    memLoad z.ram 0x123fed8 64 = x.regs[2] := by
  obtain ⟨y,g,e⟩ := h.effect
  rw [(e.frame hi).load_above (allocator_low hi e) (by decide) (by decide),g.ram,descriptor]

theorem After.frame (h : After x i r z) (hi : i < 256) :
    RamWriteFrame x.ram z.ram (writes ++ (⟨0x123fec0,8⟩ :: Ofile.changes i r)) := by
  obtain ⟨y,g,e⟩ := h.effect
  have f := e.frame hi
  rw [g.ram] at f
  exact (Mode.frame x).trans_append f

theorem follow (h : Entry x i y) (g : Ofile.Post y i r z) :
    Cert 2 z (After x i r) := by
  apply (Route.result g).weaken
  rintro u ⟨pc,regs,ram⟩
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,y,h,?_⟩
  · rw [regs,g.sp]
  · rw [regs,g.regs 5 (by decide) (by decide),h.keep 5 (by decide) (by decide)]
  · rw [regs,g.regs 3 (by decide) (by decide),h.keep 3 (by decide) (by decide)]
  · rw [regs,g.regs 13 (by decide) (by decide),h.keep 13 (by decide) (by decide)]
  · rw [regs,g.regs 14 (by decide) (by decide),h.keep 14 (by decide) (by decide)]
  · rw [regs,g.ax]
  · rw [regs,g.regs 12 (by decide) (by decide),h.scale]
  · rw [regs,g.regs 15 (by decide) (by decide),h.ino]
  · rw [ram]; exact g.effects

def choice (x : View) := firstUnused (stack x) 0 128

def cost (x : View) := (13 + Ofile.cost (stack x)) + 2

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
