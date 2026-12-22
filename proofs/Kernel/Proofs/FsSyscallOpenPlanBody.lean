import Kernel.Proofs.FsSyscallOpenPlanKeep

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (Scratch)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {rs : Direct.ProcessRun.Regs} {m : Ram} {z u v : View} {p : Fin 16}

def ChanKeep (q : Addr) : Prop := 0x20d000 ≤ q.toNat ∧ q.toNat < 0x222ae0

structure OpenDone (w : InitialWorld) (rs : Direct.ProcessRun.Regs) (p : Fin 16) (z v : View) :
    Prop where
  pc : v.pc = 0x200cae
  sp : v.regs[4] = 0x123ff20
  bx : v.regs[3] = rs[3]
  r15 : v.regs[15] = rs[15]
  value : v.regs[0] ≠ 0x4000000000000000
  keep : Frame (OpenKeep p) z.ram v.ram
  tables : RuntimeTables w v.ram
  chan : Frame ChanKeep z.ram v.ram ∨ ∃ u i, ∃ d : Fin 32, i < 256 ∧ Frame ChanKeep z.ram u.ram ∧
    Open.Mode.Outcome rs u poolWords i p d v ∧ slotNumber u.ram p d = 0

theorem doneHead (hx : HeadExit rs z v) (rt : RuntimeTables w z.ram) : OpenDone w rs p z v := by
  refine ⟨hx.pc,hx.sp,hx.bx,hx.r15,hx.value,hx.ram.mono fun _ hq => (keepScratch hq).2,
    rt.frame (hx.ram.mono ?_),.inl (hx.ram.mono ?_)⟩
  · intro q hq s
    unfold Records at hq
    unfold Scratch Window at s
    omega
  · intro q hq s
    unfold ChanKeep at hq
    unfold Scratch Window at s
    omega

theorem doneOutcome {i : Nat} {d : Fin 32} (hi : i < 256) (fk : Frame (OpenKeep p) z.ram u.ram)
    (fc : Frame ChanKeep z.ram u.ram) (out : Open.Mode.Outcome rs u poolWords i p d v)
    (rt : RuntimeTables w v.ram) (fresh : slotNumber u.ram p d = 0) : OpenDone w rs p z v :=
  ⟨out.result.pc,out.result.sp,out.result.bx,out.result.r15,out.nonblocking,
    fk.trans (outcomeKeep hi out),rt,.inr ⟨u,i,d,hi,fc,out,fresh⟩⟩

theorem chanTail (q : Addr) (hq : ChanKeep q) : TailKeep q := by
  unfold TailKeep
  exact .inl hq

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
