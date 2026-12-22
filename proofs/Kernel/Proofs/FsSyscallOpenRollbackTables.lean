import Kernel.Proofs.FsSyscallOpenTables
import Kernel.Proofs.FamilyPathsRemoveEffects
import Kernel.Proofs.WordCompareOpenFailed

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove (Change Room)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem failedTables {w : InitialWorld} {x z : View} {i : Nat} {rs : Direct.ProcessRun.Regs}
    (lo : 4 ≤ i) (hi : i < 256) (rt : RuntimeTables w x.ram)
    (h : Open.Mode.Failed rs x poolWords i z) : RuntimeTables w z.ram := by
  obtain ⟨y,u,alloc,rollback,ret⟩ := h
  have before : RuntimeTables w y.ram := by
    refine runtime_high rt (alloc.frame hi) ?_
    intro r hr
    simp only [Open.Mode.writes,Open.Ofile.changes,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> decide
  have room : Room 0x123fec8 := ⟨by decide,by decide⟩
  have call : Change i 0x123fec8 y.ram (Open.Rollback.entry y.ram i) :=
    (Change.clearLink y.ram lo hi room).trans (Change.call _ i room 0x203eea)
  have released := call.trans (Change.put lo hi room rollback.effects)
  rw [ret.ram]
  exact released.effect.tables before

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
