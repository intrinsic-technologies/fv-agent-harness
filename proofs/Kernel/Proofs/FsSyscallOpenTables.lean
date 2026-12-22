import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.WordCompareOpenReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {m n : Ram} {ws : List Prelude.MemoryRegion} {P : Addr → Prop}

theorem frameOfWrites (f : RamWriteFrame m n ws)
    (out : ∀ p : Addr, P p → ∀ r ∈ ws, p.toNat + 1 ≤ r.start ∨ r.start + r.size ≤ p.toNat) :
    Frame P m n :=
  fun p hp => f.outside p ⟨by have := p.isLt; omega,out p hp⟩

theorem runtime_high (rt : RuntimeTables w m) (f : RamWriteFrame m n ws)
    (high : ∀ r ∈ ws, 0x629300 ≤ r.start) : RuntimeTables w n :=
  rt.frame (frameOfWrites f fun p hp r hr => .inl (by have := high r hr; unfold Records at hp; omega))

section
variable {x z : View} {i : Nat} {rs : Direct.ProcessRun.Regs}

theorem exhaustedTables (hi : i < 256) (rt : RuntimeTables w x.ram)
    (h : Open.Mode.Exhausted rs x i z) : RuntimeTables w z.ram := by
  obtain ⟨y,g,ret⟩ := h
  have hz : z.ram = y.ram := by rw [(Open.Mode.Exhausted.result ⟨y,g,ret⟩).2.2,g.ram]
  rw [hz]
  refine runtime_high rt (g.frame hi) ?_
  intro r hr
  simp only [Open.Mode.writes,Open.Ofile.changes,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> decide
end

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
