import Kernel.Proofs.ProcessFilesRenameChecks

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
open Paths (callerUid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {rs : Regs} {m : Ram} {i : Fin 16} {z : View}

theorem oldFailed (h : OldResolved i rs m z) (neg : z.regs[0].msb = true) :
    PhysicalJournal.Cert (2+7) z (Returned rs m z.ram (fun _ => False)) := by
  rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
  have ne : z.regs[0] ≠ 0 := by
    intro e
    rw [e] at neg
    exact absurd neg (by decide)
  have live : Live rs m z := ⟨h.sp,h.bp,h.saved,h.ret,.scratch h.frame⟩
  refine (oldTest h.pc).bind ?_
  rintro v ⟨vpc,regs,ram⟩
  exact fail (live.keep (by rw [regs]) (by rw [regs]) ram) (vpc.trans (ite_eq_right ne))
    (by rw [regs]; exact neg) (.inl ram)

theorem route (h : Resolved i rs m z) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) (bad : z.regs[0] ≠ 0 → z.regs[0].msb = true) :
    ∃ cost, PhysicalJournal.Cert cost z
      (Returned rs m z.ram (fun r => z.regs[0] = 0 ∧ Accepted i z.ram r)) := by
  have live : Live rs m z := ⟨h.sp,h.bp,h.saved,h.ret,h.effect⟩
  by_cases ok : z.regs[0] = 0
  · obtain ⟨c,run⟩ := checksStage (rs := rs) (m := m) z.ram h.old (h.success ok)
      (h.effect.effect.tables rt) (h.uid uid)
    refine ⟨2+c,(newTest h.pc).bind ?_⟩
    rintro y ⟨ypc,regs,ram⟩
    refine (run y (live.keep (by rw [regs]) (by rw [regs]) ram) ram (by rw [ypc,ite_eq_left ok])
      (by rw [regs]; exact h.bx) (by rw [regs]; exact h.r12) (by rw [regs]; exact h.r15)).weaken ?_
    exact fun _ out => out.map fun _ hit => ⟨ok,hit⟩
  have neg := bad ok
  rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
  refine ⟨2+7,(newTest h.pc).bind ?_⟩
  rintro y ⟨ypc,regs,ram⟩
  exact fail (live.keep (by rw [regs]) (by rw [regs]) ram) (ypc.trans (ite_eq_right ok))
    (by rw [regs]; exact neg) (.inl ram)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
