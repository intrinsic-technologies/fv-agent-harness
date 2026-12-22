import Kernel.Proofs.ProcessFileStatResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j : Nat} {ip : Addr}

abbrev StatStop := StatVisit (fun _ => True)

theorem statSigned : StatResolver (fun _ => True) w e sig b j i ip := by
  intro _ _ _ entry t c out _ handler inputs kc hm
  obtain ⟨p,_,path⟩ : ∃ p, 0 < p ∧ Ordinary.Cost e sig (Resolve.CallTickS w e sig) p t c
      (Resolve.Signed.CallResult w e sig t c 0x123fe10 0x204282) := by
    refine Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Signed.resolvePlanS
      handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch (out.proc.trans entry.proc)
      ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_ ?_ out.outputs (by decide)
      inputs.cwd inputs.parents
    · rw [out.buf]
      exact ⟨by decide,by decide⟩
    · rw [out.name]
      exact ⟨by decide,by decide⟩
    · rw [out.name,out.buf]
      decide
  refine ⟨p,Resume.PlanCost.weaken path ?_⟩
  intro _ _ done
  obtain ⟨_,post,mt⟩ := done.result
  exact ⟨done.original,by rw [mt.regs]; exact post.bad,trivial⟩

theorem statWordsFor : WordsFor w e sig b 8 := by
  intro i j n ip l ent call nr _ lt user
  apply FileAnswer.words
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denialReady ent call (by rw [nr]; unfold CheckedNumber; decide) cap lt user
  obtain ⟨t,le,app,⟨rp,nb,long⟩,_⟩ := statVisitResult ent call nr cap statSigned lt (.inl user)
  exact scalarReady ent call app le user rp nb long

end Kernel.Proofs.Direct.ProcessFiles
