import Kernel.Proofs.ServiceTailRepair

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {t : BusCpu}
  {cfg : Ena.Config} {m n : Ram}

theorem rearmed (e : PlatformEnv) (b : PlatformState) (t : BusCpu) :
    let c := (complete e b t).1
    Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external :=
  (Shadow.service_rearmed b.nic.cfg b.nic.dev t.external.ram (e.nicInput b.stepNum)
    (e.rxFrames b.stepNum)).1

theorem after_mmio (hw : valid w) (dma : ResponsesFit w b.nic.cfg)
    (tail : Shadow.Coherent b.nic.cfg t.external.ram Reg.acqTail) :
    let c := (complete e b t).1
    Tail w c ∧ Precise w c := by
  have post := Shadow.service_rearmed b.nic.cfg b.nic.dev t.external.ram
    (e.nicInput b.stepNum) (e.rxFrames b.stepNum)
  have correct : Shadow.Correct (complete e b t).1.nic.cfg (complete e b t).1.nic.dev
      (complete e b t).1.cpu.external :=
    ⟨⟨post.1.events,post.1.fixed,(post.2 tail).safe,post.1.current⟩,post.1.current⟩
  exact ⟨correct.tail hw,dma,correct.ready⟩

theorem backed_after (e : PlatformEnv) (b : PlatformState) (t : BusCpu)
    (h : Shadow.Backed b.nic.cfg t.external.ram Reg.acqTail) :
    let c := (complete e b t).1
    Shadow.Backed c.nic.cfg c.cpu.external Reg.acqTail := by
  dsimp only
  intro i hi
  let p := Shadow.atByte b.nic.cfg Reg.acqTail i
  change (peek (complete e b t).1.cpu.external p).isSome = true
  rw [complete_byte]
  cases lastStore (complete e b t).2.deviceJournal p with
  | none => exact h i hi
  | some => rfl

theorem after_mmio_backed (hw : valid w) (dma : ResponsesFit w b.nic.cfg)
    (h : Shadow.Backed b.nic.cfg t.external.ram Reg.acqTail) :
    let c := (complete e b t).1
    Tail w c ∧ Precise w c ∧ Shadow.Backed c.nic.cfg c.cpu.external Reg.acqTail := by
  have ok := after_mmio (e := e) hw dma h.coherent
  exact ⟨ok.1,ok.2,backed_after _ _ _ h⟩

end Kernel.Proofs.Direct.Service
