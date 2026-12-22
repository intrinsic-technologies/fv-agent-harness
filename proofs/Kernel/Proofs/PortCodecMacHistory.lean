import Kernel.Proofs.NicExecPrePostPlan
import Kernel.Proofs.PortCodecMacQueues

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i t : Nat} {regs r : Regs}

theorem Start.beforeRssCovered (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (fun n a c obs =>
      CommandStep w e sig n a c obs ∧ RunIngress.BootFrame e sig n a c obs) i x (fun k z =>
      Frame (nicFixed w) x.cpu.external z.cpu.external ∧
      ((Failed w e sig b t regs k z ∧ BeforePost e sig b k z) ∨
        AtRss w e sig b t regs i k z)) := by
  apply (s.caller.rx.coverPlan (s.toRss hb pre tables) (fun q => q.2)).weaken
  rintro k z ⟨⟨held,exit⟩,before⟩
  exact ⟨held,exit.imp (fun down => ⟨down,before⟩) id⟩

theorem Start.beforeRss (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun k z =>
      Frame (nicFixed w) x.cpu.external z.cpu.external ∧
      ((Failed w e sig b t regs k z ∧ BeforePost e sig b k z) ∨
        AtRss w e sig b t regs i k z)) :=
  (s.beforeRssCovered hb pre tables).map fun _ _ _ _ _ q => q.1

theorem Start.commandsFixed (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x (fun k z =>
      (Failed w e sig b t regs k z ∧ Frame (nicFixed w) x.cpu.external z.cpu.external ∧
        BeforePost e sig b k z) ∨
      ∃ j y r, Cursor w e sig b t regs i 10 j y ∧ Queue.PostedRss w e sig b r j y k z ∧
        Span e sig (PC.protect (AdminCheck w e sig)) j y k z ∧ r[5] = 0x123ffd0 ∧
        Frame (nicFixed w) x.cpu.external y.cpu.external) := by
  refine ((s.beforeRss hb pre tables).map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ q => q.1)).bind ?_
  rintro j y ⟨held,⟨down,rx⟩ | ⟨prior,cur,bp,post⟩⟩
  · exact .here (.inl ⟨down,held,rx⟩)
  apply (post.history.plan.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ u => ⟨u.1.elim (fun dma => .inr (.inl dma))
      (fun rest => rest.elim (fun bar => .inr (.inr (.inr bar))) Or.inl),u.2⟩)).weaken
  rintro k z ⟨path,_,done⟩
  exact .inr ⟨j,y,prior,cur,done,path,bp,held⟩

end Kernel.Proofs.Direct.NicExec.Admin
