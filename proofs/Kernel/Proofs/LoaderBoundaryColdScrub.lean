import Kernel.Proofs.LoaderBoundaryColdHandoff
import Kernel.Proofs.ConsoleRunFromCall
import Kernel.Proofs.LoaderBoundaryColdByte

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Rep Console.Payload
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c d a : PlatformState} {i j k l : Nat} {up : Bool}

theorem installedFrame (h : AtScrub w e sig model j c k a up l d) :
    Frame (consoleKeep w) c.cpu.external d.cpu.external := by
  refine (handoffFrame h.head).trans (h.done.frame.mono ?_)
  rintro p ⟨stable,privateOff,bootOff,_⟩
  exact ⟨bootOff,privateOff,stable⟩

theorem installedParent (h : AtScrub w e sig model j c k a up l d) :
    Frame (Window 0x123ffd0 16) c.cpu.external d.cpu.external := by
  intro p hp
  have stable : Resume.StableByte w p := by
    apply Direct.Inputs.stable h.done.ready.cpu.world
    unfold Direct.Inputs Direct.Workspace
    unfold Window at hp
    omega
  have page : ¬ Wipe.page.area p := by
    change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold Window at hp
    omega
  have boot : ¬ Wipe.boot.area p := by
    rw [Wipe.boot_area]
    unfold Window at hp
    omega
  have save : ¬ Window 0x123ffc8 8 p := by unfold Window at hp ⊢; omega
  exact (h.done.frame p ⟨boot,page,stable⟩).trans (h.head.frame p ⟨page,save,stable⟩)

structure ScrubInput (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (j : Nat) (c : PlatformState) (up : Bool)
    (l : Nat) (d : PlatformState) : Prop where
  install : ∃ k a, AtScrub w e sig model j c k a up l d
  service : ServiceInput d.cpu.external
  bp : d.cpu.GPR[5] = 0x123ffd0
  parent : Frame (Window 0x123ffd0 16) c.cpu.external d.cpu.external
  frame : Frame (consoleKeep w) c.cpu.external d.cpu.external
  initial : RoleLoader.Initial w d.cpu.external
  files : FsRun.RuntimeTables w d.cpu.external
  before : PC.Before (traceWith e sig model) l
  tables : UserRun.TableFrame model d

theorem AtHandoff.toScrub (h : AtHandoff w e sig model i b j c)
    (hb : Booted pin w e model)
    (online : Console.OnlineStatus (traceWith e sig model) (obsWith e sig model) j up)
    (hist : MacLog.At w e sig model j) :
    Resume.PlanCost e sig (Assembly.Tick w e sig model) 2618 j c
      (ScrubInput w e sig model j c up) := by
  obtain ⟨x,_,bp,arr⟩ := h.handoff.parent h.console
  obtain ⟨init,_,files⟩ := h.console.consoleInitial
  have run := Console.Payload.fromCall hb arr h.state h.covered
    online hist h.domain
  rw [installCost_eq] at run
  apply run.weaken
  rintro l d ⟨k,a,scrub,service,reg⟩
  have fr := installedFrame scrub
  exact ⟨⟨k,a,scrub⟩,service,reg.trans bp,installedParent scrub,fr,
    init.console hb.1 fr,handoffTables files hb.1 fr,scrub.before h.before,scrub.tables h.tables⟩

end Kernel.Proofs.Direct.LoaderBoundary
