import Kernel.Proofs.ColdGuardPagingNicBacking
import Kernel.Proofs.DmaRunBootDevice
import Kernel.Proofs.DmaRunPublish
import Kernel.Proofs.EgressRunMacSpan
import Kernel.Proofs.NicBarLinkPass
import Kernel.Proofs.NicExecQueueCaller

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => NicExec.ShutdownStep w e sig k x y o ∨ NicExec.FlagStep w e sig 0x209407 1 k x y o

abbrev Path (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Span e sig (PC.protect (Step w e sig))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i k j t : Nat} {o : StepObs} {r : Regs}

theorem Step.read (h : NicAdmin.ReadCheck w e sig k x y o) : Step w e sig k x y o :=
  .inl (.inr h)

theorem Step.admin (h : NicExec.AdminCheck w e sig k x y o) : Step w e sig k x y o :=
  .read (h.elim (fun dma => .inr (.inl dma))
    (fun rest => rest.elim (fun bar => .inr (.inr (.inr bar))) Or.inl))

theorem Step.guarded (h : NicExec.Guarded w e sig k x y o) : Step w e sig k x y o :=
  .read (.inl h)

theorem Step.console (h : Step w e sig k x y o) (edge : Edge e sig k x y o) :
    NicExec.BeforeConsole k x y o :=
  h.elim (fun shut => shut.beforeConsole edge) (fun pub => pub.beforeConsole)

theorem Step.mac (h : Step w e sig k x y o) : EgressRun.AfterStore e (raiseSignal (sig k) x) := by
  rcases h with (stop | (reg | dma | poll | bar)) | pub
  · exact .stop stop
  · exact .guarded reg
  · exact .flow dma
  · exact .poll poll
  · exact .bar bar
  · exact .flag pub

theorem Step.dma (h : Step w e sig k x y o) (edge : Edge e sig k x y o)
    (pre : FlowCert.DmaBacked x.cpu.external) : FlowCert.DmaBacked y.cpu.external := by
  rcases h with shut | pub
  · exact shut.dmaBacked edge pre
  obtain ⟨m,ret,fr⟩ := DmaRun.flag_dma pub
  obtain ⟨_,_,eq,_,_,_,journal,_⟩ := cpu_retirement edge
  have mem := Option.some.inj (eq.symm.trans ret)
  intro p hp
  rw [← journal,mem,Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none => exact (fr p hp).symm ▸ pre p hp

structure Segment (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  path : Path w e sig i x j y
  fields : StringStep x y
  fixed : Frame (nicFixed w) x.cpu.external y.cpu.external

theorem Segment.trans (u : Segment w e sig i x k z) (v : Segment w e sig k z j y) :
    Segment w e sig i x j y :=
  ⟨u.path.trans v.path,u.fields.trans v.fields,u.fixed.trans v.fixed⟩

theorem Segment.pass (u : LinkPoll.Pass w e sig b i x j y)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y) :
    Segment w e sig i x j y := by
  refine ⟨path.map (fun _ _ _ _ _ p => ⟨.read p.1,p.2⟩),u.string,u.frame.mono ?_⟩
  intro p hp
  refine ⟨⟨hp.1,?_⟩,hp.2.1⟩
  unfold nicFixed Window at hp
  unfold Window
  omega

theorem Segment.part (u : LinkPoll.Part w e sig i x j y)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y) :
    Segment w e sig i x j y := by
  refine ⟨path.map (fun _ _ _ _ _ p => ⟨.read p.1,p.2⟩),u.string,u.frame.mono ?_⟩
  intro p hp
  refine ⟨hp.1,?_⟩
  unfold nicFixed Window at hp
  unfold Window
  omega

theorem Segment.caller (u : NicExec.Queue.CallerSpan w e sig i x j y) :
    Segment w e sig i x j y :=
  ⟨u.path.map (fun _ _ _ _ _ p => ⟨.guarded p.1,p.2⟩),u.fields,u.fixed⟩

structure End (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (r : Regs) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop extends Segment w e sig i x j y where
  result : ∃ up d v, NicExec.AtReport w e sig b d r up v j y ∧ DmaRun.BootDevice e sig b up j y

theorem End.prepend (a : Segment w e sig i x k z) (c : End w e sig b r k z j y) :
    End w e sig b r i x j y := ⟨a.trans c.toSegment,c.result⟩

end Kernel.Proofs.Direct.NicBar.LinkRoute
