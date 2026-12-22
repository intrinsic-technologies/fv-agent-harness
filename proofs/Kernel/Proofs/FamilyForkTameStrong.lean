import Kernel.Proofs.FamilyForkTameStoresActual
import Kernel.Proofs.FamilyForkEdge
import Kernel.Proofs.HighCertSession

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkKT)
open Direct.UserImage (journal)
open Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {t initial : Nat} {a d model : PlatformState} {o : StepObs} {q : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem forkKept.high (h : ForkKT q) (lo : 0x212960 ≤ q.toNat) : forkKept c q := by
  refine ⟨h,?_,?_,?_⟩
  · rintro (bad | bad | bad) <;> (try unfold Window at bad) <;> omega
  · unfold ForkTame.stateWord Window
    omega
  · unfold Window
    omega

theorem ForkLog.before (log : ForkLog (forkKept c) w e sig p c t a d o) :
    RunMac.BeforeStore e (raiseSignal (sig t) a) := by
  have avoid := log.1.2.1.2
  refine ⟨log.1.1.replays,?_,RunMac.Skip.ofWindows fun u v mem => ⟨?_,?_⟩⟩
  · intro j v mem
    have hj := SysTransition.filter_nat j
    have hJ := log.1.1.trace.journal mem (fun hw' => by have := hw'.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
    have lo := (c6iMetalLayout_slotBounds c).1
    unfold Direct.UserImage.journal PhysRange.contains at hJ
    omega
  · intro mac
    exact avoid u v mem (forkKept.high (.inr (.inl mac)) (by unfold Window at mac; omega))
  · intro flag
    exact avoid u v mem (forkKept.high (.inr (.inr flag)) (by unfold Window at flag; omega))

theorem ForkLog.guarded (log : ForkLog (forkKept c) w e sig p c t a d o) (hw : valid w) :
    RunService.GuardedCpu w e sig t a d o := by
  have h := log.secure
  refine ⟨⟨h.kernel.priv.1,h.live.quiet.2.2,h.kernel.cpuDma journal_dma,h.kernel.trace.registerStep⟩,?_,
    h.kernel.replays,log.before.skip.flag⟩
  refine RunService.cpu_frame h.kernel.replays fun q v mem hp => journal_nic (c := c) hw q v ?_ hp
  exact h.kernel.trace.journal mem (SlotModel.Workspace.device hw hp)
    fun hn => InterruptFrame.off_nic hw hn hp

theorem ForkLog.channel (log : ForkLog (forkKept c) w e sig p c t a d o) (hw : valid w) :
    FsRun.ChannelEdge a d := by
  let pipes := fun q => ∃ r : Fin 4, Window (Transport.pipeAddr KernelLinkMap.pinned r.val).toNat 4 q
  have fr : Frame pipes a.cpu.external d.cpu.external := by
    refine log.frame hw ?_ fun _ u => .inr (.inr (.inr (.inr (let ⟨r,w⟩ := u; ⟨r,.inl w⟩))))
    rintro q ⟨r,pipe⟩
    unfold Window at pipe
    rw [SysTransition.pipe_nat r] at pipe
    exact forkKept.high (.inl (.inl (.inr (.inr ⟨by omega,by omega⟩)))) (by omega)
  refine ⟨log.1.2.2.1,fun r => LoaderSpan.word32 fr _ fun j hj => ⟨r,?_⟩⟩
  unfold Window
  rw [SysTransition.pipe_byte r hj,SysTransition.pipe_nat]
  omega

structure SuccessTameTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (p c : Fin 16) (initial t : Nat) (a d : PlatformState) (o : StepObs) : Prop where
  log : ForkLog (forkKept c) w e sig p c t a d o
  strong : StrongTick w e sig model t a d o
  roles : RoleStep a d
  cpu : RunService.GuardedCpu w e sig t a d o
  channel : FsRun.ChannelEdge a d
  pid : PidEffect c initial a d
  order : ChildOrder p c initial a d

namespace SuccessTameTick
theorem ofLog (hw : valid w) (h : FinishLog w e sig p c initial t a d o)
    (mem : restricted w a.cpu.external) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 p) :
    SuccessTameTick w e sig model p c initial t a d o := by
  have src : CopyStep w e sig p c t a d o := ⟨⟨h.1.1.1,h.1.1.2.1.1⟩,h.1.2.1⟩
  exact ⟨h.1,StrongTick.secure h.1.secure h.1.2.1 (h.1.1.1.modelReplay mem)
    (copy_reads src root) h.1.before (fun _ _ no _ => no.elim),
    h.2.1,h.1.guarded hw,h.1.channel hw,h.2.2.1,h.2.2.2⟩

variable (h : SuccessTameTick w e sig model p c initial t a d o)
include h

theorem secure : HighCert.KernelSecure (fun _ => False) (journal c) w e sig t a d o :=
  h.log.secure

theorem checked : CheckedTick w e sig model t a d o := h.strong.1.1

theorem skip : Registry.PC.skip a := h.log.1.2.2.1

theorem mxcsr : d.cpu.MXCSR = a.cpu.MXCSR := h.log.1.2.2.2

theorem prior : UserRun.Prior sig (t+1) d := h.secure.prior

theorem descriptors : UserRun.TableFrame a d := h.secure.kernel.descriptors

theorem park : RunGuardCold.ParkTick w e sig model t a d o :=
  ⟨h.checked,h.strong.1.2,h.roles,h.skip,h.cpu,h.channel⟩
end SuccessTameTick

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
