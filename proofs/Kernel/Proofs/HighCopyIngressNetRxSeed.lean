import Kernel.Proofs.HighCopyIngressNetRxHit
import Kernel.Proofs.AssemblyDriverFramedPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.RunService (GuardedCpu)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {x : View}

def RxCallCut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Nat) (a : PlatformState) : Prop :=
  RxResident e sig b i a ∧
    (¬ Tx.nicOffline KernelLinkMap.pinned a → NicBar.Backed a.cpu.external)

theorem rxCallOnline (call : IssuedCall w e sig b j 0 n ip)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b (j+1))) :
    ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j) := by
  have win : Inside Direct.Inputs 0x62a9d8 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    change 0x62a9d8 ≤ p.toNat at lo
    change p.toNat < 0x62a9dc at hi
    exact .inl (.inl (by omega))
  intro down
  apply up
  have eq := call.call.frame.load (n := 32) win
  rw [NicExec.flagLoad,NicExec.flagLoad] at eq
  exact (UInt32.toBitVec_inj.mp eq).trans down

theorem rxPrefixGuarded (b : PlatformState) (hw : valid w) (path : Span e sig (Prefix w e sig) k a i c) :
    Span e sig (GuardedCpu w e sig) k a i c :=
  path.map fun _ _ _ _ _ s => (Prefix.passive (b := b) hw s).1

theorem rxPrefixDma (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) i a) :
    FlowCert.DmaBacked a.cpu.external := by
  have res := BootLayout.resourceIssued ent.src.resources.io ent.src.resources.dma call
  exact (rxPrefixGuarded b ent.here.boot.1 path).fold
    (fun _ z => FlowCert.DmaBacked z.cpu.external) res.2
    fun _ _ _ _ old edge tick => RunService.replay_aperture edge tick.log old

theorem rxPrefixRoute (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (path : Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) i a)
    (sel : SlotModel.Selected w e 0 a) (mt : Matches x (view a))
    (on : ¬ StackOnly.HighCert.offline x) :
    ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j) ∧
      RxResident e sig b i a ∧ RxRouteState e sig b j i a := by
  have hw := ent.here.boot.1
  have cpu := rxPrefixGuarded b hw path
  have dma : (traceWith e sig b (j+1)).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [ent.here.cfg]
    exact (entry ent.here.boot).dma
  have up := fun off => (rxOnline mt on) (GuardedCpu.offlineSpan cpu dma off)
  have req : Transport.request FsRun.lm pin (traceWith e sig b) j (j+1) 35 := by
    have init := call.start.request svc
    rw [nr] at init
    exact init
  have mem := cpu.fold (fun _ z => NicBar.Backed z.cpu.external) (cut.2 up)
    fun _ _ _ _ old edge tick => old.transfer (HighCert.replayPresent edge tick.log)
  have history := (ent.current.2.posted up).1.through (cpu.map fun _ _ _ _ edge tick =>
    ⟨edge,.inl (tick.cpu.preserves tick.empty tick.register)⟩)
  obtain ⟨cov,atA,_⟩ := path.traced rfl call.covered
  refine ⟨rxCallOnline call up,cut.1.through dma cpu (Prefix.counters path),
    atA,cov,?_,history.ringFromJ,mem,sel.memory.slots 0⟩
  subst a
  exact Prefix.requestSpan hw call.covered req path

end Kernel.Proofs.Direct.SlotModel.NetRow
