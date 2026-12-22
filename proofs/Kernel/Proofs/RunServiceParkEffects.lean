import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.RunServiceCleanup
import Kernel.Proofs.UserFaultRolesCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

open Assembly.Slice (UserResources PeerFrame PeerImage PeerReply PeerStatus)
open SlotModel.Schedule (stateWord owner retrySp)
open SlotModel.FaultDispatch (RetryReturn)
open ProcessRun (field field_load lm)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a y : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {idle flag : Bool}
  {j l m : Nat}

structure ParkEffects (w : InitialWorld) (a y : PlatformState) : Prop where
  owned : owner y.cpu.external = owner a.cpu.external
  image : UserState.Image y.cpu.external
  driver : Frame RunService.DriverWord a.cpu.external y.cpu.external
  channels : FsRun.SameChannels a.cpu.external y.cpu.external
  files : KernelObjects.FdPipe.FdTables y.cpu.external
  balanced : FsRun.Balanced y.cpu.external
  ends : FsRun.Ends y.cpu.external
  tables : UserRun.TableFrame a y
  memory : UserRun.UserMemory y.cpu.external
  resources : UserResources w y

omit [Kernel.Proofs.NetworkConfig] in
theorem mxcsrSpan {P : Check} (path : Span e sig P j a l y)
    (step : ∀ {t p q o}, P t p q o → FxState.ValidMXCSR p.cpu.MXCSR →
      FxState.ValidMXCSR q.cpu.MXCSR) :
    FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR :=
  path.fold (fun _ c => FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) id
    fun _ _ _ _ prev _ hit h => step hit (prev h)

omit [Kernel.Proofs.NetworkConfig] in
theorem parkLive {v : Fin 16}
    (st : stateWord y.cpu.external v = stateWord a.cpu.external v ∨
      (nr = 24 ∧ stateWord a.cpu.external v = 3 ∧ stateWord y.cpu.external v = 0))
    (now : Transport.live lm y v) : Transport.live lm a v := by
  rcases st with same | ⟨_,_,zero⟩
  · have eq : field a v lm.procStateOff = field y v lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((field_load a v (off := 688) (by decide)).symm.trans
        (same.symm.trans (field_load y v (off := 688) (by decide))))
    change field a v lm.procStateOff = 1 ∨ field a v lm.procStateOff = 2
    rw [eq]
    exact now
  · have z : (field y v lm.procStateOff).toBitVec = 0 :=
      (field_load y v (off := 688) (by decide)).symm.trans zero
    change field y v lm.procStateOff = 1 ∨ field y v lm.procStateOff = 2 at now
    rcases now with h | h <;> rw [h] at z <;> exact absurd z (by decide)

theorem ParkReturn.ofEffects
    (facts : ParkFacts w e sig b u ret flag j a)
    (history : Span e sig (ParkTick w e sig b) j a l y) (elapsed : j + m ≤ l)
    (returned : RetryReturn w e (retrySp idle) a y)
    (prior : UserRun.Prior sig l y)
    (mxcsr : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR)
    (preserved : ∀ v, Transport.live ProcessRun.lm a v →
      PeerFrame v a.cpu.external y.cpu.external)
    (state : ∀ v, stateWord y.cpu.external v = stateWord a.cpu.external v ∨
      (nr = 24 ∧ stateWord a.cpu.external v = 3 ∧ stateWord y.cpu.external v = 0))
    (effects : ParkEffects w a y)
    (origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState y) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e y)) :
    ParkReturn w e sig b u ret idle flag nr j a m l y := by
  obtain ⟨cov,atY,_⟩ := history.traced facts.actual facts.covered
  have le := SlotModel.FaultDispatch.RolesCut.span_le history
  obtain ⟨dev,reg⟩ := facts.common.device.guarded facts.boot facts.covered
    (history.map fun _ _ _ _ _ hit => hit.2.2.2.2.1) effects.driver facts.registered
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles history facts.actual facts.covered
    (fun hit _ => ⟨hit.2.2.1,hit.2.2.2.1⟩) facts.common.roles
  obtain ⟨owners,ch⟩ := facts.common.channels
  have channels := FsRun.Channels.of_span ch facts.seen facts.actual facts.covered history
    (fun _ _ _ _ hit => hit.2.2.2.2.2) effects.channels
    (fun v alive => parkLive (state v) alive) roles
  have fixL := ProcessDescriptors.Fixed.of_spanC facts.common.fixed facts.seen facts.actual facts.covered history
    (fun _ _ _ _ hit => ⟨hit.2.2.2.2.2,hit.1.1.kernel⟩) effects.channels
    (fun v alive => parkLive (state v) alive) roles
  have avail : restricted w y.cpu.external :=
    history.fold (fun _ c => restricted w c.cpu.external) facts.available
      fun _ _ _ _ prev _ hit => prev.frame (hit.1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨t,tle,cpl⟩ := facts.seen
  refine ⟨history,elapsed,returned,⟨facts.boot,cov,atY,
    facts.edges.trans (history.map fun _ _ _ _ _ hit => hit.1.1.step),
    ⟨t,Nat.le_trans tle le,cpl⟩,returned.ready,returned.back,returned.segments,origin,
    returned.kept.root.trans facts.cr3,returned.restore u facts.root,
    facts.ownedAfter y.cpu.external effects.owned (fun i hi run =>
      (preserved i (facts.active i hi).1).state.trans run),?_,
    facts.system.transfer returned.kept.regs,effects.image,?_,
    facts.data.transfer returned.data.ds returned.data.es returned.data.fs returned.data.gs,
    prior,fun i hi => mxcsr (facts.mxcsr i hi),reg,
    ⟨roles,⟨owners,channels⟩,effects.files,effects.balanced,effects.ends,
      facts.common.tables.trans effects.tables,effects.memory,dev,fixL⟩,
    effects.resources,avail,?_⟩,preserved,state,effects.channels⟩
  · intro i hi
    obtain ⟨alive,reply⟩ := facts.active i hi
    have f := preserved i alive
    refine ⟨?_,fun eq => (reply (effects.owned.symm.trans eq)).frame f.held⟩
    rcases state i with same | ⟨_,three,_⟩
    · have eq : field y i lm.procStateOff = field a i lm.procStateOff :=
        UInt32.toBitVec_inj.mp ((field_load y i (off := 688) (by decide)).symm.trans
          (same.trans (field_load a i (off := 688) (by decide))))
      change field y i lm.procStateOff = 1 ∨ field y i lm.procStateOff = 2
      rw [eq]
      exact alive
    · have z : (field a i lm.procStateOff).toBitVec = 3 :=
        (field_load a i (off := 688) (by decide)).symm.trans three
      change field a i lm.procStateOff = 1 ∨ field a i lm.procStateOff = 2 at alive
      rcases alive with h | h <;> rw [h] at z <;> exact absurd z (by decide)
  · rw [returned.data.debugctl]
    exact facts.off
  · intro v alive
    have before := parkLive (state v) alive
    have f := preserved v before
    obtain ⟨img,s⟩ := facts.peers v before
    exact ⟨img.carry f,s.frame f⟩

end Kernel.Proofs.Direct.RunGuardCold
