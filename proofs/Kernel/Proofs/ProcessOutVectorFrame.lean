import Kernel.Proofs.ProcessOutVectorPolicy
import Kernel.Proofs.ProcessOutWriteNoFileFrame
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.SysTransitionStoreTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.VectorFrame
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Protected (p : Addr) : Prop := SlotModel.SysTransition.ParkKeep p ∨ Direct.FsRun.Records p

omit [Kernel.Proofs.NetworkConfig] in
theorem Protected.bounds {p : Addr} (h : Protected p) :
    0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9dc := by
  rcases h with h | h
  · exact h.bounds
  unfold Direct.FsRun.Records at h
  omega

def noStores (_ : InitialWorld) (_ : Addr) (_ : UInt8) : Prop := False

omit [Kernel.Proofs.NetworkConfig] in
theorem noStores.protects {w : InitialWorld} (_ : valid w) :
    Direct.HighCert.Protects w (noStores w) :=
  fun _ _ h => False.elim h

abbrev Guard (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) : Check :=
  SlotModel.SysTransition.CodeCheck (fun _ => False) J w e sig
    (SlotModel.SysTransition.TameKcR C Protected e sig)

abbrev GuardAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (_ : Nat) (_ : PlatformState) : Check :=
  Guard w e sig C J

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {j n : Nat} {a c : PlatformState} {o : StepObs} {R : Resume.Post}

theorem frame (hw : valid w) (hit : Guard w e sig C (noStores w) j a c o) :
    Frame Direct.FsRun.Records a.cpu.external c.cpu.external := by
  have step := hit.1.1.1
  have avoid : SlotModel.SysTransition.StoresAvoid Direct.FsRun.Records e sig j a :=
    fun p v mem hp => hit.1.2.1.1 p v mem (.inr hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.dma (SlotModel.SysTransition.trap_bar step) ?_)
  intro p hp
  have := Protected.bounds (.inr hp)
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem segment (hit : Guard w e sig C (noStores w) j a c o) :
    OutSeg w e sig C (SlotModel.HighCopy.PoolLog w) j a c o :=
  ⟨⟨⟨NoFile.widen hit.1.1.1,hit.1.1.2⟩,
    ⟨⟨fun p v mem hp => hit.1.2.1.1 p v mem (.inl hp.1),hit.1.2.1.2⟩,hit.1.2.2⟩⟩,hit.2⟩

theorem kept (pol : VectorPolicy) (hw : valid w)
    (path : Resume.PlanCost e sig (Guard w e sig C (noStores w)) n j a R) :
    pol.Plan w e sig C n j a R := by
  refine ⟨(path.history.weaken ?_).map fun _ _ _ _ _ hit =>
    pol.step (segment hit) ((frame hw hit).mono fun _ hp => Direct.FsRun.TableBytes.records hp)
      (NoFile.pool hw hit.1.1.1)⟩
  rintro l d ⟨span,_,post⟩
  have fr := span.fold (fun _ y => Frame Direct.FsRun.Records a.cpu.external y.cpu.external)
    (Frame.refl _) fun _ _ _ _ old _ hit => old.trans (frame hw hit)
  exact ⟨post,pol.frame fr⟩

open Lean Elab Command

private def source := `Kernel.Proofs.Direct.SlotModel
private def target := `Kernel.Proofs.Direct.ProcessOutside.VectorFrame

private def protect (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us =>
      if n == ``SlotModel.SysTransition.ParkKeep then some (.const ``Protected us)
      else if n == ``SlotModel.SysTransition.ParkKeep.bounds then some (.const ``Protected.bounds us)
      else if n == ``SlotModel.HighCopy.PoolLog then some (.const ``noStores us)
      else if n == ``SlotModel.HighCopy.PoolLog.protects then some (.const ``noStores.protects us)
      else if n == ``SlotModel.VectorIO.SegCheck then some (.const ``GuardAt us)
      else
        let dst := n.replacePrefix source target
        if source.isPrefixOf n && env.contains dst then some (.const dst us) else none
    | _ => none

elab "writev_frame " id:ident : command => do
  let env ← getEnv
  let src := source ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected theorem {src}"
  let name := target ++ id.getId
  let type := protect env d.type
  let value := protect env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

writev_frame SysTransition.ParkKeep.nmi
writev_frame SysTransition.park_kstack
writev_frame VectorIO.copyAvoids

omit [Kernel.Proofs.NetworkConfig] in
theorem VectorIO.trackPlanK {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e b)
    (seg : SlotModel.Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : SlotModel.HighCert.ATrackTP w C Protected (fun _ => False) J n (view b) Q) :
    Resume.PlanCost e sig (GuardAt w e sig C J j b) n j b
      (fun _ c => SlotModel.HighCert.TrapResult SlotModel.VectorIO.NoDev w e b Q c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have code := SlotModel.SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) cert
  refine (SlotModel.SysTransition.followCodeK (I := fun _ _ => True) (i := j) code
    (SlotModel.Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => SlotModel.SysTransition.TameKcR.pause p fun _ hp =>
      Kernel.Proofs.Direct.ProcessOutside.VectorFrame.SysTransition.ParkKeep.nmi hp) kc).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

writev_frame VectorIO.stackPlanK
writev_frame VectorIO.Writev.copyPublic
writev_frame VectorIO.Writev.startTrack
writev_frame VectorIO.Writev.startPlanW
writev_frame VectorIO.Writev.invalidPlanW
writev_frame VectorIO.Writev.postPlanW
writev_frame VectorIO.Writev.exitPlanW

end Kernel.Proofs.Direct.ProcessOutside.VectorFrame
