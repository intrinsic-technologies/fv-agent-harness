import Kernel.Proofs.ProcessPipeVectorOrigin

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeVector
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep CodeCheck TameKcR)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {i : Fin 16} {x : View} {wr : Bool}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {n j t u : Nat} {a b c : PlatformState} {Q : View → Prop}
  {o : StepObs}
variable [Kernel.Proofs.NetworkConfig]

theorem quiet (hw : valid w)
    (hit : CodeCheck NoDev J w e sig (TameKcR C ParkKeep e sig) t a c o) :
    CheckAt w e sig C J i x wr u b t a c o := by
  refine ⟨SysTransition.CodeCheck.readRowsR hw .parked hit,?_⟩
  rintro s rfl rfl k p v data commit
  have fr := SysTransition.trap_keep hit.1.1.1 hw hit.check.1.1
  have qt := SysTransition.quiet_of_rows (s := s) (t := t) (p := p)
    (fr.mono fun _ hp => SysTransition.BootRows.park hp)
  exact (different commit qt.cnt).elim

theorem bindSegments {R S : Resume.Post}
    (p : Resume.PlanCost e sig (CheckAt w e sig C J i x wr j b) n j b R)
    (next : ∀ {l y}, R l y → ∃ m,
      Resume.PlanCost e sig (CheckAt w e sig C J i x wr l y) m l y S) :
    ∃ m, Resume.PlanCost e sig (CheckAt w e sig C J i x wr j b) (n+m) j b S := by
  refine RunGuardCold.Cost.bindVariable p.history ?_
  rintro l y ⟨pre,_,out⟩
  obtain ⟨m,tail⟩ := next out
  refine ⟨m,tail.map ?_⟩
  intro _ _ _ _ _ hit
  exact ⟨SegCheck.prior (pre.map fun _ _ _ _ _ h => h.1) hit.1,hit.2⟩

theorem trackPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackTP w C ParkKeep NoDev J n (view b) Q) :
    Resume.PlanCost e sig (CheckAt w e sig C J i x wr j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have code := SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have path := SysTransition.followCodeK (I := fun _ _ => True) (i := j) code
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p fun _ hp => hp.nmi) kc
  exact (path.map (fun _ _ _ _ _ hit => quiet ready.world hit)).weaken fun h => ⟨h.1.2,h.2⟩

theorem stackPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCert n (view b) Q) :
    Resume.PlanCost e sig (CheckAt w e sig C J i x wr j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  trackPlanK he ready seg safe kc (HighCert.ATrackTP.ofStack cert SysTransition.park_kstack)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
