import Kernel.Proofs.ProcessPipeVectorRowsSource
import Kernel.Proofs.ChildKeepStores
import Kernel.Proofs.ChildRowLocal

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Wide
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeVector.Rows (Checks CheckedRows)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck TameKcR)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

theorem kstack (p : Addr) (hp : ChildKeep.ParkKeep p) : ¬ StackCopy.KStack p :=
  hp.kstack

open Lean Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.VectorIO.Wide
  let plans := [``VectorIO.copyAvoids,``VectorIO.copyPublic,``VectorIO.startTrack].map
    fun n => (n,dst ++ n.getString!.toName)
  let changes := [(``SysTransition.ParkKeep,``ChildKeep.ParkKeep),
    (``SysTransition.ParkKeep.bounds,``ChildKeep.ParkKeep.bounds),
    (``SysTransition.park_kstack,``Wide.kstack)] ++ plans
  let swap := fun (e : Expr) => e.replace fun t =>
    match t with
    | .const n us => (changes.find? fun p => p.1 == n).map fun p => .const p.2 us
    | _ => none
  for (src,name) in plans do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing iovec proof {src}"
    liftCoreM (addDecl (.thmDecl { name, type := swap d.type, value := swap d.value, levelParams := d.levelParams }))

abbrev checkFor (want : Bool) (i : Fin 16) (x : View) (wr : Bool) [Kernel.Proofs.NetworkConfig]
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (a : PlatformState) : Check :=
  Checks want w e sig C J i x wr j a

variable (want : Bool) {i : Fin 16} {x : View} {wr : Bool}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {n j t u : Nat} {a b c : PlatformState} {Q : View → Prop}
  {o : StepObs}
variable [Kernel.Proofs.NetworkConfig]

theorem quiet (hw : valid w)
    (hit : CodeCheck NoDev J w e sig (TameKcR C ChildKeep.ParkKeep e sig) t a c o) :
    Checks want w e sig C J i x wr u b t a c o := by
  have fr := ChildKeep.ParkKeep.frame
    (ChildKeep.ParkKeep.preservation.trap hit.1.1.1 hw hit.check.1.1)
  have step : CheckedRows w e sig C J u b t a c o := by
    obtain ⟨⟨stores,mx⟩,reads⟩ := hit.check
    refine ⟨SysTransition.CodeCheck.readRowsR hw .parked ?_,ChildRow.LocalRowEdge.frame fr⟩
    exact ⟨⟨hit.1.1,⟨fun p v mem hp => stores p v mem (.inl hp),mx⟩,reads⟩,hit.2⟩
  cases want
  · exact step
  refine ⟨step,?_⟩
  rintro s rfl rfl p changed
  exact (changed (ChildRow.quietOfFrame (s := s) (t := t) (p := p) (fr p)).cnt).elim

theorem bindSegments {R S : Resume.Post}
    (p : Resume.PlanCost e sig (Checks want w e sig C J i x wr j b) n j b R)
    (next : ∀ {l y}, R l y → ∃ m,
      Resume.PlanCost e sig (Checks want w e sig C J i x wr l y) m l y S) :
    ∃ m, Resume.PlanCost e sig (Checks want w e sig C J i x wr j b) (n+m) j b S := by
  refine RunGuardCold.Cost.bindVariable p.history ?_
  rintro l y ⟨pre,_,out⟩
  obtain ⟨m,tail⟩ := next out
  refine ⟨m,tail.map ?_⟩
  intro t a c o _ hit
  cases want
  · change CheckedRows w e sig C J l y t a c o at hit
    change Span e sig (CheckedRows w e sig C J j b) j b l y at pre
    exact ⟨SegCheck.prior (pre.map fun _ _ _ _ _ h => h.1) hit.1,hit.2.prior pre⟩
  simp only [Checks] at pre hit ⊢
  exact ⟨⟨SegCheck.prior (pre.map fun _ _ _ _ _ h => h.1.1) hit.1.1,hit.1.2.prior pre⟩,hit.2⟩

theorem trackPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackTP w C ChildKeep.ParkKeep NoDev J n (view b) Q) :
    Resume.PlanCost e sig (Checks want w e sig C J i x wr j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have code := SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have path := SysTransition.followCodeK (I := fun _ _ => True) (i := j) code
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p fun _ hp => hp.nmi) kc
  exact (path.map (fun _ _ _ _ _ hit => quiet want ready.world hit)).weaken fun h => ⟨h.1.2,h.2⟩

theorem stackPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCert n (view b) Q) :
    Resume.PlanCost e sig (Checks want w e sig C J i x wr j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  trackPlanK want he ready seg safe kc (HighCert.ATrackTP.ofStack cert kstack)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Wide
