import Kernel.Proofs.ChildVectorRows
import Kernel.Proofs.ChildVectorReturns
import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.ChildKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepCopy
open SlotModel.VectorIO
open SlotModel.SysTransition (CodeCheck TameKcR)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {j u l n : Nat} {a b c : PlatformState} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem rowLow {p : Addr} (hp : ChildKeep.ParkKeep p) : p.toNat < 0x62a9dc := by
  rcases hp with park | ⟨row,body⟩
  · exact park.bounds.2
  unfold ChildRow.Body Window at body
  omega

structure Recording where
  region : Addr → Prop
  low : ∀ {p}, region p → p.toNat < 0x62a9dc
  stack : ∀ {p}, region p → ¬ SlotModel.StackCopy.KStack p
  extra : InitialWorld → PlatformEnv → SignalSchedule → Fin 16 → Nat → PlatformState → Check
  passive : ∀ {w e sig} {i : Fin 16} {u a t b c o}, valid w →
    CodeCheck NoDev (SlotModel.HighCopy.PoolLog w) w e sig
      (TameKcR (i ≠ 0) region e sig) t b c o →
    (∀ p, Frame (ChildRow.Body p) b.cpu.external c.cpu.external) ∧ extra w e sig i u a t b c o
  prior : ∀ {w e sig i u a j d t b c o},
    Span e sig (extra w e sig i u a) u a j d →
    extra w e sig i j d t b c o → extra w e sig i u a t b c o

def Recording.basic (keep : ChildKeep.Preservation ChildKeep.ParkKeep) : Recording where
  region := ChildKeep.ParkKeep
  low := rowLow
  stack := keep.stack
  extra := fun _ _ _ _ _ _ _ _ _ _ => True
  passive := fun hw hit => ⟨keep.frame (keep.trap hit.1.1.1 hw hit.1.2.1.1),trivial⟩
  prior := fun _ _ => trivial

abbrev Recording.check (r : Recording) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (i : Fin 16) (u : Nat) (a : PlatformState) : Check :=
  fun t b c o => Checked w e sig i u a t b c o ∧ r.extra w e sig i u a t b c o

private theorem rowNmi (r : Recording) (p : Addr) (hp : r.region p) :
    ¬ NmiFrameBytes awsInterruptProfile p := by
  have := r.low hp
  rw [InterruptFrame.inside]
  omega

abbrev Passive (r : Recording) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (i : Fin 16) : Check :=
  CodeCheck NoDev (SlotModel.HighCopy.PoolLog w) w e sig (TameKcR (i ≠ 0) r.region e sig)

theorem passiveChecked (keep : Recording) (hw : valid w) {o : StepObs}
    (hit : Passive keep w e sig i j b c o) : keep.check w e sig i u a j b c o := by
  obtain ⟨fr,more⟩ := keep.passive (i := i) (u := u) (a := a) hw hit
  refine ⟨⟨ChildRow.LocalRowEdge.frame fr,?_⟩,more⟩
  rintro _ _ _ s _ _ rfl rfl p changed
  exact False.elim (changed (ChildRow.quietOfFrame (s := s) (t := j) (fr p)).cnt)

structure Retained (b c : PlatformState) : Prop where
  count : ∀ p, Pipe.count c.cpu.external p = Pipe.count b.cpu.external p
  reads : Frame BootPT.area b.cpu.external c.cpu.external →
    ∀ v, Frame (UserState.Reads v) b.cpu.external c.cpu.external

theorem retained (keep : Recording) (hw : valid w)
    (path : Span e sig (Passive keep w e sig i) j b l c) : Retained b c := by
  constructor
  · intro p
    have fr := path.fold (fun _ d => Frame (ChildRow.Body p) b.cpu.external d.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans
        ((keep.passive (u := j) (a := b) (i := i) hw step).1 p)
    have addr := Pipe.count_nat p
    refine fr.load (a := Pipe.countAddr p) (n := 32) ⟨by omega,by omega,?_⟩
    intro r lo hi
    unfold ChildRow.Body Window
    omega
  · exact handlerReads hw (path.map fun _ _ _ _ _ step =>
      (SlotModel.SysTransition.CodeCheck.control step).1)

abbrev PassiveEnd (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (Q : View → Prop)
    (_ : Nat) (c : PlatformState) : Prop :=
  SlotModel.HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
    Retained b c

theorem trackPlan (keep : Recording)
    (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e b)
    (seg : SlotModel.Trap.Segments b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : SlotModel.HighCert.ATrackTP w (i ≠ 0) keep.region NoDev
      (SlotModel.HighCopy.PoolLog w) n (view b) Q) :
    Resume.PlanCost e sig (keep.check w e sig i u a) n j b (PassiveEnd w e b Q) := by
  have code := SlotModel.SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have path := SlotModel.SysTransition.followCodeK (I := fun _ _ => True) (i := j) code
    (SlotModel.Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _)
    (SlotModel.HighCopy.PoolLog.protects ready.world) Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p (rowNmi keep)) kc
  refine (path.history.map (Q := keep.check w e sig i u a)
    fun _ _ _ _ _ hit => passiveChecked keep ready.world hit).weaken ?_
  rintro _ _ ⟨steps,_,out,cs⟩
  exact ⟨out.2,cs,retained (i := i) keep ready.world steps⟩

theorem stackPlan (keep : Recording)
    (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e b)
    (seg : SlotModel.Trap.Segments b) (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : SlotModel.StackCopy.SCert n (view b) Q) :
    Resume.PlanCost e sig (keep.check w e sig i u a) n j b (PassiveEnd w e b Q) :=
  trackPlan keep he ready seg kc (SlotModel.HighCert.ATrackTP.ofStack cert (fun _ hp => keep.stack hp))

end Kernel.Proofs.Direct.ChildVector
