import Kernel.Proofs.ProcessPipeVectorReadEntry
import Kernel.Proofs.ProcessPipeVectorSegments
import Kernel.Proofs.ProcessRingsKeep
import Kernel.Proofs.ProcessRingsReadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (row Measured)
open Kernel.Proofs.Direct.ProcessPipeVector (CheckAt Source different direction)
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysRead.Secure.Vector (Descriptor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {x y : View} {i p : Fin 16} {a c : PlatformState}
  {o : StepObs} {j t n : Nat}

theorem readSource (hw : valid w) (step : HighCert.TrapSecure NoDev J w e sig t a c o)
    (avoid : StoresAvoid (ParkKeepExcept p.val) e sig t a)
    (measured : Measured p n y.ram t a c o)
    (ptr : y.regs[12] = Pipe.countAddr p) (desc : Descriptor i x y) :
    Source i x false t a c o := by
  rintro s rfl rfl k q wr bytes commit
  have diff := different commit
  have eq : row q = p := by
    apply Classical.byContradiction
    intro ne
    have other : q.val ≠ p.val := fun h => ne (Fin.ext h)
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
    have keep := fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) fun _ hp => hp.1.nic hw)
    exact diff (quiet_of_row (s := s) (t := t) (p := q)
      (keep.mono fun _ hp => ParkKeepExcept.row other hp)).cnt
  refine ⟨?_,desc q (by rw [eq]; exact ptr)⟩
  obtain ⟨_,_,lower⟩ := (measured s rfl rfl q eq).resolve_left diff
  cases wr
  · rfl
  have increase : ProcessView.Rings.count s t q < ProcessView.Rings.count s (t+1) q :=
    direction commit
  have := lower.cnt
  omega

theorem consume (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (same : HighCert.Matches NoDev y (view a))
    (fr : Frame (Resume.StableByte w) y.ram a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (entry : ConsumeEntry p n y) (desc : Descriptor i x y) :
    Resume.PlanCost e sig (CheckAt w e sig C J i x false j a) 6 j a
      (ReadResult w e a (Pipe.ConsumePost p n y)) := by
  have avoid : ReadAvoid (ParkKeepExcept p.val) p :=
    ⟨fun _ hp => hp.1.nmi,fun _ h => ParkKeepExcept.not_head p (by omega),
      fun _ h => ParkKeepExcept.not_count p h⟩
  have guard : StackCopy.Certifies (fun _ _ _ _ => True) (fun _ => False) Trap.Segments w NoDev e sig :=
    ⟨fun _ => trivial,fun h => h.elim⟩
  have plan := followCodeUK (I := fun _ _ => True) (i := j)
    (guardedReadCode (C := C) (e := e) (sig := sig) avoid entry) handler ready seg same fr
    safe Direct.HighCert.Policy.none trivial
    (fun irq => ⟨TameKcS.pause irq avoid.nmi,.inl irq,Measured.pause irq⟩) kc guard
  refine Resume.PlanCost.weaken (Resume.PlanCost.mapState
    (H := fun t c => Span e sig (InsideRead w e sig) j a t c)
    (Q := CheckAt w e sig C J i x false j a) plan (.zero _ _) ?_)
    (fun h => ⟨h.1.1.2,h.1.2⟩)
  intro t c d o edge hit path
  have step := hit.1
  obtain ⟨⟨tame,inside,measured⟩,_⟩ := CodeCheck.check step
  have stores := tame.1.1.1
  have weak : StoresAvoid (NonRow ParkKeep) e sig t c := by
    rintro q v mem ⟨park,no⟩
    exact stores q v mem ⟨park,fun ⟨r,_,hr⟩ => no ⟨r,hr⟩⟩
  refine ⟨⟨⟨⟨step.1.1,⟨⟨weak,tame.1.1.2⟩,tame.1.2⟩,?_⟩,step.2⟩,
    readSource ready.world step.1.1.1 stores measured entry.reg desc⟩,path.snoc edge inside⟩
  rintro b actual cov k m rfl first last
  have rows := InsideRead.observe avoid handler safe ready seg same fr kc entry path edge inside actual cov
  exact rows.rows first last rfl

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
