import Kernel.Proofs.FsSyscallSeekRoute
import Kernel.Proofs.FsSyscallAltered
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.RegistryPCMx
import Kernel.Proofs.AssemblyStrongDispatch
import Kernel.Proofs.LiveSamplePlan
import Kernel.Proofs.SysTransitionPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Dispatch
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {x y z : View} {i : Fin 16} {m : Ram}

structure AtPark (i : Fin 16) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200ce1
  ax : z.regs[0] = stateCell i
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = stackTF
  mem : z.ram = m

omit [Kernel.Proofs.NetworkConfig] in
theorem storeAvoid (i : Fin 16) (v : BitVec 32) :
    Avoids (fun _ => False) (Write.store (stateCell i) v).journal := by
  have st := state_nat i
  refine Avoids.store (NicExec.SafeJournal.store ?_ ?_) (fun _ _ h => h) (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem parkStore (h : AtPark i m z) :
    Registry.PC.Avoid.Cert (fun _ => False) 1 z (Unwind (memStore m (stateCell i) 2#32)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Registry.PC.Mx.mark _ _ ip200ce1 rfl Registry.PC.Mx.unchanged)
    with [h.ax,Form.legacyStoreImm32,Direct.Form.legacyStoreImm32]
  all_goals try exact state_inside i
  all_goals try exact storeAvoid i _
  exact .done ⟨rfl,by simp [h.sp],by simp [h.bx],by simp [h.mem]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem storeBoot (i : Fin 16) (m : Ram) :
    Frame BootPT.area m (memStore m (stateCell i) 2#32) := by
  have := state_nat i
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp lo hi
  unfold BootPT.area at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem storeFiles (i : Fin 16) (m : Ram) :
    Frame Registry.fileBytes m (memStore m (stateCell i) 2#32) := by
  have := state_nat i
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp lo hi
  have := i.isLt
  rcases hp with ⟨j,h⟩ | h
  · unfold Window at h
    have := j.isLt
    omega
  · omega

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.RunGuardCold.Blocked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.SysTransition (stateCell raxCell AtPark Reply Testing Unwind BlockedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {k l : Nat} {i : Fin 16}

structure Store (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  kernel : SlotModel.KernelChecked w e sig k a c o
  control : RunControl a
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))
  roles : ProcessRun.RoleStep a c
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  skip : Registry.PC.skip a

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => SlotModel.SysTransition.History.Step w e sig k a c o ∨ Store w e sig k a c o

omit [Kernel.Proofs.NetworkConfig] in
theorem roleInput {p : Addr} (hp : ProcessRun.RoleBytes p) : Inputs p :=
  .inl (ProcessRun.role_workspace hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem fileInput {p : Addr} (hp : Registry.fileBytes p) : Inputs p := by
  have := Registry.file_bounds hp
  exact SlotModel.Workspace.input (.inl (by omega))

section
variable {a c : PlatformState} {o : StepObs}

theorem Store.pause (hw : valid w) (q : SlotModel.KernelInterruption w e sig k a c o)
    (ctl : RunControl a) (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)))
    (sk : Registry.PC.skip a) : Store w e sig k a c o := by
  have fr : Frame Inputs a.cpu.external c.cpu.external :=
    q.stable.mono fun _ hp => Direct.Inputs.stable hw hp
  exact ⟨.inl q,ctl,safe,ProcessRun.RoleStep.frame (fr.mono fun _ hp => roleInput hp),
    fr.mono fun _ hp => fileInput hp,q.mxcsr,sk⟩

theorem Tick.strong (h : Tick w e sig k a c o) (b : PlatformState) :
    Assembly.Slice.StrongTick w e sig b k a c o := by
  rcases h with hist | s
  · exact Assembly.Slice.StrongTick.history hist b
  · exact Assembly.Slice.StrongTick.ofKernel
      ⟨SlotModel.SysTransition.DispatchStep.tick (Or.inr s.kernel) s.control,
        KeyHandoff.GuardCheck.dispatch (Or.inr s.kernel)⟩ s.kernel s.safe

theorem Tick.kernel (h : Tick w e sig k a c o) : SlotModel.KernelChecked w e sig k a c o :=
  h.elim (fun s => s.request.kernel) (fun s => s.kernel)

theorem Tick.role (h : Tick w e sig k a c o) : ProcessRun.RoleStep a c :=
  h.elim (fun s => ProcessRun.RoleStep.frame (s.request.guards.mono fun _ hp => .inr hp))
    (fun s => s.roles)

theorem Tick.files (h : Tick w e sig k a c o) :
    Frame Registry.fileBytes a.cpu.external c.cpu.external :=
  h.elim (fun s => s.files) (fun s => s.files)

theorem Tick.skip (h : Tick w e sig k a c o) : Registry.PC.skip a :=
  h.elim (fun s => s.skip) (fun s => s.skip)

theorem Tick.mxcsr (h : Tick w e sig k a c o) : c.cpu.MXCSR = a.cpu.MXCSR :=
  h.elim (fun s => s.mxcsr) (fun s => s.mxcsr)

theorem Tick.guarded (h : Tick w e sig k a c o) (hw : valid w) :
    RunService.GuardedCpu w e sig k a c o :=
  h.elim (fun s => (Altered.Step.ofHistory s).guarded hw)
    (fun s => RunService.GuardedCpu.kernel hw s.kernel s.safe)
end

theorem selectedAfter (sel : SlotModel.Selected w e i b)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k b l d) (ready : SlotModel.Ready w e d)
    (kernel : SlotModel.KernelState d) (kept : SlotModel.Kept b d) (data : SlotModel.DataKept b d)
    (pt : Frame BootPT.area b.cpu.external d.cpu.external) : SlotModel.Selected w e i d :=
  ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image pt,kept.root.trans sel.root,
    SlotModel.KernelChecked.memory path sel.ready ready kept sel.memory,
    by rw [data.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.RunGuardCold.Blocked
