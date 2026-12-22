import Kernel.Proofs.FsRunRefs
import Kernel.Proofs.ProcessRunFrame
import Kernel.Proofs.RunNmiEntry
import Kernel.Proofs.RegistryRefs
import Kernel.Proofs.RegistryRoles

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct Direct.RunSecurity Direct.ProcessRun FieldRegions
set_option autoImplicit false

variable {m n : Ram} {I : Invariant} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b c d z : PlatformState} {k : Nat} {t : BusCpu}
  {i : Fin 16} {s : TraceStates} {o r : StepObs}

theorem balanced_of_fields (h : FsRun.Balanced m) (f : AgreeOn fdInvFieldSupport m n) :
    FsRun.Balanced n :=
  h.frame (fd_reads f) (ofile_reads f)

theorem balanced_of_tables (h : FsRun.Balanced m) (f : AgreeOn tables m n) :
    FsRun.Balanced n :=
  balanced_of_fields h (fd_fields (f.of_subset fd_support))

theorem table_advance (roles : Roles s k) (bal : FsRun.Balanced (s k).cpu.external)
    (same : AgreeOn tables (s k).cpu.external (s (k+1)).cpu.external)
    (noExec : NoServiceExec (s k)) :
    Roles s (k+1) ∧ FsRun.Balanced (s (k+1)).cpu.external :=
  ⟨roles.advance (RoleStep.frame (roles_of_tables same)) noExec,balanced_of_tables bal same⟩

variable [Kernel.Proofs.NetworkConfig]

theorem user_advance (h : At I w e sig b k c) (user : c.cpu.CPL = 3)
    (step : BusStep e (raiseSignal (sig k) c) t) (writes : Writes w awsInterruptProfile sig k c i t)
    (roles : Roles (traceWith e sig b) k) (bal : FsRun.Balanced c.cpu.external) :
    Roles (traceWith e sig b) (k+1) ∧
      FsRun.Balanced (traceWith e sig b (k+1)).cpu.external := by
  have edge : Edge e sig k c (complete e (raiseSignal (sig k) c) t).1
      (complete e (raiseSignal (sig k) c) t).2 := step.retire
  have next := (edge.actual h.state h.covered).2.1
  apply table_advance roles
  · rw [h.state]
    exact bal
  · rw [h.state,next]
    exact user_tables h step writes
  · rw [h.state]
    intro kernel
    rw [user] at kernel
    contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem nmi_tables (hw : valid w) (trip : Resume.RoundTrip w e sig k c d z o r) :
    AgreeOn tables c.cpu.external z.cpu.external := by
  intro reg hr j hj
  apply Eq.symm
  apply trip.restore.frame
  have low := table_byte hr hj
  constructor
  · intro frame
    have bound : 0x1208fd8 ≤ (BitVec.ofNat 64 (reg.start+j)).toNat := frame.1
    omega
  · intro hit
    have nic := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit
    unfold NicMemory at nic
    rw [nic_addr hw] at nic
    let p := BitVec.ofNat 64 (reg.start+j)
    change (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) at nic
    dsimp only [p] at nic
    omega

theorem nmi_enter_tables (h : At I w e sig b k c)
    (step : BusStep e (raiseSignal (sig k) c) (RunNmi.enter (input e (raiseSignal (sig k) c))))
    (edge : Edge e sig k c d o) : AgreeOn tables c.cpu.external d.cpu.external := by
  have eq := PlatformStepResult.next.inj (edge.symm.trans step.retire)
  rw [eq.1]
  refine AgreeOn.trans ?_ (service_tables h step)
  have f := RunNmi.enter_frame e (raiseSignal (sig k) c)
  rw [(raised_fields (sig k) c).2.2.2.2.1] at f
  intro reg hr j hj
  refine (f _ ?_).symm
  intro frame
  have bound : 0x1208fd8 ≤ (BitVec.ofNat 64 (reg.start+j)).toNat := frame.1
  have low := table_byte hr hj
  omega

theorem nmi_advance (h : At I w e sig b k c) (trip : Resume.RoundTrip w e sig k c d z o r)
    (step : BusStep e (raiseSignal (sig k) c) (RunNmi.enter (input e (raiseSignal (sig k) c))))
    (roles : Roles (traceWith e sig b) k) (bal : FsRun.Balanced c.cpu.external)
    (noExec : NoServiceExec c) :
    (Roles (traceWith e sig b) (k+1) ∧ FsRun.Balanced d.cpu.external) ∧
    (Roles (traceWith e sig b) (k+2) ∧ FsRun.Balanced z.cpu.external) := by
  have entry := nmi_enter_tables h step trip.enter
  have done := nmi_tables h.boot.1 trip
  obtain ⟨_,_,atD,atZ,_,_⟩ := trip.actual h.state h.covered
  have mid : Roles (traceWith e sig b) (k+1) := by
    apply roles.advance
    · rw [h.state,atD]
      exact RoleStep.frame (roles_of_tables entry)
    · rw [h.state]
      exact noExec
  refine ⟨⟨mid,balanced_of_tables bal entry⟩,?_,balanced_of_tables bal done⟩
  apply mid.advance
  · rw [atD,atZ]
    exact RoleStep.frame (roles_of_tables (entry.symm.trans done))
  · rw [atD]
    intro _ pc
    rw [trip.delivery.rip] at pc
    exact absurd pc (by decide)

end Kernel.Proofs.Registry
