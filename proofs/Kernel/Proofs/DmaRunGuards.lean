import Kernel.Proofs.DmaRunSafeAdmin
import Kernel.Proofs.DmaRunReplay
import Kernel.Proofs.DmaRunServiceWrites
import Kernel.Proofs.RunIngressInputs

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Proofs.Checked.Ena
set_option autoImplicit false

def TxSafe (d : Device) : Prop :=
  TxGeometry d ∨ (d.ctrl.txTail = none ∧ d.ctrl.txPending = [])

abbrev AdminGuard (cfg : Config) (d : Device) (m : Ram) (i : Input) : Prop :=
  let a := captureStep cfg d m
  i.adminReady = true → SafeAdmin a.nic a.ram

theorem AdminGuard.empty {cfg : Config} {d : Device} {m : Ram} {i : Input}
    (none : (captureStep cfg d m).nic.ctrl.adminTail = Option.none) : AdminGuard cfg d m i := by
  intro _ tail hit
  rw [none] at hit
  contradiction

theorem AdminGuard.quiet {cfg : Config} {d : Device} {m : Ram} {i : Input}
    (events : barEvents cfg m = []) (safe : SafeAdmin d m) : AdminGuard cfg d m i := by
  intro _
  simp only [captureStep,events,List.foldl_nil]
  exact safe

structure Guards (cfg : Config) (d : Device) (m : Ram) (i : Input) : Prop where
  prepare : PrepareTargets cfg d m i
  tx : TxSafe (prepareService cfg d m i (barEvents cfg m)).nic
  inputs : RunIngress.ServiceInputs cfg d m i
  admin : let a := captureStep cfg d m
          i.adminReady = true → SafeAdmin a.nic a.ram

theorem Guards.ofService {cfg : Config} {d : Device} {m : Ram} {i : Input}
    (writes : ServiceTargets cfg d m i) (inputs : RunIngress.ServiceInputs cfg d m i)
    (admin : let a := captureStep cfg d m
             i.adminReady = true → SafeAdmin a.nic a.ram) : Guards cfg d m i :=
  ⟨writes.prepare,.inl writes.tx,inputs,admin⟩

end Kernel.Proofs.Direct.DmaRun
