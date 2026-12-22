import Harness.Proofs.WorkRead.ServiceSpec
import Kernel.Proofs.ProcessFilesReadKind
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace JobChannel.HTTPS.Agent.WorkRead
open Harness.Spec.Headline
open Kernel.Proofs.Direct (pin pin_eq_pinned)

theorem readsRegular {r : KernelRun} {k n : Nat} (cov : r.Covered (k+n)) :
    ReadsRegular r k n := by
  intro e lo hi next call file ok
  obtain ⟨t,lt,applied,ret,_⟩ := file.2.2
  obtain ⟨o,u,held,_⟩ := file.1.2.2.1
  have fd : (r.state e.issue).cpu.GPR[7].toNat = 2 := file.1.2.1
  rw [← fd] at held
  have value : 0 ≤ (r.state t).cpu.GPR[0].toInt := by rw [ret]; exact ok
  have boot : Kernel.Spec.Guarantees.Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have entered : Kernel.Spec.Guarantees.ProcessView.Call pin r.state 1 e.issue := by
    rw [pin_eq_pinned]
    exact call
  have kind := Kernel.Proofs.Direct.ProcessFiles.readKind boot
    (cov.mono (Nat.le_trans (Nat.le_of_lt lt) hi)) entered file.1.1 held applied value
  exact ⟨lo,hi,next,call,file,o,u,held,kind⟩

end JobChannel.HTTPS.Agent.WorkRead
