import Harness.Proofs.WorkRead.ServiceSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)

open Harness.Spec.Headline Harness.Spec.Runtime

variable {r : KernelRun} {k n : Nat} {e : ResultIO.Event}

theorem readBound (file : ResultIO.FileCall r k e (.read 2 8192)) (ok : 0 ≤ e.code r) :
    (r.state e.resume).cpu.GPR[0].toNat ≤ 4096 := by
  have nr : (r.state e.issue).cpu.GPR[0] = 0 := BitVec.eq_of_toNat_eq file.1.1
  obtain ⟨t,_,_,eq,success⟩ := file.2.2
  have read := success ok
  unfold Kernel.Spec.Guarantees.ProcessView.Files.Success at read
  rw [nr] at read
  obtain ⟨_,_,_,_,_,_,count,_⟩ := read
  rw [← eq,count]
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)

theorem input {s : CPU} (live : Loaded s.external) {count : Nat} (bound : count ≤ 4096) :
    ∃ bs : Bytes, bs.length = count ∧ Resident s.external ProcessResults.inputArray bs := by
  let addr := ProcessResults.inputArray
  have area : Area addr count := by
    left
    change 0x100003000 ≤ 0x100040350 ∧ 0x100040350 + count ≤ 0x100047000
    omega
  let bs := List.ofFn fun i : Fin count =>
    (PhysicalMemory.read s.external (bump addr i.val)).getD 0
  refine ⟨bs,List.length_ofFn,?_⟩
  intro i hi
  have lt : i < count := by simpa only [bs,List.length_ofFn] using hi
  have someByte : (PhysicalMemory.read s.external (bump addr i)).isSome :=
    (live.area addr count area).2 i lt
  obtain ⟨b,atByte⟩ := Option.isSome_iff_exists.mp someByte
  change PhysicalMemory.read s.external (bump addr i) = some bs[i]
  simp only [bs,List.getElem_ofFn]
  change PhysicalMemory.read s.external (bump addr i) =
    some ((PhysicalMemory.read s.external (bump addr i)).getD 0)
  simp [atByte]

end JobChannel.HTTPS.Agent.WorkRead
