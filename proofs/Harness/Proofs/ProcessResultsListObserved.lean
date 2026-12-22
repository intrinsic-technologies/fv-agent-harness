import Harness.Proofs.ProcessResultsListSpec
import Harness.Proofs.ProcessResultsListRecords

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Harness.Spec.Headline Harness.Spec.Runtime
open Kernel.Spec.Guarantees

variable {r : KernelRun} {k n : Nat} {e : ResultIO.Event} {s t : CPU}

theorem observed (history : ProcessView.Files.History large r.state k (k+n))
    (resume : Resume r k n e s t 0x1a8a) (file : ResultIO.FileCall r k e (.listDir 2))
    (pos : 0 < e.code r) (ptr : gpr s 6 = 0x100040350) :
    ∃ raw names, ResultIO.Entries r e names ∧ Records raw names ∧
      e.code r = raw.length ∧ raw.length ≤ 4096 ∧ Resident t.external 0x100040350 raw := by
  have nr : (r.state e.issue).cpu.GPR[0].toNat = 11 := file.1.1
  have num : ProcessView.Files.Number (r.state e.issue) 1 := by
    left
    rw [nr]
    decide
  obtain ⟨l,lt,applied,same,saved⟩ := history.returned _ _ _ resume.lo resume.hi
    resume.call num resume.next
  have ok : 0 < (r.state l).cpu.GPR[0].toInt := by rw [← same]; exact pos
  have result := (history.applied _ _ _ resume.lo (Nat.le_trans (Nat.le_of_lt lt) resume.hi)
    resume.call num applied).result.resolve_left (by omega)
  unfold ProcessView.Files.Success at result
  rw [nr] at result
  change ProcessView.Files.ListDir (r.state e.issue) (r.state l) 1
    (r.state e.issue).cpu.GPR[7].toNat (r.state e.issue).cpu.GPR[6].toNat
    (r.state e.issue).cpu.GPR[2].toNat (r.state l).cpu.GPR[0].toNat at result
  obtain ⟨_,_,_,raw,_,_,_,entries,len,copy⟩ := result
  obtain ⟨items,valid,eq,bound,shape⟩ := records entries
  have short : raw.length ≤ 4096 := by
    have size := shape.size
    rw [List.length_map] at size
    have := Nat.min_le_right (r.state e.issue).cpu.GPR[2].toNat 4096
    omega
  have count : e.code r = raw.length := by
    unfold ResultIO.Event.code
    rw [same,BitVec.toInt_eq_toNat_of_lt (BitVec.toInt_pos_iff.mp (Int.le_of_lt ok)),len]
  have returned := ProcessTools.preserve saved copy
  refine ⟨raw,items.map (decode (fsRam r e.issue)),?_,shape,count,short,?_⟩
  · refine ⟨items,valid,rfl,?_⟩
    change e.code r = (items.flatMap (encode (fsRam r e.issue))).length ∧
      ProcessView.BytesAt (r.state e.resume) 1 (e.buf r) (items.flatMap (encode (fsRam r e.issue)))
    change raw = items.flatMap (encode (fsRam r e.issue)) at eq
    rw [← eq]
    exact ⟨count,returned⟩
  · have address : (r.state e.issue).cpu.GPR[6] = 0x100040350 :=
      (resume.before.equal.regs.gpr 6).symm.trans ptr
    rw [address] at returned
    have area : ToolsShared.Area 0x100040350 raw.length :=
      Or.inl ⟨by decide,by change 0x100040350 + raw.length ≤ 0x100047000; omega⟩
    exact (ProcessTools.buffer_iff (s := t) (bs := raw) resume.after resume.maps area).mpr returned

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
