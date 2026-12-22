import Harness.Proofs.ProcessWorkVisitsResumeSpec
import Harness.Proofs.ProcessToolsOutput

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace Harness.Proofs.ProcessWorkspace
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ToolsShared
open Kernel.Spec.Guarantees Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView (Call Next Buffer)
open ProcessResults (Request destinations)
open ProcessTools (Sample Active Issued guest syscallSites)

namespace Visits
variable {r : KernelRun} {k n j l pc : Nat} {s : CPU}

theorem issue (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : j < k+n) (h : Active r j 1 s) (req : Request s pc) :
    (¬ Call large r.state 1 j ∧ ∀ l ≤ k+n, Next r.state 1 j l → Active r l 1 s) ∨
      Issued r 1 j s := by
  have sites : ∀ i ∈ ([0x1072,0x10a4,0x1929,0x1954,0x1a42,0x1a8a,0x1b17,
      0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1d9a,0x1dc8,0x1e07,0x1ee8,
      0x1ff2,0x20f0,0x225d] : List Nat), i ∈ syscallSites := by decide +kernel
  exact h.issue kernel cov pv lo hi req.image (sites pc req.instruction) req.ip

private theorem stable (h : Sample r j 1 s) (req : Request s pc) :
    ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls := by
  unfold ProcessView.nr
  rw [h.rax]
  exact (by decide : ∀ v ∈ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat),
    v ∈ ProcessTools.ordinaryCalls) _ req.number

private def OutputRegion (r : KernelRun) (j : Nat) (s : CPU)
    (x : BitVec 64) (len : Nat) : Prop :=
  (∀ i, SpanAt x len i → destinations s i) ∧
  (∀ z, ProcessView.output (r.state j) 1 z → Buffer (r.state j) 1 x.toNat len z)

private theorem region (h : Sample r j 1 s) (req : Request s pc) :
    ∃ x len, OutputRegion r j s x len := by
  have a : (r.state j).cpu.GPR[7] = gpr s 7 := (h.equal.regs.gpr 7).symm
  have b : (r.state j).cpu.GPR[6] = gpr s 6 := (h.equal.regs.gpr 6).symm
  have c : (r.state j).cpu.GPR[2] = gpr s 2 := (h.equal.regs.gpr 2).symm
  have allowed := req.number
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  unfold OutputRegion ProcessView.output destinations
  simp only [h.rax,a,b,c]
  rcases allowed with op | op | op | op | op | op | op | op | op | op | op | op <;> rw [op]
  · exact ⟨gpr s 6,min (gpr s 2).toNat 4096,fun _ hit => hit,fun _ hit => hit⟩
  · exact ⟨0,0,fun _ hit => (Nat.not_lt.mpr hit.1) hit.2,fun _ hit => False.elim hit⟩
  · exact ⟨0,0,fun _ hit => (Nat.not_lt.mpr hit.1) hit.2,fun _ hit => False.elim hit⟩
  · exact ⟨0,0,fun _ hit => (Nat.not_lt.mpr hit.1) hit.2,fun _ hit => False.elim hit⟩
  · exact ⟨gpr s 6,32,fun _ hit => hit,fun _ hit => hit⟩
  · exact ⟨0,0,fun _ hit => (Nat.not_lt.mpr hit.1) hit.2,fun _ hit => False.elim hit⟩
  · exact ⟨gpr s 6,min (gpr s 2).toNat 4096,fun _ hit => hit,fun _ hit => hit⟩
  · exact ⟨0,0,fun _ hit => (Nat.not_lt.mpr hit.1) hit.2,fun _ hit => False.elim hit⟩
  · exact ⟨0,0,fun _ hit => (Nat.not_lt.mpr hit.1) hit.2,fun _ hit => False.elim hit⟩
  · exact ⟨gpr s 6,4,fun _ hit => hit,fun _ hit => hit⟩
  · exact ⟨gpr s 7,8,fun _ hit => hit,fun _ hit => hit⟩
  · exact ⟨gpr s 7,8 * min (gpr s 6).toNat 32,fun _ hit => hit,fun _ hit => hit⟩

private theorem mappedRegion (h : Sample r j 1 s) (req : Request s pc) :
    ∃ x len, OutputRegion r j s x len ∧ Area x len ∧ 0x10000b670 ≤ x.toNat := by
  obtain ⟨x,len,inside,out⟩ := region h req
  by_cases empty : len = 0
  · refine ⟨0x10000c020,0,⟨?_,?_⟩,by unfold Area; decide,by decide⟩
    · intro i hit
      exact (Nat.not_lt.mpr hit.1 hit.2).elim
    · intro z hz
      obtain ⟨i,lt,_⟩ := out z hz
      omega
  have first := req.data _ (inside x.toNat ⟨Nat.le_refl _,by omega⟩)
  have last := req.data _ (inside (x.toNat+len-1) ⟨by omega,by omega⟩)
  have gap : ¬ (x.toNat ≤ 0x100047000 ∧ 0x100047000 < x.toNat+len) := by
    intro middle
    have bad := req.data _ (inside 0x100047000 middle)
    omega
  exact ⟨x,len,⟨inside,out⟩,by unfold Area; omega,by omega⟩

theorem returned (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (h : Sample r j 1 s) (req : Request s pc)
    (start : Issued r 1 j s) (next : Next r.state 1 j l) :
    ProcessResults.Resume r k n ⟨j,l⟩ s (guest r l) pc ∧ Active r l 1 (guest r l) := by
  obtain ⟨x,len,⟨inside,out⟩,area,safe⟩ := mappedRegion h req
  have back := ProcessTools.call_return kernel cov pv lo hi next start.call (stable h req)
  obtain ⟨now,change⟩ := start.resumeOutput back pv lo hi h area safe out
  have here := ProcessTools.guestAt pv (Nat.le_trans lo (Nat.le_of_lt next.order)) hi next.stop
  refine ⟨⟨lo,hi,start.call,next,h,here,now.maps,now.ready,?_,change.widen inside,?_,rfl⟩,now⟩
  · change (r.state l).cpu.RIP = pcAt (pc+2)
    rw [(start.returned back.regs).1,req.ip]
    change pcAt pc + 2 = pcAt (pc+2)
    unfold pcAt
    rw [BitVec.ofNat_add]
    simp [BitVec.add_assoc]
  · intro d lt nz n1 n11
    have a : d.toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
    have b : d.toNat ≠ 1 := fun eq => n1 (BitVec.eq_of_toNat_eq eq)
    have c : d.toNat ≠ 11 := fun eq => n11 (BitVec.eq_of_toNat_eq eq)
    change (r.state l).cpu.GPR[d.toNat] = s.GPR[d.toNat]
    rw [back.regs.gpr _ lt a,ite_eq_right b,ite_eq_right c]
    exact (h.equal.regs.gpr ⟨d.toNat,lt⟩).symm

end Visits

theorem parentReturns : ParentReturns := by
  intro r k n kernel cov pv j l s pc lo hi active req call next
  have lt := Nat.lt_of_lt_of_le next.order hi
  rcases Visits.issue kernel cov pv lo lt active req with ⟨miss,_⟩ | start
  · exact (miss call).elim
  exact ⟨_,Visits.returned kernel cov pv lo hi active.toSample req start next⟩

end Harness.Proofs.ProcessWorkspace
