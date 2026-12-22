import Harness.Proofs.ProcessServiceLaunch
import Harness.Proofs.ProcessScrubSuspended
import Harness.Proofs.ProcessScrubSteps
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Harness.Spec.Headline (serviceUser)
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport (Boundary)
open JobChannel.Startup
open Kernel.Spec.Machine Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Call Away nr output Buffer)
open Kernel.Spec.Layout
open X86.Machine (PhysicalMemory)

open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {i : Nat} {s : SlotCPU} {ptr x : Word} {n len : Nat}

theorem WriteArea.disjoint (safe : WriteArea ptr n) (bound : len ≤ n)
    (h : Boundary r i s) (secret : Code.sensitive x.toNat) :
    ¬ Buffer (r.state i) 0 ptr.toNat len (Slot.phys x) := by
  rintro ⟨d,lt,addr⟩
  have inside := Nat.lt_of_lt_of_le lt bound
  have live := safe.1 d inside
  have eq := Slot.ProcessLaunch.userByteAddress_unique (h.mapped _ live) addr
  have position := congrArg BitVec.toNat eq
  have lo : 0x100000000 ≤ ptr.toNat + d := live.1
  have hi : ptr.toNat + d < 0x104000000 := live.2.1
  change (0x100de79a4 ≤ x.toNat ∧ x.toNat < 0x100de7db0) ∨
    (0x103ef0000 ≤ x.toNat ∧ x.toNat < 0x103ef1000) at secret
  have same : ptr.toNat + d = x.toNat := by
    change (c6iMetalLayout.slotBase 0 + BitVec.ofNat 64 (ptr.toNat+d-0x100000000)).toNat =
      (BitVec.ofNat 64 (0xbc0000000 + (x.toNat-0x100000000))).toNat at position
    rw [show c6iMetalLayout.slotBase 0 = BitVec.ofNat 64 0xbc0000000 from rfl,
      ← BitVec.ofNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at position
    omega
  apply safe.2.byte inside
  rw [Window.advanced safe.1 (Nat.le_of_lt inside),same]
  exact secret

theorem Destinations.disjoint (safe : Destinations s) (h : Boundary r i s)
    (number : nr r.state i ∈ [0,1,25,32,33,34,35]) (secret : Code.sensitive x.toNat) :
    ¬ output (r.state i) 0 (Slot.phys x) := by
  have arg (n : Nat) (eq : nr r.state i = n) : gpr s 0 = BitVec.ofNat 64 n := by
    have reg : gpr s 0 = (r.state i).cpu.GPR[0] := h.agree.regs.gpr ⟨0,by decide⟩
    have value : (gpr s 0).toNat = n := (congrArg BitVec.toNat reg).trans eq
    apply BitVec.eq_of_toNat_eq
    rw [← value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (gpr s 0).isLt]
  have a : gpr s 7 = (r.state i).cpu.GPR[7] := h.agree.regs.gpr ⟨7,by decide⟩
  have b : gpr s 6 = (r.state i).cpu.GPR[6] := h.agree.regs.gpr ⟨6,by decide⟩
  have c : gpr s 2 = (r.state i).cpu.GPR[2] := h.agree.regs.gpr ⟨2,by decide⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases number with eq | eq | eq | eq | eq | eq | eq <;>
    unfold nr at eq <;> simp only [output,eq,← a,← b,← c,not_false_eq_true]
  · exact (safe.1 (arg 0 eq)).disjoint (Nat.min_le_left _ _) h secret
  · exact (safe.2.1 (arg 32 eq)).disjoint (Nat.le_refl _) h secret
  · exact (safe.2.2 (.inl (arg 33 eq))).disjoint (Nat.min_le_left _ _) h secret
  · exact (safe.2.2 (.inr (arg 35 eq))).disjoint (Nat.le_refl _) h secret

theorem gapWrites (frame : SuspendedBytes) (calls : Issued) : GapWrites := by
  intro r ed pin k t first kt cov lib a ka _ page i j ai ij jt here left gap
  have ki := Nat.le_trans ka (Nat.le_of_lt ai)
  have user : User r.state i 0 := ServiceObservable.serviceUser_iff.mp here
  have absent (l) (off : serviceUser r l = false) : ¬ User r.state l 0 := by
    intro yes
    exact Bool.false_ne_true (off.symm.trans (ServiceObservable.serviceUser_iff.mpr yes))
  obtain ⟨permitted,issued⟩ := calls r ed pin k t first kt cov lib i ki
    (Nat.lt_of_lt_of_le ij jt) user
  have allowed := permitted a ka ai page
  have bytes := frame r ed pin k j first (Nat.le_trans ki (Nat.le_of_lt ij)) (cov.mono jt)
    (lib.mono jt) i ki ij user (absent _ left) (fun l il lj => absent _ (gap l il lj)) allowed
  intro x secret
  have area : Slot.Area x 1 := by
    change (0x100de79a4 ≤ x.toNat ∧ x.toNat < 0x100de7db0) ∨
      (0x103ef0000 ≤ x.toNat ∧ x.toNat < 0x103ef1000) at secret
    unfold Slot.Area
    omega
  have region : (c6iMetalLayout.slotRange 0).contains (Slot.phys x) := by
    change 0xbc0000000 ≤ (BitVec.ofNat 64 (0xbc0000000 + (x.toNat - 0x100000000))).toNat ∧
      (BitVec.ofNat 64 (0xbc0000000 + (x.toNat - 0x100000000))).toNat < 0xbc0000000 + 2^32
    rw [BitVec.toNat_ofNat]
    unfold Slot.Area at area
    omega
  have project (l : Nat) : PhysicalMemory.read (slotCpu r l).external x =
      PhysicalMemory.read (r.state l).cpu.external (Slot.phys x) := by
    have eq := Slot.inSlot (slotCpu r l).external area (Nat.zero_lt_succ 0)
    simp only [JobChannel.CoreTransfer.bump,BitVec.add_zero] at eq
    exact eq
  rw [project,project]
  apply bytes _ region
  intro call
  obtain ⟨_,boundary,safe⟩ := issued call
  exact safe.disjoint boundary (allowed call) secret

end Harness.Proofs.ProcessScrub
