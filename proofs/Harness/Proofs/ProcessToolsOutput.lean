import Harness.Proofs.ProcessToolsIssue
import Harness.Proofs.ProcessToolsData

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView (Buffer Next)
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l size : Nat} {s : CPU} {x v : BitVec 64}

private theorem buffer_window (maps : Mappings (r.state j) 1)
    (area : Area x size) (live : Window.IsMapped pages v.toNat)
    (out : Buffer (r.state j) 1 x.toNat size (KernelRamfs.userByte 1 v 0)) :
    SpanAt x size v.toNat := by
  obtain ⟨i,hi,walk⟩ := out
  have low := mapArea area i hi
  have high : x.toNat+i < 2^32+2^26 := low.2.1
  have addr := bump_nat x i (by omega)
  have mapped : Window.IsMapped pages (bump x i).toNat := by rwa [addr]
  rw [← addr] at walk
  have eq := physical walk (maps _ mapped)
  rw [← phys_eq,← phys_eq] at eq
  have same : v = bump x i :=
    Window.unique_byte (a := home) (live := pages)
      (Window.translates.mpr ⟨live,eq⟩) (Window.translates.mpr ⟨mapped,rfl⟩)
  rw [same,SpanAt,addr]
  omega

private theorem outside_window (live : ¬ Window.IsMapped pages v.toNat) (m : Mem) :
    PhysicalMemory.read m v = none := by
  have off : (Window.view home pages).vaToPa v = none := by
    simp [Window.view,live]
  simp [PhysicalMemory.read,off]

private theorem keep_input (ret : CallReturn r 1 j l) (h : Sample r j 1 s)
    (here : At r l 1 (guest r l)) (area : Area x size)
    (out : ∀ a, ProcessView.output (r.state j) 1 a → Buffer (r.state j) 1 x.toNat size a)
    (v : BitVec 64) (off : ¬ SpanAt x size v.toNat) :
    PhysicalMemory.read (guest r l).external v = PhysicalMemory.read s.external v := by
  by_cases live : Window.IsMapped pages v.toNat
  · have eq := ret.frame.bytes _ (userByteAddress_in_slot (h.maps v live))
      (fun mem => off (buffer_window h.maps area live (out _ mem)))
    exact (here.ram v live).symm.trans (eq.trans (h.project.ram v live))
  rw [outside_window live,outside_window live]

theorem CallReturn.changed (ret : CallReturn r 1 j l)
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (h : Sample r j 1 s)
    (area : Area x size) (safe : 0x10000b670 ≤ x.toNat)
    (out : ∀ a, ProcessView.output (r.state j) 1 a → Buffer (r.state j) 1 x.toNat size a) :
    Changed s.external (guest r l).external (SpanAt x size) := by
  have low := Nat.le_trans lo (Nat.le_of_lt ret.next.order)
  have here := guestAt pv low hi ret.next.stop
  have keep := keep_input ret h here area out
  refine Changed.of_span keep (by unfold Area at area; omega) ?_
  intro _ a len ok
  refine ⟨mapArea ok,?_⟩
  intro i bound
  have live : Window.IsMapped pages (bump a i).toNat := by
    have upper : a.toNat+i < 2^32+2^26 := (mapArea ok i bound).2.1
    rw [bump_nat a i (by omega)]
    exact mapArea ok i bound
  change (PhysicalMemory.read (guest r l).external (bump a i)).isSome
  rw [← here.ram _ live]
  exact pv.backed 1 l low hi ret.next.stop _
    (userByteAddress_in_slot ((h.maps.frame ret.frame) _ live))

theorem Issued.resumeOutput (issue : Issued r 1 j s) (ret : CallReturn r 1 j l)
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (h : Sample r j 1 s)
    (area : Area x size) (safe : 0x10000b670 ≤ x.toNat)
    (out : ∀ a, ProcessView.output (r.state j) 1 a → Buffer (r.state j) 1 x.toNat size a) :
    Active r l 1 (guest r l) ∧ Changed s.external (guest r l).external (SpanAt x size) := by
  have here := guestAt pv (Nat.le_trans lo (Nat.le_of_lt ret.next.order)) hi ret.next.stop
  let t : CPU := { Virtual.initial home pages (fsRam r l) (Vector.replicate 16 0) (r.state l).cpu.RIP
                    with GPR := (r.state l).cpu.GPR }
  have ready : ReadyToStep t :=
    (Virtual.initial_ready home pages (fsRam r l) (Vector.replicate 16 0)
      (r.state l).cpu.RIP).of_fixedPart rfl rfl
  have now : At r l 1 t := ⟨here.user,here.root,rfl,rfl,here.ram⟩
  have sample := sample_of_resume now ret.next.stop (h.maps.frame ret.frame) ready
    (issue.returned ret.regs).2
  exact ⟨⟨sample,ret.clear⟩,ret.changed pv lo hi h area safe out⟩

end JobChannel.HTTPS.Agent.ProcessTools
