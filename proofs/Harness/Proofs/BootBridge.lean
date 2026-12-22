import Harness.Proofs.FdConfinement
import Harness.Spec.Platform.BootDevice
import Harness.Proofs.SpecSupport.Platform.Charged
import Harness.Spec.Startup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime Kernel.Spec.Execution Kernel.Spec.Layout

structure InitialAuthority (m : Ram) : Prop where
  network : ∀ i, cap m i = 1 ↔ i.val = 0
  tools : ∀ i, state m i = 1 ∧ files m i = 1 ∧ fork m i = 1 ↔ i.val = 1
  core : cap m 2 = 0 ∧ files m 2 = 0 ∧ fork m 2 = 0 ∧
    ∀ fd, handle m 2 fd = (port 2 fd.val).map marked
  free : ∀ i, 3 ≤ i.val → state m i = 0 ∧ cap m i = 0

private theorem initialAuthority {m : Ram} (h : Open m) : InitialAuthority m := by
  constructor
  · intro i
    rw [h.net]
    by_cases zero : i.val = 0 <;> simp [zero]
  · intro i
    rw [h.live]
    by_cases live : i.val < 3
    · obtain ⟨fs,fr⟩ := h.workspace i live
      rw [ite_eq_left live,fs,fr]
      by_cases one : i.val = 1 <;> simp [one]
    · have ne : i.val ≠ 1 := by omega
      simp [live,ne]
  · exact ⟨h.net 2,(h.workspace 2 (by decide)).1,(h.workspace 2 (by decide)).2,h.marks 2⟩
  · intro i lo
    rw [h.live,h.net,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨rfl,rfl⟩

structure FirstCutBundle (r : KernelRun) (k : Nat) (out : NicResult) : Prop
    extends Page.Entered r k out where
  first : First cuts r k out
  confined : Low.Channel.ConfinedFds (r.state k).cpu.external
  reset : Device.Attached (r.state 0) (Device.Boot.reset r.world)
  transport : Transport.initialTopology KernelLinkMap.pinned r.state k
  masks : InitialAuthority (r.state k).cpu.external
  empty : ∀ lane, Pipes.sent r k 0 lane = [] ∧ Pipes.taken r k 0 lane = [] ∧
    (Pipes.slot r k 0 lane).buffer.used = 0
  user : (r.state k).cpu.CPL = 3

variable {r : KernelRun} {k n : Nat} {out : NicResult}

theorem firstCutBundle_of_first (h : First cuts r k out) : FirstCutBundle r k out := by
  have entry := Page.atEntry h
  refine ⟨entry,h,Low.Channel.confinedFds_atFirst h,Device.Boot.launch r,
    RoleGates.initialOfFirst h,initialAuthority entry.ready,?_,h.1⟩
  intro lane
  have size := (Pipes.initial entry.ready lane).1.size rfl
  simp only [Pipes.empty,List.length_nil,Nat.zero_add] at size
  exact ⟨rfl,rfl,size.symm⟩

end JobChannel.HTTPS.Agent
