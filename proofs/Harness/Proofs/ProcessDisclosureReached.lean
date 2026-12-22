import Harness.Proofs.ProcessDisclosureActive

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Away pid)
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime ToolsShared
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i birth a j : Nat} {q : Fin 16} {s u : CPU}

structure AtClose (r : KernelRun) (q : Fin 16) (a j : Nat) (s u : CPU) : Prop where
  here : Active r j q u
  ip : u.RIP = pcAt 0x20a3
  mem : u.external = s.external
  regs : gpr u = setReg (setReg (gpr (childGuest s r a)) 7 2) 0 5
  bp : gpr u 5 = gpr s 5
  sp : gpr u 4 = gpr s 4
  number : (r.state j).cpu.GPR[0] = 5
  argument : (r.state j).cpu.GPR[7] = 2

theorem AtClose.writer (atCall : AtClose r q a j s u)
    (wr : memLoad s.external (gpr s 5 + (-0x2c#64)) 32 = 3) :
    memLoad u.external (gpr u 5 + (-0x2c#64)) 32 = 3 := by
  rw [atCall.mem,atCall.bp]
  exact wr

private theorem resumeGpr (s : CPU) (r : KernelRun) (a : Nat) :
    gpr (withVectors s r a) = gpr s := by
  funext reg
  have same : (withVectors s r a).GPR = s.GPR := by simp only [withVectors]
  unfold gpr
  exact Operand.read_reg_of_gpr_eq (n := 64) (s := withVectors s r a) (t := s) same reg

private theorem firstStack (parent : ParentAtFork r i s) (fork : ForkView r i q a) :
    gpr (childGuest s r a) 4 = gpr s 4 := by
  change (r.state a).cpu.GPR[4] = s.GPR[4]
  rw [fork.1.gpr 4 (by decide) (by decide),parent.here.regs]
  rfl

private theorem closeFrame {x : CPU}
    (regs : gpr u = setReg (setReg (gpr x) 7 2) 0 5) :
    gpr u 5 = gpr x 5 ∧ gpr u 4 = gpr x 4 := by
  rw [regs]
  exact ⟨rfl,rfl⟩

private theorem closeFromSample {x : CPU}
    (steps : ChildSteps r k n q (fun tick => Active r tick q))
    (init : InitialCall r birth q j) (hi : j < k+n)
    (held : ∀ v, birth < v → v ≤ j → pid r.state v q = pid r.state j q)
    (lower : k ≤ a) (lt : birth < a) (le : a ≤ j)
    (live : Active r a q x) (start : ForkReturn x)
    (copy : x.external = s.external) (same : gpr x = gpr (childGuest s r a))
    (bp : gpr (childGuest s r a) 5 = gpr s 5)
    (sp : gpr (childGuest s r a) 4 = gpr s 4) :
    ∃ u, AtClose r q a j s u := by
  obtain ⟨u,atCall,ip,mem,regs,nr,fd⟩ :=
    steps.closed (s := x) init hi held lower lt le live start
  rw [same] at regs
  have frame := closeFrame (x := childGuest s r a) (u := u) regs
  exact ⟨u,atCall,ip,mem.trans copy,regs,frame.1.trans bp,frame.2.trans sp,nr,fd⟩

theorem ParentAtFork.reachClose (parent : ParentAtFork r i s)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : Follows r k n q)
    (lo : k ≤ i) (visit : User r.state i 1) (ap : ProcessView.Files.Applied r.state i birth)
    (lt : birth < a) (le : a ≤ j) (user : User r.state a q) (away : Away r.state q birth a)
    (fork : ForkView r i q a) (hi : j < k+n) (init : InitialCall r birth q j)
    (held : ∀ v, birth < v → v ≤ j → pid r.state v q = pid r.state j q) :
    ∃ u, AtClose r q a j s u := by
  have upper := Nat.le_trans le (Nat.le_of_lt hi)
  have earlier := Nat.lt_trans ap.order lt
  obtain ⟨maps,here,ok,bp⟩ := parent.first pv lo visit earlier upper user fork
  have clear := firstClear cov q i birth a lo ap visit lt upper user away
  have sample := activateReturn (s := childGuest s r a) user maps here ok fork.1 clear
  have copy : (withVectors (childGuest s r a) r a).external = s.external := by
    simp only [withVectors,childGuest]
  exact closeFromSample (s := s) (x := withVectors (childGuest s r a) r a)
    (activeSteps kernel cov pv follow) init hi held (Nat.le_trans lo (Nat.le_of_lt earlier))
    lt le sample.1 sample.2 copy (resumeGpr (childGuest s r a) r a) bp (firstStack parent fork)

end Harness.Proofs.ProcessDisclosure.Capture
