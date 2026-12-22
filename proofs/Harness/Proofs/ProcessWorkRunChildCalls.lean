import Harness.Proofs.ProcessWorkRunChildWriters

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (link)
open ChildCreate (Binding)
open JobChannel.HTTPS.Agent Harness.Spec.Runtime Harness.Spec.Headline
open ToolIO (PipeFd FileNumber NoNetwork)
open ToolsShared
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {q row : Fin 16} {b h : Nat} {d : BitVec 64} {a : Tools.Action}

theorem toPipeFd {x : PlatformState} {fd : Nat} {write : Bool}
    (pipe : Binding x q fd row write) : PipeFd x q fd := by
  obtain ⟨f,o,eq,desc,kind,_⟩ := pipe
  refine ⟨f,o,eq.symm,desc,?_⟩
  change (ramReadU32 _ (Transport.openFileAddr link o.val + 4)).toNat ∈ [3,4]
  rw [kind]
  cases write <;> decide

theorem nonPoll {x : PlatformState} (q : Fin 16)
    (ok : x.cpu.GPR[0] ∈ ([1,5,23,25,28] : List (BitVec 64))) : NoNetwork x q := by
  have bound : x.cpu.GPR[0] ≠ 34 ∧ x.cpu.GPR[0] ≠ 35 ∧ x.cpu.GPR[0] ≠ 30 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with h|h|h|h|h <;> rw [h] <;> decide
  obtain ⟨a,b,c⟩ := bound
  exact ⟨a,b,fun h => (c h).elim⟩

def NonFile (r : KernelRun) (q : Fin 16) (h : Nat) : Prop :=
  NoNetwork (r.state h) q ∧ ¬ FileNumber (r.state h) q

theorem ordinary {x : PlatformState}
    (num : x.cpu.GPR[0] ∈ ([1,5,25,28,30] : List (BitVec 64)))
    (src : x.cpu.GPR[0] ∈ ([1,5,28] : List (BitVec 64)) → PipeFd x q x.cpu.GPR[7].toNat)
    (dst : x.cpu.GPR[0] = 28 →
      ∀ o u, ¬ ProcessView.Files.File x q x.cpu.GPR[6].toNat o u) :
    ¬ FileNumber x q := by
  have numbers : ∀ n ∈ ([1,5,25,28,30] : List Nat),
      ¬ (4 ≤ n ∧ n ≤ 17 ∧ n ≠ 5) ∧ n ∉ [22,23] ∧
      (n ∈ [0,1,2,3,5,28,29] → n = 1 ∨ n = 5 ∨ n = 28) := by decide
  have yes : x.cpu.GPR[0].toNat ∈ [1,5,25,28,30] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at num
    rcases num with a|a|a|a|a <;> rw [a] <;> decide
  obtain ⟨small,special,source⟩ := numbers _ yes
  intro file
  rcases file with range | pair | ⟨fd,missing⟩ | ⟨dup,o,u,prior⟩
  · exact small range
  · exact special pair
  · apply missing
    apply src
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases source fd with a|a|a
    · exact .inl (BitVec.eq_of_toNat_eq a)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq a))
    exact .inr (.inr (BitVec.eq_of_toNat_eq a))
  exact dst (BitVec.eq_of_toNat_eq dup) o u prior

theorem Close.nonFile {w : Bool} (shut : Close r q h d)
    (pipe : Binding (r.state h) q d.toNat row w) : NonFile r q h := by
  refine ⟨nonPoll _ (by rw [shut.number]; decide),ordinary
    (by rw [shut.number]; decide) (fun _ => ?_) ?_⟩
  · rw [shut.fd]
    exact toPipeFd pipe
  · rw [shut.number]
    intro eq
    exact False.elim ((by decide : (5 : BitVec 64) ≠ 28) eq)

theorem Dup.nonFile {f : Fin 32} (dup : Dup r q h d) (dst : f.val = d.toNat)
    (writer : Binding (r.state h) q 3 row true)
    (empty : FsRun.number (r.state h).cpu.external q f = 0) : NonFile r q h := by
  refine ⟨nonPoll _ (by rw [dup.number]; decide),ordinary
    (by rw [dup.number]; decide) (fun _ => ?_) ?_⟩
  · rw [dup.fd]
    exact toPipeFd writer
  intro _ o u prior
  obtain ⟨⟨g,eq,desc⟩,_⟩ := prior
  rw [dup.dest,← dst] at eq
  have same : g = f := Fin.ext eq
  subst g
  exact Nat.succ_ne_zero o.val (desc.1.symm.trans empty)

theorem Stage.classify {P : Prop} (stage : Stage r q b h a) (w : ChildSlots r q row b h)
    (reader : Binding (r.state b) q 2 row false)
    (other : NonFile r q h → P)
    (exec : ∀ {j : Nat} {s : CPU}, Wired r q b j → Visit r q b h j s →
      ProcessTools.Issued r q j s → s.RIP = pcAt 0x2141 → gpr s 0 = 23 →
      gpr s 7 = 0x10000317f → Vectors s a → ProcessResults.StackRoom s → 0x103ef0408 ≤ (stackPtr s).toNat →
      gpr s 5 = stackPtr s + 0xc0 → Binding (r.state j) q 1 row true → P) : P := by
  cases stage with
  | quit num =>
    apply other
    refine ⟨nonPoll _ (by rw [num]; decide),ordinary (by rw [num]; decide) ?_ ?_⟩
    · intro mem
      rw [num] at mem
      exact False.elim ((by decide : (25 : BitVec 64) ∉ ([1,5,28] : List (BitVec 64))) mem)
    · intro eq
      rw [num] at eq
      exact False.elim ((by decide : (25 : BitVec 64) ≠ 28) eq)
  | reader eq close =>
    subst b
    exact other (close.nonFile reader)
  | out shut dup =>
    obtain ⟨writer,empty,_⟩ := w.afterReader shut
    exact other (dup.nonFile (f := 1) rfl writer empty)
  | err out dup =>
    obtain ⟨writer,_,empty⟩ := w.afterStdout out
    exact other (dup.nonFile (f := 2) rfl writer empty)
  | writer err close =>
    exact other (close.nonFile (w.afterStderr err).1)
  | exec wired v issue ip num file vec room low bp =>
    exact exec wired v issue ip num file vec room low bp
      ((w.untilCall v.hi issue.call).atExec wired).1

end Harness.Proofs.ProcessWorkRun.Child
