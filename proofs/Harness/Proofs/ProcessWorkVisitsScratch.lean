import Harness.Proofs.ProcessWorkVisitsIsolationSpec
import Harness.Proofs.ProcessWorkOpenCalls
import Harness.Proofs.ProcessToolFds
import Harness.Proofs.ProcessToolHandles
import Harness.Proofs.ProcessResultsSpec
import Kernel.Proofs.ProcessDescriptorsPhysical
import Kernel.Proofs.ProcessFilesOpenResult
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.Visits
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessDescriptors (bound Bound Rebinds)
open ProcessToolFiles (OpenHistory NoRebind file_not_pipe pipe_fd)

variable {r : KernelRun} {k n h l j : Nat}

def Separated (r : KernelRun) (j : Nat) : Prop :=
  ∀ d : Fin 32, d.val < 2 →
    (ramReadU16 (r.state j).cpu.external (Transport.fdAddr link 1 2)).toNat ≠
      Transport.endpoint 1 d.val

theorem endpoint_ne_zero (d : Fin 32) (small : d.val < 2) :
    Transport.endpoint 1 d.val ≠ 0 := by
  rcases (show d.val = 0 ∨ d.val = 1 by omega) with eq | eq <;> rw [eq] <;> decide

theorem resumedEarlier (hi : l ≤ k+n) (step : Next r.state 1 h l)
    (call : Call large r.state 1 h) : h < k+(n-1) := by
  have different : h+1 ≠ l := by
    intro eq
    have zero := call.2.2.1
    rw [eq,step.stop.1] at zero
    contradiction
  have lt := step.order
  omega

private theorem keptBoot (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (calls : ScratchCalls r k (n-1)) (vacant : AllocationVacancy r k (n-1))
    (lo : k ≤ h) (hi : l ≤ k+n) (step : Next r.state 1 h l)
    (call : Call large r.state 1 h) (alloc : nr r.state h ∈ [4,27])
    (d : Fin 32) (small : d.val < 2) : Bound r.state 1 l d := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have lt := resumedEarlier hi step call
  have earlier : AllocationVacancy r k (h-k) := by
    intro u low high
    exact vacant u low (by omega)
  apply bound boot (cov.mono hi) step.stop (endpoint_ne_zero d small)
  intro t before prev _
  change ¬ Rebinds (r.state t) d.val
  rw [pin_eq_pinned] at prev
  rcases Nat.lt_trichotomy t h with early | rfl | late
  · have low : k ≤ t := Nat.le_of_not_lt fun bad => first.2 t bad prev.1
    obtain ⟨safe,close,_⟩ := calls h lo lt call alloc earlier t low early prev
    simp only [List.mem_cons,List.not_mem_nil,or_false,nr] at safe
    unfold nr at close
    unfold Rebinds
    by_cases closed : (r.state t).cpu.GPR[0].toNat = 5
    · rw [closed]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le small (close closed))
    intro rebind
    split at rebind <;> first | contradiction | omega
  · unfold Rebinds
    unfold nr at alloc
    rcases List.mem_cons.mp alloc with code | code
    · rw [code]; exact id
    · rw [List.mem_singleton.mp code]; exact id
  · exact (step.away t late before ⟨prev.1,prev.2.1⟩).elim

theorem openedFile (cov : r.Covered (k+n))
    (history : Files.History large r.state k (k+n)) (kept : OpenHistory r k (k+n))
    (lo : k ≤ h) (hi : l ≤ k+n) (step : Next r.state 1 h l)
    (call : Call large r.state 1 h) (code : nr r.state h = 4) (pair : ScratchPair r h)
    (ok : 0 ≤ (r.state l).cpu.GPR[0].toInt) : ¬ ToolIO.PipeFd (r.state l) 1 2 := by
  have number : Files.Number (r.state h) 1 := by
    left
    change nr r.state h ∈ _
    rw [code]
    decide
  obtain ⟨t,lt,applied,ret,_⟩ := history.returned 1 h l lo hi call number step
  rw [ret] at ok
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have enter : Call pin r.state 1 h := by rw [pin_eq_pinned]; exact call
  obtain ⟨two,o,u,file,_⟩ := Kernel.Proofs.Direct.ProcessFiles.openTwo boot
    (cov.mono (Nat.le_trans (Nat.le_of_lt lt) hi)) enter code
    ⟨pair.1,pair.2.1,pair.2.2.1⟩ applied ok
  have quiet : NoRebind r t l := by
    intro m low high issue
    exact (step.away m (Nat.lt_of_lt_of_le applied.order low) high ⟨issue.1,issue.2.1⟩).elim
  have atL := kept h t l lo lt hi call (BitVec.eq_of_toNat_eq code)
    applied ok step.stop step.same.symm quiet
  change (r.state t).cpu.GPR[0] = 2 at two
  rw [two] at atL
  exact file_not_pipe (atL o u file l (Nat.le_of_lt lt) (Nat.le_refl _)).1

theorem allocated (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (calls : ScratchCalls r k (n-1)) (vacant : AllocationVacancy r k (n-1))
    (lo : k ≤ h) (hi : l ≤ k+n) (step : Next r.state 1 h l)
    (call : Call large r.state 1 h) (alloc : nr r.state h ∈ [4,27])
    (result : (¬ ToolIO.PipeFd (r.state l) 1 2) ∨
      ∃ row, ResultIO.Created r ⟨h,l⟩ row) : Separated r l := by
  intro d small eq
  obtain ⟨p,write,idx,boot,o,num,desc,kind,obj⟩ :=
    keptBoot cov first calls vacant lo hi step call alloc d small
  have duplicate : descriptor (r.state l) 1 2 o :=
    ⟨eq.trans (idx.symm.trans (congrArg (fun x => x + 1) num.symm)),desc.2⟩
  rcases result with file | ⟨row,created⟩
  · apply file
    apply pipe_fd (f := 2) rfl duplicate
    rw [kind]
    cases write <;> decide
  obtain ⟨_,_,free,_,reader,_⟩ := created
  obtain ⟨f,g,fd,entry,_,rowObj⟩ := reader
  have same : f = 2 := Fin.ext fd
  subst f
  have matchDesc : g = o := Fin.ext (Nat.add_right_cancel (entry.1.symm.trans duplicate.1))
  subst g
  change (ramReadU32 (r.state l).cpu.external (Transport.openFileAddr link o.val + 8)).toNat =
    row.val at rowObj
  have rowEq : row.val = p.val := rowObj.symm.trans obj
  obtain ⟨_,start,_,init,busy⟩ := boot
  have before : start ≤ k := Nat.le_of_not_lt fun bad => init.2 k bad first.1
  have full := busy h (Nat.le_trans before lo) (Nat.le_of_lt step.order)
  change (ramReadU32 (r.state h).cpu.external (Transport.pipeAddr link row.val + 0)).toNat = 0 at free
  have addr : Transport.pipeAddr link row.val + 0 = Transport.pipeAddr link row.val :=
    BitVec.add_zero _
  rw [addr,rowEq,full] at free
  exact (by decide : (1 : UInt32).toNat ≠ 0) free

end Harness.Proofs.ProcessWorkspace.Visits
