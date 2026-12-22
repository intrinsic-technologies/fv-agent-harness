import Harness.Proofs.ProcessCoreReady
import Harness.Proofs.ControllerTransferTrace
import Harness.Proofs.ProcessCore

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PageTable Kernel.Spec.Elf Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Controller.Slot2 JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {ed : Edition} {k n j : Nat}

theorem launch_image (view : CoreView r k n)
    (elf : r.world.elfController = Built.image ed) :
    InitialWindow (r.state k).cpu.external 2 (Built.image ed) ∧
    ProcessView.Loaded (r.state k).cpu.external 2 (Built.image ed) := by
  rw [←elf]
  exact ⟨view.launch.window 2 (by decide),view.launch.loaded 2 (by decide)⟩

theorem launch_guest (view : CoreView r k n)
    (elf : r.world.elfController = Built.image ed)
    (hi : j ≤ k+n) (visit : FirstVisit r.state 2 j) :
    let g := guest (r.state k).cpu.external
    Fresh (r.state j) g.RIP 0x103feffc0 ∧
    (∀ i : Nat, (hi : i < 16) → (r.state j).cpu.GPR[i]'(by omega) = g.GPR[i]'(by omega)) ∧
    (∀ v : BitVec 64, Window.IsMapped Slot2.pages v.toNat →
      userByteAddress (r.state j).cpu.external 2 v.toNat true (Window.base Core.home v.toNat) ∧
      PhysicalMemory.read g.external v =
        PhysicalMemory.read (r.state j).cpu.external (Window.base Core.home v.toNat)) := by
  obtain ⟨win,_⟩ := launch_image view elf
  obtain ⟨init,kept⟩ := view.launch.initial 2 (by decide) j hi visit
  have file := Built.file ed
  have ip : BitVec.ofNat 64 (elfEntry r.world.elfController) = Startup.entry := by
    rw [elf,elfEntry,file.image.2.1]
    rfl
  change Fresh (r.state j) (BitVec.ofNat 64 (elfEntry r.world.elfController)) _ at init
  rw [ip] at init
  refine ⟨init,?_,?_⟩
  · intro i lt
    rw [init.gpr i lt]
    have regs : ∀ i : Fin 16, (if i.val = 4 then 0x103feffc0 else 0 : BitVec 64) =
        (X86.UserProcess.embedGPR Slot3.regs)[i.val]'(Nat.lt_trans i.isLt (by decide : 16 < 32)) := by decide
    exact regs ⟨i,lt⟩
  · intro v hit
    have mapped := (physical_address file.layout win hit).1
    exact ⟨(kept.mappings _ _ _).mp mapped,
      (guest_read _ hit).trans (kept.bytes _ (userByteAddress_in_slot mapped) (by simp)).symm⟩

theorem emits_of_walk {p q : Core.CPU} {log : Pipes.Tape} {signals : List CoreTransfer.Signal}
    (ok : Pipes.Checked r k log n)
    (send : Sending (Built.image ed) ed (Controller.owner ed) p q (Harness.prior []) (Dispatch.initialLeft (Controller.owner ed))
      (Dispatch.transcript (Controller.owner ed) []))
    (walk : Core.Walk log n 0 q signals) :
    Core.Emits r k n (Controller.owner ed) := by
  obtain ⟨last,shadow⟩ := walk.shadow ok rfl (Core.initial r k n signals)
    (Core.Queues.empty _ _ signals)
  have bound := turnLoop (Slot2.controllerCode ed)
    (Parsing.rejectsMalformed (Built.parser ed) (Built.utf ed)) p last Harness.requestAllowance (Budget.initial send.requestSize) send
    (syncedInitial (Pipes.sent r k n .reply) (Pipes.sent r k n .result) signals) shadow.trace
  have same := shadow.cover (Core.initial r k n signals)
  have req : produced last.request = Pipes.sent r k n .request := same .request
  have cmd : produced last.command = Pipes.sent r k n .command := same .command
  simp only [PlanBound,List.nil_append] at bound
  constructor
  · obtain ⟨_,ready,prefixReq⟩ := bound.request
    rw [←req,produced,ready.total]
    exact prefixReq
  · obtain ⟨_,ready,prefixCmd⟩ := bound.command
    rw [←cmd,produced,ready.total]
    exact prefixCmd

end JobChannel.HTTPS.Agent.ProcessCore
