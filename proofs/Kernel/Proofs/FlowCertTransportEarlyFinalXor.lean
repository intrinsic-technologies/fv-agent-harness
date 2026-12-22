import Kernel.Proofs.FlowCertTransportEarlyPageChecks
import Kernel.Proofs.ConsoleRunClearRegs
import Kernel.Proofs.FlowCertTransportEarlyTimed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Borrow NicExec
open Kernel.Proofs.Registry Console Console.Payload
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {z b a c t f : PlatformState} {i j k l r s n count : Nat} {up : Bool}
  {d : ByteArray} {R : Resume.Post}

theorem finalXor (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (ip : b.cpu.RIP = 0x208c47) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 1 i b (Last w e sig i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ Matches (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
      ∀ stop, Wipe.Timing sig k (Resume.Pending a) 1 stop →
        Wipe.Timing sig i (Resume.Pending b) 1 stop)
    ⟨pre,.refl _,.refl _,fun _ time => time⟩ ?_ ?_
  · rintro k a le path ⟨ha,mt,fr,time⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun hit => blocked ⟨hit,raised.cpu.free,raised.cpu.run.movss⟩
    have here : a.cpu.RIP = 0x208c47 := mt.pc.trans ip
    obtain ⟨c,o,wit,post,carry⟩ := Live.measure ha ip208c47 here trivial clear
    have chk := guardedIssue ip208c47 wit mt trivial (fun _ => .nil)
    have no : OutsideEntry a.cpu.RIP := by rw [here]; unfold OutsideEntry; decide
    have budget : Frame BudgetBytes a.cpu.external c.cpu.external := by
      have out := wit.resultFrom ip208c47 mt trivial
      intro p hp
      have ok := BudgetBytes.input hp
      exact (out.mem p ok).trans (mt.mem p ok).symm
    exact ⟨c,o,wit.edge,⟨⟨chk,no.1⟩,no.2,budget⟩,
      ⟨post,fun hit => clear (carry hit),time _ (.ordinary clear carry .done),
        stableResult ip208c47 wit mt trivial fr,k,a,o,le,rfl,
        path.map (fun _ _ _ _ _ h => h.logged),mt,wit⟩,carry⟩
  · rintro k a _ _ ⟨ha,mt,fr,time⟩ go
    have here : a.cpu.RIP = 0x208c47 := mt.pc.trans ip
    obtain ⟨d,c,o,r,t⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ ip208c47.bytes.1) ha.precise ha.dma ha.bar go
    have no : OutsideEntry a.cpu.RIP := by rw [here]; unfold OutsideEntry; decide
    exact ⟨_,c,Kept.detour ha t no ⟨.enter ha t,.enter t.trip.delivery⟩
        ⟨.leave t,.leave t.trip.restore⟩,
      ⟨ha.resume t,mt.trans (Live.resumeMatches t),fr.trans t.trip.restore.frame,
        fun stop next => time stop (.interrupt go t.pending next (by decide))⟩,t.consumes⟩

theorem eraseRegs (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (ip : b.cpu.RIP = 0x208c33) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 9 i b (Cleaned w e sig i b) := by
  have cert := Early.Checked.Console.Payload.clearEight (x := view b) ip
  apply (Install.timed (sig := sig) (i := i) he pre cert).bind (m := 1)
  intro k a first
  obtain ⟨y,out,mt,_⟩ := first.final
  have last := finalXor (sig := sig) (i := k) he first.ready (mt.pc.trans out.pc)
  exact last.weaken fun post => cleaned first post

end Kernel.Proofs.Direct.NetRun.Early.Install
