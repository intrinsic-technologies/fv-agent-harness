import Kernel.Proofs.FlowCertTransportEarlyHighStep
import Kernel.Proofs.FlowCertTransportEarlyHighJournal
import Kernel.Proofs.ConsoleRunStorePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep
open Console.PageStore
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {b a c : PlatformState} {o : StepObs} {pc next p : Addr} {v : BitVec 8}
  {op : Form}

theorem putByte (act : Operation (view b) pc next p v op)
    (other : pc ≠ FsRun.lm.rxCopyEntryPc) (he : EnvValid c6iMetalLayout e) (pre : HighCert.Ready w e b) :
    Resume.PlanCost e sig (Kept (Checked w e sig)) 1 i b
      (Post w e sig i b next p v) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => HighCert.Ready w e a ∧ HighCert.Matches noneHeld (view b) (view a) ∧
      a.cpu.ES = b.cpu.ES ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
      ∀ stop, Wipe.Timing sig k (Resume.Pending a) 1 stop →
        Wipe.Timing sig i (Resume.Pending b) 1 stop)
    ⟨pre,.refl _,rfl,.refl _,fun _ time => time⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,mt,es,fr,time⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun hit => blocked ⟨hit,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,wit,post,carry⟩ := HighCert.ordinary ha clear act.origin act.ip mt act.guard
    have chk : Checked w e sig k a c o := .issue act wit
    have budget : Frame BudgetBytes a.cpu.external c.cpu.external := by
      apply High.budgetFrame wit
      intro sample
      apply Journal.offCounters
      intro q u hit
      have := Wipe.bounds (act.journal sample hit)
      omega
    have no : OutsideEntry a.cpu.RIP := by
      rw [show a.cpu.RIP = pc from mt.pc.trans act.ip]
      exact ⟨act.skip,other⟩
    exact ⟨c,o,chk.trace.edge,⟨⟨chk,no.1⟩,no.2,budget⟩,
      afterStore act wit post carry es fr time,carry⟩
  · rintro k a _ _ ⟨ha,mt,es,fr,time⟩ go
    have here : a.cpu.RIP = pc := mt.pc.trans act.ip
    obtain ⟨d,c,o,r,t⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ act.site.bytes.1) ha.precise ha.dma ha.bar go
    have no : Registry.PC.skip a := fun eq => act.skip (here.symm.trans eq)
    have resumed := Live.resumeMatches t
    have mem := t.trip.restore.frame
    have rel : HighCert.Matches noneHeld (view a) (view c) :=
      ⟨resumed.pc,resumed.regs,resumed.flags,
        HighCert.Support.frame ha.cpu.world mem (fun _ hp => hp.2.elim)⟩
    have keep := (Handoff.quietES (.leave t)).trans (Handoff.quietES (.enter ha.toReady t))
    exact ⟨_,c,Kept.detour ha.toReady t ⟨no,fun eq => other (here.symm.trans eq)⟩ (.enter ha t) (.leave ha t),
      ⟨ha.resume t,mt.trans rel,keep.trans es,fr.trans mem,
        fun stop next => time stop (.interrupt go t.pending next (by decide))⟩,t.consumes⟩

end Kernel.Proofs.Direct.NetRun.Early.Install.Page
