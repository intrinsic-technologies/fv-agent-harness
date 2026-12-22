import Kernel.Proofs.ConsoleRunStoreOp
import Kernel.Proofs.HighCertScheduled
import Kernel.Proofs.EntryRestoreHandoffMap
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.PageStore
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {b a c : PlatformState} {o : StepObs} {pc next p : Addr} {v : BitVec 8}
  {op : Form}

structure Post (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (next p : Addr) (v : BitVec 8) (j : Nat)
    (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  clear : ¬ Resume.Pending c
  timing : Wipe.Timing sig i (Resume.Pending b) 1 j
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  es : c.cpu.ES = b.cpu.ES
  frame : Frame (Resume.StableByte w) (memStore b.cpu.external p v) c.cpu.external

theorem Post.mapped (h : Post w e sig i b next p v j c) (pre : Handoff.Mapped b) :
    Handoff.Mapped c := by
  have backing {task : Wipe} (pr : task.backed b.cpu.external) : task.backed c.cpu.external := by
    intro q hq
    rw [h.frame _ (Wipe.stable hq h.ready.cpu.world)]
    exact memStore_isSome _ _ _ _ (pr q hq)
  exact ⟨h.es.symm ▸ pre.es,h.flags.symm ▸ pre.df,h.ready.root,h.ready.tables,
    backing pre.page,backing pre.boot⟩

theorem afterStore (act : Operation (view b) pc next p v op)
    (wit : HighCert.Witness noneHeld log w e sig k a c o (view b) pc op)
    (ready : HighCert.Ready w e c) (carry : Resume.Carries sig k a c)
    (es : a.cpu.ES = b.cpu.ES)
    (fr : Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    (time : ∀ stop, Wipe.Timing sig k (Resume.Pending a) 1 stop →
      Wipe.Timing sig i (Resume.Pending b) 1 stop) :
    Post w e sig i b next p v (k+1) c := by
  have result := wit.result HighCert.Policy.none trivial fr
  rw [act.effect] at result
  obtain ⟨_,mt,f⟩ := result
  refine ⟨ready,fun hit => wit.clear (carry hit),time _ (.ordinary wit.clear carry .done),
    mt.pc,mt.regs,mt.flags,?_,f⟩
  obtain ⟨_,issue,svc⟩ := wit.bus
  have raised : (raiseSignal (sig k) a).cpu.ES = a.cpu.ES := by
    rcases sig k with _ | (_ | _) <;> rfl
  exact (congrArg (·.ES) (issue.fixed svc)).trans (raised.trans es)

theorem Operation.plan (act : Operation (view b) pc next p v op)
    (he : EnvValid c6iMetalLayout e) (pre : HighCert.Ready w e b) :
    Resume.PlanCost e sig (Registry.PC.protect (Checked w e sig)) 1 i b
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
    exact ⟨c,o,chk.trace.edge,⟨chk,fun eq => act.skip ((mt.pc.trans act.ip).symm.trans eq)⟩,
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
    exact ⟨_,c,Registry.PC.detour t.trip no (.enter ha t) (.leave ha t),
      ⟨ha.resume t,mt.trans rel,keep.trans es,fr.trans mem,
        fun stop next => time stop (.interrupt go t.pending next (by decide))⟩,t.consumes⟩

end Kernel.Proofs.Direct.Console.PageStore
