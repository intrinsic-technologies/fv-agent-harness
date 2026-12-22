import Kernel.Proofs.IngressRunLoader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry LoaderBoundary
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z : PlatformState} {k i n q s : Nat} {I : Invariant} {up : Bool} {r : Regs}

theorem Context.handoffHistory (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (hist : MacLog.At w e sig b s)
    (h : LoaderBoundary.AtHandoff w e sig b i a s z)
    (online : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) s up)
    (seg : UserInstr.Segments z.cpu)
    (sys : UserState.System z.cpu) (dbg : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (logs : KeyHandoff.Journals e sig b s) (dev : DmaRun.BootDevice e sig b up s z)
    (lo : s ≤ k) (past : MacLog.PreUser (traceWith e sig b) k) : AtTick w e rx sig b k x y := by
  have hb := ctx.left.initial
  obtain ⟨v,_,_,arr⟩ := h.handoff.parent h.console
  obtain ⟨init,_,_⟩ := h.console.consoleInitial
  have plan := Console.Payload.checkedCall hb arr h.state h.covered
    online hist h.domain
  obtain ⟨j,_,hi,exit,_,_,ticks⟩ := plan.toPrefix.traceBound h.state h.covered (Nat.le_succ_of_le lo)
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · subst j
    have hit := ticks k lo (Nat.lt_succ_self _)
    rw [ctx.left.actual] at hit
    exact (ctx.installerTick pre hit.1 hit.2.raw).2.2
  obtain ⟨_,_,out,svc,_⟩ := exit.resolve_left (Nat.ne_of_lt lt)
  have prior : Console.PreUser (traceWith e sig b) s :=
    fun p hp => past p (Nat.le_trans (Nat.le_of_lt hp) lo)
  have caller := out.caller seg prior svc init h.before logs
  have kept : (traceWith e sig b j).cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by
    rw [out.fields.2.debugctl,dbg]
  exact ctx.scrubThroughStart pre caller out.done.pc (out.tables h.tables) (out.fields.1 sys)
    kept (out.device hb dev) (Nat.le_of_lt_succ lt) past

theorem Context.reportedHistory (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (history : ∀ t, t ≤ k → MacLog.At w e sig b t)
    (exit : BootPair.Reported w e sig b r up q n a i z)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady z)
    (before : PC.Before (traceWith e sig b) i) (prior : UserRun.TableFrame b z)
    (_stage : Frame Console.Staging b.cpu.external z.cpu.external)
    (seg : UserInstr.Segments z.cpu) (logs : KeyHandoff.Journals e sig b i)
    (sys : UserState.System z.cpu) (dbg : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig b up i z)
    (lo : i ≤ k) (past : MacLog.PreUser (traceWith e sig b) k) : AtTick w e rx sig b k x y := by
  have hb := ctx.left.initial
  have pos := exit.done.pos
  have run := launchImage (i := i) (sig := sig) hb exit.kept.roles.loader exit.ready
    exit.done.restored.pc exit.done.restored.sp exit.saved bp exit.kept.roles.memory exit.kept.fs
    exit.kept.dir strings
  have pair := BootPair.planPairedWith (w := w)
    (H := fun _ d => restricted w d.cpu.external) run exit.kept.roles.domain
    (fun _ s mem => Mixed.replay s.1.1.1.1.1.1 mem)
  obtain ⟨j,_,hi,last,_,span,ticks⟩ :=
    pair.toPrefix.traceBound pos.atIndex pos.covered (Nat.le_succ_of_le lo)
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · subst j
    have hit := ticks k lo (Nat.lt_succ_self _)
    rw [ctx.left.actual] at hit
    exact (ctx.loaderTick pre hit.1 hit.2.1.1).2.2
  obtain ⟨arr,mem⟩ := last.resolve_left (Nat.ne_of_lt lt)
  have hand := AtHandoff.ofSpan arr mem exit.kept.staging pos.atIndex pos.covered before prior
    (span.map fun _ _ _ _ _ hit => hit.1.1)
  have online := hand.online exit.ready pos.atIndex pos.covered exit.done.status
  exact ctx.handoffHistory pre (history j (Nat.le_of_lt_succ lt)) hand online
    (hand.segments seg) (hand.fields.1 sys)
    (by rw [hand.fields.2.debugctl,dbg]) (hand.journals logs pos.atIndex) (hand.device hb dev)
    (Nat.le_of_lt_succ lt) past

end Kernel.Proofs.Direct.RunIngress
