import Kernel.Proofs.DmaRunProgress
import Kernel.Proofs.NetRunDestroyHistory
import Kernel.Proofs.DmaRunHistory

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {d z : Ena.Device}
  {s : TraceStates} {o : TraceEvents} {k : Nat} {i : Ena.Input} {ws : List DmaWrite}

theorem owed_same (dma : cfg.dma = c6iMetalLayout.nicDma) (view : adminView z = adminView d)
    (frame : Frame InputByte m n) : z.owedDestroy cfg n = d.owedDestroy cfg m := by
  have base : cfg.dmaBase = 0x1600000 := by rw [Ena.Config.dmaBase,dma]; rfl
  have read (cmd : DestroyCommand) :
      readBytes n (cfg.dmaBase + 0x1000 + cmd.index * 64) 64 =
      readBytes m (cfg.dmaBase + 0x1000 + cmd.index * 64) 64 := by
    apply Service.read_agree
    intro j hj
    apply frame
    left
    have idx : cmd.index ≤ 12 := by cases cmd <;> decide
    rw [base,addr_nat (by omega)]
    omega
  change (adminView z).owedDestroy cfg n = (adminView d).owedDestroy cfg m
  rw [view]
  simp only [Device.owedDestroy,read]

theorem Returned.quiet (h : Returned cfg d m i z ws)
    {tail : Nat} (live : z.ctrl.adminTail = some tail) : Dma.otherWrites ws = [] := by
  rcases h with no | ⟨_,_,_,_,_,_,empty,_⟩
  · exact no
  · rw [empty] at live
    contradiction

theorem AdminHistory.next (h : AdminHistory s o k)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma)
    (config : (s (k+1)).nic.cfg = (s k).nic.cfg)
    (frame : Frame InputByte (s k).cpu.external (s (k+1)).cpu.external)
    (prog : Progress (s k).nic.dev (s (k+1)).nic.dev)
    (offline : Tx.nicOffline KernelLinkMap.pinned (s k) →
      Tx.nicOffline KernelLinkMap.pinned (s (k+1)))
    (quiet : ∀ tail, (s (k+1)).nic.dev.ctrl.adminTail = some tail →
      (s k).cpu.CPL = 3 → Dma.otherWrites (o k).deviceJournal = [])
    (clear : 11 ≤ (s k).nic.dev.adminHead →
      ∀ tail, (s (k+1)).nic.dev.ctrl.adminTail = some tail →
      ∀ cmd : DestroyCommand, ∀ x ∈ (o k).deviceJournal,
        ¬ Dma.within x (enaAcqBase + 64 * cmd.index) 64) :
    AdminHistory s o (k+1) := by
  intro tail live
  have view := prog.pending tail live
  have old : (s (k+1)).nic.dev.ctrl.adminTail = (s k).nic.dev.ctrl.adminTail :=
    congrArg (fun v => v.ctrl.adminTail) view
  have hd : (s (k+1)).nic.dev.adminHead = (s k).nic.dev.adminHead :=
    by have eq := congrArg Ena.Device.adminHead view; exact eq
  obtain ⟨cmd,⟨down,_,head,door,owe⟩,⟨r,lt,issued,unanswered⟩,prior⟩ :=
    h tail (old.symm.trans live)
  have earlier := Nat.lt_succ_of_lt lt
  refine ⟨cmd,⟨offline down,⟨r,earlier,issued⟩,hd.trans head,old.trans door,?_⟩,
    ⟨r,earlier,issued,?_⟩,NetRun.Destroy.NoUserReply.step prior (quiet tail live)⟩
  · rw [config]
    exact (owed_same dma view frame).trans owe
  · intro j lo hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with early | rfl
    · exact unanswered j lo early
    · apply clear _ tail live cmd
      rw [head]
      cases cmd <;> decide

theorem EventSuffix.live (h : EventSuffix d z) (live : z.ctrl.pendingEvents ≠ []) :
    d.ctrl.pendingEvents ≠ [] := by
  obtain ⟨sent,queue,_⟩ := h
  rw [queue]
  cases sent with
  | nil => exact live
  | cons _ _ => exact fun bad => by cases bad

theorem EventHistory.next (h : EventHistory s o k)
    (control : Control cfg (s k).nic.dev m i (s (k+1)).nic.dev (o k).deviceJournal) :
    EventHistory s o (k+1) := by
  intro live
  obtain ⟨disabled,paid⟩ := h (control.event.suffix.live live)
  exact ⟨control.disabled.trans disabled,control.event.budget paid⟩

end Kernel.Proofs.Direct.DmaRun
