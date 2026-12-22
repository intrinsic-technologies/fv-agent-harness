import Kernel.Proofs.RunGuardRecurringRejectIdle
import Kernel.Proofs.RunGuardRecurringRejectReturn
import Kernel.Proofs.AssemblySliceLayoutCursors
import Kernel.Proofs.ScheduleRunRetryPlan
import Kernel.Proofs.AssemblySliceFaultRound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick Costed)
open BootPair (VisitAt)
open SlotModel.Schedule (ScanReturn roundSlot stateWord skipWord RunAt PeerChanged
  RetryAt scanBP scanTop ScanWords)
open SlotModel.SysTransition (slotNum)
open SlotModel.ProcessRun.Orphan (frame_live active_state identity_state result_peer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z c : PlatformState} {k t l cost total : Nat} {i v : Fin 16} {ret : Addr}

theorem RejectedPick.peerWord (h : RejectedPick w e sig b i ret k x cost t z)
    (ne : v ≠ i) (live : Transport.live ProcessRun.lm x v) :
    stateWord z.cpu.external v = stateWord x.cpu.external v := by
  obtain ⟨_,_,u,_,_,orphan,_,_,_,_,scan,pop,_⟩ := h.history
  obtain ⟨_,_,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
  have fr : Frame ProcessRun.RoleBytes x.cpu.external u.cpu.external :=
    (ex.exit.guards.mono fun _ hp => .inr hp).trans entry.roles
  have same : stateWord u.cpu.external v = stateWord x.cpu.external v :=
    fr.load (n := 32) (ProcessRun.role_inside v (off := 688) (by decide) (by decide))
  have active : stateWord u.cpu.external v = 1 ∨ stateWord u.cpu.external v = 2 := by
    rw [same]
    exact (frame_live (c := x) (.refl _) v).mp live
  have kept := result_peer (m := u.cpu.external) 11 (Ne.symm ne) (active_state active).2
  exact (stateWord.frame (scan.trans pop) v).trans ((identity_state kept).trans same)

theorem RejectedDecision.peerWord
    (out : RejectedDecision w e sig b i ret k x cost t z total l c)
    (ne : v ≠ i) (live : Transport.live ProcessRun.lm x v) :
    stateWord c.cpu.external v = stateWord x.cpu.external v :=
  (stateWord.outside out.frame.frame v).trans (out.pick.peerWord ne live)

structure Survivor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i v : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState)
    (cost t : Nat) (z : PlatformState) (total l : Nat) (c : PlatformState) : Prop where
  decision : RejectedDecision w e sig b i ret k x cost t z total l c
  first : FirstSurvivor x i v
  slot : roundSlot 0 v.val = v
  earlier : ∀ u : Fin 16, u.val < v.val → skipWord c.cpu.external u
  state : stateWord c.cpu.external v = stateWord x.cpu.external v
  edges : Span e sig (RunEdge w e sig) 0 b l c
  available : restricted w c.cpu.external
  cursor : (stateWord c.cpu.external v = 2 ∧ RetryAt 0 v.val (scanBP false) (view c) ∧
      c.cpu.GPR[4] = scanTop false ∧ ScanWords false 0 0x2071d0 c.cpu.external) ∨
    (RunAt 0 0 v.val v c.cpu.external ∧ ScanReturn false 0x2071d0 (slotNum v) (view c))

theorem RejectedDecision.survivor
    (out : RejectedDecision w e sig b i ret k x cost t z total l c)
    (hb : Booted pin w e b) (pre : Span e sig (RunEdge w e sig) 0 b t z) :
    (KernelVacant w e sig b l c ∧ ScanReturn false 0x2071d0 0xffffffff (view c)) ∨
    ∃ v, Survivor w e sig b i v ret k x cost t z total l c := by
  have full := pre.trans (out.checked.map (Q := RunEdge w e sig) fun _ _ _ _ _ step => step.1.step)
  rcases out.choice with ⟨none,empty⟩ | ⟨v,first,stop⟩
  · exact .inl ⟨⟨hb,out.frame.ready,out.frame.kernel,out.cr3,out.root,empty,out.registered,
      out.covered,out.actual,full⟩,none⟩
  have index (u : Fin 16) : roundSlot 0 u.val = u := by
    apply Fin.ext
    exact (congrArg (fun m => m % 16) (Nat.zero_add u.val)).trans (Nat.mod_eq_of_lt u.isLt)
  have before (u : Fin 16) (lt : u.val < v.val) : skipWord c.cpu.external u := by
    have absent : ¬(stateWord c.cpu.external u = 1 ∨ stateWord c.cpu.external u = 2) := by
      intro active
      obtain ⟨ne,old⟩ := (out.live u).mp ((frame_live (c := c) (.refl _) u).mpr active)
      exact first.2.2 u lt ne old
    exact ⟨fun wait => absent (.inr wait),fun run => absent (.inl run)⟩
  refine .inr ⟨v,out,first,index v,before,out.peerWord first.1 first.2.1,full,?_,?_⟩
  · exact full.fold (fun _ a => restricted w a.cpu.external) (boot_restricted hb)
      (fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp)))
  rcases stop with wait | ⟨run,pop⟩
  · exact .inl wait
  refine .inr ⟨⟨Nat.zero_le _,v.isLt,index v,?_,run⟩,pop⟩
  intro j _ lt
  let u : Fin 16 := ⟨j,Nat.lt_trans lt v.isLt⟩
  rw [show roundSlot 0 j = u from index u]
  exact before u lt

end Kernel.Proofs.Direct.RunGuardCold
