import Kernel.Proofs.ProcessRingsReleaseCalls
import Kernel.Proofs.AssemblyVisitLseek
import Kernel.Proofs.ColdGuardSlotFcntlRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerWords
  AtDispatchEntry AtSchedule raxCell stateCell)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP fixed_high fixed_low)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k : Nat} {s : TraceStates}
  {u x y z t : View}

theorem handlerLeaf (o : Origin s j i ip u) (fresh : Fresh i u y)
    (hd : SysTransition.Handler y 28 0x200cae x) (mt : Matches x (view c))
    (rt : RuntimeTables w (view c).ram) :
    ProcessRings.Release.OtherCode (FsRecovery.Close.Reap.ReleaseP (UseSet (view c) i rt.files))
      (prologueCost (view c) i + tailCost (view c) i rt.files + 14) (view c)
      (fun t => ∃ z, Dup2Exit w i (view c) rt.files z ∧ AtSchedule t ∧
        t.ram = memStore z.ram (raxCell i) z.regs[0]) := by
  have pc : (view c).pc = 0x202df0 := mt.pc.trans hd.pc
  have sp : (view c).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : Fcntl.Caller (view c) i 0x200cae :=
    (Desc.dup2Caller fresh.toCaller (by rw [fresh.spAt]; unfold Fcntl.Stack; decide) hd).actual mt
  apply (Live.sys_dup2V (words := poolWords) pc entry (by rw [sp]; decide)
    rt.files rt.balanced rt.boot.fs (by unfold poolWords; decide)).bind
  intro z post
  have ex := dup2Exit entry sp rt rt.files post
  have rep : SysTransition.Reply i z := by
    refine ⟨ex.pc,?_,?_,?_⟩
    · rw [ex.sp,sp]; rfl
    · rw [ex.bx,mt.regs]
      exact (hd.keep 3 (by decide) (by decide)).trans fresh.bx
    · rw [ex.r15,mt.regs]
      exact (hd.keep 15 (by decide) (by decide)).trans fresh.stride
  have top : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    have one : memLoad z.ram 0x123ff48 64 = memLoad (view c).ram 0x123ff48 64 :=
      ex.frame.load ⟨by decide,by decide,fun _ lo _ => fixed_high room96 (Nat.le_trans (by decide) lo)⟩
    have two : memLoad (view c).ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [one,two,hd.mem,SysTransition.pushed,fresh.spAt]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have ready : memLoad z.ram (stateCell i) 32 = 1 := by
    have st := SysTransition.state_nat i
    have hy := FsRecovery.SysClose.fresh_ready o fresh
    have hx : memLoad x.ram (stateCell i) 32 = 1 :=
      ((dup2_handler_frame fresh hd).load
        ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩).trans hy
    have hc : memLoad (view c).ram (stateCell i) 32 = 1 :=
      (mt.mem.load ⟨by omega,by omega,fun _ _ _ => Records.input (by unfold Records; omega)⟩).trans hx
    exact (ex.frame.load ⟨by omega,by omega,fun _ _ _ => fixed_low room96
      (by unfold FsRecovery.Close.OutsideTable; omega) (by omega)⟩).trans hc
  apply (ProcessRings.Release.Code.fixed
    (FsRecovery.SysClose.framedRelease (U := fun _ => True)
      (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking rep top ready ex.value))
    (fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp) FsRecovery.Close.Reap.Live.allRows).weaken
  exact fun _ result => ⟨z,ex,result⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem replyFiles (ram : t.ram = memStore z.ram (raxCell i) z.regs[0])
    (mt : Matches t (view d)) : Frame Kernel.Proofs.Registry.fileBytes z.ram d.cpu.external := by
  apply Frame.trans (m' := t.ram)
  · rw [ram]
    have ra := SysTransition.rax_nat i
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    rintro p (⟨q,win⟩ | range) lo hi
    · unfold Window at win
      by_cases lt : i.val ≤ q.val <;> omega
    · omega
  exact mt.mem.mono fun _ hp => SysTransition.History.protectedInput _ (.inr hp)

theorem replyKeep {tables : FdTables (view c).ram}
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : Fresh i (view a) y) (hd : SysTransition.Handler y 28 0x200cae x)
    (mt : Matches x (view c)) (ex : Dup2Exit w i (view c) tables z)
    (ram : t.ram = memStore z.ram (raxCell i) z.regs[0]) (mt' : Matches t (view d)) :
    Frame (Dup2Keep i) (traceWith e sig b j).cpu.external d.cpu.external := by
  refine Frame.trans (m' := (view a).ram) (ent.frame.mono fun _ hp => hp.1) ?_
  refine Frame.trans (m' := (view c).ram) ((toDup2Entry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩) ?_
  refine Frame.trans (m' := z.ram) (ex.frame.mono fun _ hp => hp.2.2) ?_
  refine Frame.trans (m' := t.ram) ?_ (mt'.mem.mono fun _ hp => hp.1)
  rw [ram]
  have ra := SysTransition.rax_nat i
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  apply hp.2.1.1
  unfold Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem replyWords {tables : FdTables (view c).ram}
    (fresh : Fresh i u y) (hd : SysTransition.Handler y 28 0x200cae x)
    (mt : Matches x (view c)) (ex : Dup2Exit w i (view c) tables z)
    (ram : t.ram = memStore z.ram (raxCell i) z.regs[0]) :
    AnswerWords i u z.regs[0] t.ram := by
  rw [ram]
  apply SysTransition.answer_write
  intro k hk
  have tf := procTF_nat i
  have fr : Frame (Window (procTF i).toNat 176) y.ram z.ram := by
    refine Frame.trans (m' := x.ram) ((dup2_handler_frame fresh hd).mono fun _ hq => ?_) ?_
    · unfold Window at hq; rw [tf] at hq; unfold Records; omega
    refine Frame.trans (m' := (view c).ram) (mt.mem.mono fun _ hq => ?_) ?_
    · unfold Window at hq; rw [tf] at hq; exact Records.input (by unfold Records; omega)
    apply ex.frame.mono
    intro q hq
    unfold Window at hq
    rw [tf] at hq
    exact fixed_low room96 (by unfold FsRecovery.Close.OutsideTable; omega) (by omega)
  apply (fresh.words k hk).frame fr
  intro q hq
  have ck : (Kernel.Proofs.Direct.Schedule.cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
