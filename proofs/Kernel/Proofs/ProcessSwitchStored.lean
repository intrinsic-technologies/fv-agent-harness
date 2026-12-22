import Kernel.Proofs.ProcessSwitchRows
import Kernel.Proofs.VisitWaitFreshReturn
import Kernel.Proofs.VisitWriteFreshLocalAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open RunGuardCold.Fresh (FreshKeep)
open SlotModel.SysTransition (IssuedCall IssuedAt AnswerWords procWord stateCell state_field raxCell rax_field)
open Assembly.Slice (UserResources)
open ProcessRun (field lm)
open Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j k l t : Nat} {i : Fin 16} {ip r : Addr}

structure Stored (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (c : PlatformState) : Prop where
  issue : IssuedAt w e (traceWith e sig b) j i ip
  words : ∀ q, q < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) q)
    (SlotModel.SysTransition.trapWord (view (traceWith e sig b (j+1))).regs q)
  pid : field c i lm.procPidOff = field (traceWith e sig b j) i lm.procPidOff
  peer : ∀ v, v ≠ i → Transport.live lm (traceWith e sig b j) v →
    Frame (IssueBytes v) (traceWith e sig b j).cpu.external c.cpu.external

theorem Stored.blocked (h : Stored w e sig b j i ip c)
    (ready : RunGuardCold.Blocked.Ready w e sig b i j k c) :
    SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 1 c := by
  refine ⟨h.issue,?_,h.pid,ready.runnable,ready.peers.mode⟩
  intro q hq
  have word := h.words q hq
  by_cases ax : q = 14
  · subst q
    have saved : procWord i c.cpu.external 14 =
        SlotModel.SysTransition.trapWord (view (traceWith e sig b (j+1))).regs 14 := word.read
    rw [ite_eq_left rfl,← ready.retry.ax,saved]
    exact word
  rw [ite_eq_right ax]
  exact word

theorem Stored.answer (h : Stored w e sig b j i ip c)
    (post : RunGuardCold.Fresh.VisitWait.ReplyPost w e sig i k c t d)
    (ready : AnswerReady w e sig b (UserResources w) i r t d) :
    (view c).regs[0] = r ∧ SavedIssue w e sig b j i ip r 1 d ∧
      ∀ v, v ≠ i → Transport.live lm (traceWith e sig b j) v →
        Frame (IssueBytes v) (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨_,_,_,_,_,_,z,_,tram,mt⟩ := post
  have fr := RunGuardCold.Fresh.VisitWrite.replyKeep tram mt
  have written : AnswerWords i (view (traceWith e sig b (j+1))) (view c).regs[0] z.ram := by
    rw [tram]
    exact SlotModel.SysTransition.answer_write h.words _
  have current := written.transfer mt.mem
  obtain ⟨_,prior⟩ := ready.words
  have result := current.result.read.symm.trans prior.result.read
  rw [result] at current
  refine ⟨result,⟨h.issue,current,?_,ready.runnable,ready.peers.mode⟩,?_⟩
  · exact (ProcessRun.role_eq (off := 692) ((FreshKeep.guards fr).mono fun _ hp => .inr hp)
      i (by decide) (by decide)).trans h.pid
  intro v ne live
  exact (h.peer v ne live).trans ((FreshKeep.held fr ne).mono fun _ hp => hp.held)

theorem Stored.answerCut (h : Stored w e sig b j i ip c)
    (reply : RunGuardCold.Fresh.VisitWait.ReplyCost e sig w b 14 k c
      (fun t d => Assembly.Slice.AnswerStop w e sig b j i t d ∧
        NetRun.DenialVisit.Transfer (traceWith e sig b) j t))
    (stride : (view c).regs[15] = SlotModel.Schedule.stride i)
    (actual : traceWith e sig b k = c) (covered : CoveredPrefix e sig b k)
    (lo : j < k) (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain ⟨v,_,env,rep,top,run,ans,rd,kc,out⟩ := reply
  have same := RunGuardCold.Fresh.VisitWait.stride_injective (rep.stride.symm.trans stride)
  subst v
  have plan := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := k)
    env rep top run ans rd kc
  obtain ⟨m,x,km,ml,_,_,post⟩ := byUser plan (fun s => s.1.1.kernel.priv.1) actual covered hi user
  obtain ⟨⟨r,ready⟩,_⟩ := out post
  obtain ⟨_,held,peers⟩ := h.answer post ready
  exact ⟨m,x,by omega,ml,peers,.inr ⟨r,ready,held⟩⟩

theorem Stored.parked (h : Stored w e sig b j i ip c)
    (p : Blocked.Ready w e sig b i j k c)
    (lo : j < k) (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ ParkedCaller w e sig b i m a ∧
      SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 a ∧ Frames i c a := by
  have run : memLoad c.cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad c.cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i c.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have plan := Fresh.VisitWrite.blockPlan (sig := sig) (l := k) p.boot.2.1 p.selected p.reply
    p.ret run p.block nr
  obtain ⟨m,d,km,ml,path,_,sel,kept,data,store⟩ := byUser plan
    (fun s => s.raw.kernel.priv.1) p.actual p.covered hi user
  have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  exact ⟨m,d,by omega,ml,
    Blocked.scanBlocked p.waitingScan raw sel kept data mx store p.runnable p.saved p.retry,
    (h.blocked p).block store,Frames.block p.selected.ready sel.ready raw store⟩

end Kernel.Proofs.Direct.ProcessSwitch
