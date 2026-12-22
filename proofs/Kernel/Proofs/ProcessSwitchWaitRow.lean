import Kernel.Proofs.ProcessSwitchStored
import Kernel.Proofs.ProcessSwitchFamily
import Kernel.Proofs.VisitWaitQueueSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkedCaller)
open RunGuardCold.Fresh (FreshKeep toEntry)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry Kept0)
open SlotModel.Schedule (HeldBytes ParkedBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open Schedule (procTF procTF_nat)
open ProcessRun (field lm field_load)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l n t : Nat} {i v : Fin 16} {ip : Addr} {x y : View}

theorem waitStored (call : IssuedCall w e sig b j i n ip)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 24 0x200cae x) (mt : Matches x (view h))
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (RunGuardCold.Fresh.VisitWait.Result w i h) c) :
    Stored w e sig b j i ip c ∧ (view c).regs[15] = SlotModel.Schedule.stride i := by
  have before : Frame (FreshKeep i) (traceWith e sig b j).cpu.external h.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans
      ((toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  have roles := (FreshKeep.guards before).mono (Q := ProcessRun.RoleBytes) fun _ hp => .inr hp
  obtain ⟨_,_,_,_,_,_,_,⟨z,done,sh⟩,rel,stable⟩ := res
  have actual : Frame (Kept0 0x123ff18 h.cpu.external) h.cpu.external c.cpu.external :=
    SlotModel.SysTransition.waitActual ent.selected.ready.world (.inl rfl) done sh stable
  have mid (v : Fin 16) (live : Transport.live lm (traceWith e sig b j) v) :
      Frame (HeldBytes v) h.cpu.external c.cpu.external := by
    have keep := (frame_live roles v).mpr ((frame_live (c := traceWith e sig b j) (.refl _) v).mp live)
    exact (SlotModel.SysTransition.waitPeer (.inl rfl) actual keep).held
  have self := mid i (.inl ent.origin.runnable)
  refine ⟨⟨call.start,?_,?_,fun v ne live =>
    ((FreshKeep.held before ne).trans (mid v live)).mono fun _ hp => hp.held⟩,?_⟩
  · have win : Frame (SlotModel.SysTransition.SavedFrame i) y.ram c.cpu.external := by
      apply Frame.trans (m' := x.ram)
      · rw [hd.mem,SlotModel.SysTransition.pushed,fresh.spAt]
        refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
        intro p hp lo hi
        change 0x123ff10 ≤ p.toNat at lo
        unfold SlotModel.SysTransition.SavedFrame Window at hp
        have := procTF_nat i
        have := i.isLt
        omega
      exact (mt.mem.mono (Q := SlotModel.SysTransition.SavedFrame i) fun _ hp => hp.input).trans (self.mono fun _ hp =>
        IssueBytes.held (.inl hp))
    intro q hq
    rw [← show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs]
    apply (fresh.words q hq).frame win
    intro p hp
    have := procTF_nat i
    have := i.isLt
    have ck : (Schedule.cell (procTF i) q).toNat = (procTF i).toNat + 8*q :=
      addr_sum _ _ (by omega)
    unfold SlotModel.SysTransition.SavedFrame Window
    rw [addr_sum _ _ (by omega)]
    omega
  · have id := self.mono (Q := ParkedBytes i) fun _ hp => HeldBytes.ofParked hp
    exact Eq.trans (UInt32.toBitVec_inj.mp ((field_load c i (off := 692) (by decide)).symm.trans
      ((id.load (n := 32) (ParkedBytes.processId i)).trans
        (field_load h i (off := 692) (by decide)))))
      (ProcessRun.role_eq (off := 692) roles i (by decide) (by decide))
  obtain ⟨_,_,ret⟩ := SlotModel.SysTransition.WaitDone.returned done
  rw [rel.regs,sh.regs,ret.r15]
  show (view h).regs[15] = _
  rw [mt.regs,hd.keep 15 (by decide) (by decide)]
  exact fresh.stride

def MustWait (c : PlatformState) (i : Fin 16) : Prop :=
  c.cpu.GPR[2] = 0 ∧ ∃ v, LiveTarget c.cpu.external i v c.cpu.GPR[7]

theorem waitCut (start : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 24)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l ∧
      (MustWait (traceWith e sig b j) i →
        ∃ m d, j < m ∧ m ≤ l ∧ ParkedCaller w e sig b i m d ∧
          SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 d) := by
  have entry : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      start).backedVisit.forgetBacking
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) fun o =>
    RunGuardCold.Fresh.VisitWait.routedWait4 o nr
  obtain ⟨u,h,lu,ul,span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := by
    rw [nr] at hd
    exact hd
  have atH := RunGuardCold.Fresh.VisitWait.handler entry call pre ent hist rd kc kp fresh hd24 mt
  have cut := entry.cut span
  have body : NetRun.DenialVisit.PhysicalPlan VisitInvariant w e sig b (fun t c =>
      (∃ C, Span e sig (RunGuardCold.Fresh.VisitWait.BodyTick w e sig b C i) u h t c) ∧
      u + 1 ≤ t ∧ RunGuardCold.Fresh.VisitWait.BodyPost w e i h t c ∧
      (MustWait (traceWith e sig b j) i → c.cpu.GPR[0] = kBlock)) u h := by
    by_cases force : MustWait (traceWith e sig b j) i
    · obtain ⟨opts,v,target⟩ := force
      obtain ⟨arg,opt⟩ := waitArguments ent fresh hd24 mt
      have hit := target.handler ent fresh hd24 mt
      rw [← arg] at hit
      obtain ⟨m,pos,steps⟩ := hit.fresh atH hm (opt.trans opts)
      have plan := RunGuardCold.Fresh.VisitWait.bodyPhysical entry cut atH.dev atH.reg req
        atH.back steps.history
      refine ⟨m,pos,plan.weaken ?_⟩
      rintro t c ⟨path,lo,post,result,_⟩
      exact ⟨⟨True,path⟩,by omega,post,fun _ => result⟩
    obtain ⟨m,pos,plan⟩ := atH.body entry cut ent kp hm req
    exact ⟨m,pos,plan.weaken fun out => ⟨out.1,out.2.1,out.2.2,fun h => (force h).elim⟩⟩
  obtain ⟨_,_,plan⟩ := body
  obtain ⟨t,c,ut,tl,sp,_,⟨C,path⟩,_,post,forced⟩ :=
    byUser plan (fun s => s.priv) cut.actual cut.covered ul user
  have stop := entry.cut (span.trans sp)
  have copy := RunGuardCold.Fresh.VisitWait.atReply entry call nr pre ent hist rd kc kp dk fresh
    hd24 mt atH cut stop path (by omega) post
  obtain ⟨stored,stride⟩ := waitStored call ent fresh hd24 mt post.1.2
  rcases copy.2 with ⟨ready,_⟩ | ⟨_,_,ans⟩
  · obtain ⟨m,d,jm,ml,park,held,fr⟩ := stored.parked ready (by omega) tl user
    refine ⟨⟨m,d,jm,ml,?_,.inl ⟨park,held⟩⟩,fun _ => ⟨m,d,jm,ml,park,held⟩⟩
    intro v ne live
    exact (stored.peer v ne live).trans ((fr.peer v ne).mono fun _ hp => hp.held)
  refine ⟨stored.answerCut ans stride stop.actual stop.covered (by omega) tl user,?_⟩
  intro force
  obtain ⟨_,_,_,_,_,_,value,_⟩ := ans
  exact (value (forced force)).elim

end Kernel.Proofs.Direct.ProcessSwitch
