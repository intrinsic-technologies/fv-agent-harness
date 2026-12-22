import Kernel.Proofs.FamilyForkPending
import Kernel.Proofs.FamilyForkLeafJournal
import Kernel.Proofs.FamilyForkDriverReplay
import Kernel.Proofs.AssemblyVisitPrefix
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.ProcessRunForkComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (trapWord IssuedCall PidStep AtDispatchEntry OutsideFork)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k n : Nat}
  {s : TraceStates} {b a : PlatformState} {p i : Fin 16} {ip : Addr} {x : View} {Q : View → Prop}

abbrev LStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Kernel.Proofs.Registry.PC.Avoid.OtherStep (Widen Kernel.Proofs.Registry.PC.Journal.kept) w e sig

theorem LStep.fstep {t : Nat} {a c : PlatformState} {o : StepObs} (h : LStep w e sig t a c o) :
    FStep w e sig t a c o :=
  .inr (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf.original (P := Kernel.Proofs.Registry.PC.Journal.kept) h)

theorem journalLeaf (sel : Selected w e p b) (he : EnvValid c6iMetalLayout e)
    (cert : Kernel.Proofs.Registry.PC.PhysicalJournal.Cert n x Q) (mt : Direct.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (LStep w e sig) n k b (fun l c =>
      Span e sig (LStep w e sig) k b l c ∧ k+n ≤ l ∧
      Selected w e p c ∧ Kept b c ∧ DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have plan := Kernel.Proofs.Registry.PC.Avoid.followOther
    (P := Widen Kernel.Proofs.Registry.PC.Journal.kept) (i := k) (sig := sig)
    (Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input
      fun _ hp => Kernel.Proofs.Registry.PC.Journal.kept_input hp)
    (kernelHandler he) sel.ready sel.kernel cert mt
  apply plan.history.weaken
  rintro l c ⟨log,lo,ready,kernel,keep,data,mx,y,out,rel⟩
  have span := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ step => step.1.1.kernel
  have pt : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro q hq
    have inp := Inputs.tables hq
    exact (rel.mem q inp).trans (((tables y out) q hq).trans (mt.mem q inp).symm)
  exact ⟨log,lo,
    ⟨ready,kernel,sel.system.transfer keep.regs,ready.image sel.image pt,
    keep.root.trans sel.root,KernelChecked.memory span sel.ready ready keep sel.memory,
    by rw [data.debugctl]; exact sel.off⟩,keep,data,mx,y,out,rel⟩

theorem handlerFramed (src : SysTransition.AtDispatchEntry w e sig b j p ip k a)
    (he : EnvValid c6iMetalLayout e) (nr : regRax (traceWith e sig b j).cpu = 22)
    (roles : Roles (traceWith e sig b) k) (dma : FlowCert.DmaBacked a.cpu.external) :
    Resume.PlanCost e sig (SysTransition.Driver.Framed.Step w e sig) 183 k a (fun l d =>
      Span e sig (SysTransition.Driver.Framed.Step w e sig) k a l d ∧ k+183 ≤ l ∧
        ForkWithTrapWords w e sig b j p l d) := by
  have plan := SysTransition.Driver.Framed.follow (k := k) (sig := sig) he src.selected
    (ForkFramed.fork_route src.origin nr) (.refl _)
  apply plan.history.weaken
  rintro l d ⟨framed,lo,sel,_,data,u,out,mt⟩
  have span := SysTransition.Driver.Framed.Step.path framed
  obtain ⟨entry,frame,words⟩ := out.serviced src.origin mt
  obtain ⟨cov,eq,_⟩ := span.traced src.state src.covered
  refine ⟨framed,lo,
    ⟨⟨eq,cov,sel,SysTransition.History.Step.roles span src.state src.covered roles,
    entry,SysTransition.History.Step.conditions span src.conditions sel.ready sel.kernel,
    frame.fromInputs src.frame,
    fork_dma dma (SysTransition.RequestStep.path (SysTransition.History.Step.path span))⟩,?_,
    data.ordinary src.data⟩⟩
  intro t ht
  have word := words t ht
  rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
  exact word

theorem scanLeaf (h : ForkEntry p (view (s j))) (he : EnvValid c6iMetalLayout e)
    (sel : Selected w e p (s j))
    (can : memLoad (s j).cpu.external (fieldAddr p 712) 32 ≠ 0)
    (space : ¬pidFull (s j).cpu.external) :
    ∃ n, Resume.PlanCost e sig (LStep w e sig) n j (s j) (fun l d =>
      Span e sig (LStep w e sig) j (s j) l d ∧ j+n ≤ l ∧
        (Exhausted w e p (s j) d ∨
          ∃ y, ForkAtTarget (view (s j)).regs (view (s j)).ram p y ∧ y.pc ≠ 0x2015cb ∧
            Direct.Matches y (view d) ∧ Selected w e p d ∧ Kept (s j) d ∧ DataKept (s j) d ∧
            d.cpu.MXCSR = (s j).cpu.MXCSR)) := by
  have cert := Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkEntry.search
    h can space
  have plan := journalLeaf (k := j) (sig := sig) sel he cert (.refl _) fun _ r => by
    rw [r.ram]
    exact source_tables (source_stack p _ _)
  obtain ⟨r,total⟩ := RunGuardCold.Cost.bindVariable plan (S := fun l d =>
      Span e sig (LStep w e sig) j (s j) l d ∧
        (Exhausted w e p (s j) d ∨
          ∃ y, ForkAtTarget (view (s j)).regs (view (s j)).ram p y ∧ y.pc ≠ 0x2015cb ∧
            Direct.Matches y (view d) ∧ Selected w e p d ∧ Kept (s j) d ∧ DataKept (s j) d ∧
            d.cpu.MXCSR = (s j).cpu.MXCSR)) (by
    rintro t a ⟨path,_,sa,keep,data,mx,y,target,mt⟩
    by_cases ex : y.pc = 0x2015cb
    · have fail :=
        Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkEntry.exhausted
          h target ex
      refine ⟨20,(journalLeaf (k := t) (sig := sig) sa he fail mt fun _ out => by
        rw [target.ram]
        exact out.tables).weaken ?_⟩
      rintro l d ⟨more,_,sd,keep',data',mx',z,out,md⟩
      refine ⟨path.trans more,.inl ⟨sd,keep.trans keep',data.trans data',mx'.trans mx,?_,?_⟩⟩
      · exact (out.actual md).1
      · have fr := md.mem
        rw [out.mem] at fr
        exact fr
    · exact ⟨0,.here ⟨path,.inr ⟨y,target,ex,mt,sa,keep,data,mx⟩⟩⟩)
  exact ⟨_,total.history.weaken fun ⟨_,lo,rest⟩ => ⟨rest.1,lo,rest.2⟩⟩

def ForkPreL (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => SysTransition.Driver.Framed.Prefix w e sig t a c o ∨ LStep w e sig t a c o

theorem ForkPreL.ordinary {t : Nat} {a c : PlatformState} {o : StepObs}
    (h : ForkPreL w e sig t a c o) :
    Kernel.Proofs.Direct.NetRun.DenialVisit.OrdinaryCall w e sig t a c o := by
  rcases h with g | g
  · exact .inl g
  · exact .inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed
      (P := Kernel.Proofs.Registry.PC.Journal.kept) g)

def ScanPendingL (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (d : PlatformState) : Prop :=
  (RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i 0xfffffffffffffff5 l d ∧
    SlotModel.NetRun.Denial.PendingKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
    Frame (OutsideFork i) (traceWith e sig b k).cpu.external d.cpu.external) ∨
  ∃ k' a h x y, Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a ∧
    AtDispatchEntry w e sig b k i ip k' a ∧ Span e sig (FStep w e sig) k' a h x ∧
    ForkWithTrapWords w e sig b k i h x ∧ Span e sig (FStep w e sig) h x l d ∧
    ForkAtTarget (view x).regs (view x).ram i y ∧ y.pc ≠ 0x2015cb ∧
    Direct.Matches y (view d) ∧ Selected w e i d ∧ Kept x d ∧ DataKept x d ∧
    d.cpu.MXCSR = x.cpu.MXCSR

theorem forkScanLocal (p : Assembly.Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip)
    (nr : regRax (traceWith e sig b k).cpu = 22)
    (can : field (traceWith e sig b k) i lm.procCanForkOff ≠ 0)
    (space : ¬pidFull (traceWith e sig b k).cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ForkPreL w e sig) cost (k+1)
      (traceWith e sig b (k+1)) (ScanPendingL w e sig b k i ip) := by
  have hw := call.call.landed.world
  have he := call.env
  obtain ⟨c,_,entry⟩ := call.entryDriverChecked
  obtain ⟨owner,ch⟩ := src.user.system.channels
  have start := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have first := entry.history.map (Q := ForkPreL w e sig)
    fun _ _ _ _ _ hit => .inl (.inl hit)
  have head : Resume.PlanCost e sig (ForkPreL w e sig) (c+183) (k+1) (traceWith e sig b (k+1))
      (fun h x => ∃ k' a, Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a ∧
        AtDispatchEntry w e sig b k i ip k' a ∧ Span e sig (FStep w e sig) k' a h x ∧
        k+1 ≤ k' ∧ k'+183 ≤ h ∧ ForkWithTrapWords w e sig b k i h x) := by
    refine first.bind ?_
    rintro k' a ⟨path,lo,ent⟩
    have pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a :=
      path.map fun _ _ _ _ _ hit => Or.inl hit.1.1
    have kle : k+1 ≤ k' :=
      path.fold (fun t _ => k+1 ≤ t) (Nat.le_refl _) fun _ _ _ _ hle _ _ => Nat.le_succ_of_le hle
    have roles := (call.pidRegistry pre ch).1
    have dma := (BootLayout.resourcePidSpan hw start.1 start.2 pre).2
    apply ((handlerFramed (sig := sig) ent he nr roles dma).map
      (Q := ForkPreL w e sig) fun _ _ _ _ _ s => .inl (.inr s)).weaken
    rintro h x ⟨hspan,lo',fa⟩
    exact ⟨k',a,pre,ent,(SysTransition.Driver.Framed.Step.path hspan).map
      fun _ _ _ _ _ s => .inl s,kle,lo',fa⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable head
      (S := ScanPendingL w e sig b k i ip) (by
    rintro h x ⟨k',a,pre,ent,hspan,kle,lo',fa⟩
    have eq := fa.state
    subst eq
    have rolesF : Frame RoleBytes (traceWith e sig b k).cpu.external
        (traceWith e sig b h).cpu.external := fa.frame.guards.mono fun _ hp => .inr hp
    have can' : memLoad (traceWith e sig b h).cpu.external (fieldAddr i 712) 32 ≠ 0 := by
      rw [rolesF.load (n := 32) (role_inside i (off := 712) (by decide) (by decide)),
        field_load (traceWith e sig b k) i (off := 712) (by decide)]
      intro z
      exact can (UInt32.toBitVec_inj.mp (z.trans rfl))
    have space' : ¬pidFull (traceWith e sig b h).cpu.external := by
      unfold pidFull
      rw [fork_counter fa.frame]
      exact space
    obtain ⟨s',scan⟩ := scanLeaf (sig := sig) (s := traceWith e sig b) (j := h)
      fa.entry he fa.selected can' space'
    refine ⟨s',(scan.map (Q := ForkPreL w e sig) fun _ _ _ _ _ s => .inr s).weaken ?_⟩
    rintro l d ⟨sspan0,lo'',out⟩
    have sspan : Span e sig (FStep w e sig) h (traceWith e sig b h) l d :=
      sspan0.map fun _ _ _ _ _ s => s.fstep
    rcases out with ex | ⟨y,target,miss,mt,sd,kd,dd,mx⟩
    · obtain ⟨post,res⟩ := exhaustedPost (cost := 183) src call pre ent hspan fa sspan ex
        (by omega)
      exact .inl ⟨RunGuardCold.Altered.Pick.ready
        ⟨p,src,(log.user src.user.cpu.ready.slot.user.cpl).1,call,post⟩ (by decide) res,
        exhaustedPending fa ex,exhaustedFrame fa ex⟩
    · exact .inr ⟨k',a,h,traceWith e sig b h,y,pre,ent,hspan,fa,sspan,target,miss,mt,sd,kd,dd,mx⟩)
  exact ⟨c+183+m,by omega,total⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
