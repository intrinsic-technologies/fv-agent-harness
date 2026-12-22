import Kernel.Proofs.UserCopyDispatchOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l n j : Nat} {ip : Addr} {o : StepObs}
  {x : View} {Q : View → Prop}

open Driver.Framed (Words)
open NetRun.DenialVisit (Widen)

def DriverStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Driver.Framed.Step w e sig k a c o ∧
    NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))

theorem DriverStep.priv (h : DriverStep w e sig k a c o) : a.cpu.CPL = 0 :=
  h.1.1.1.1.request.kernel.priv.1

theorem DriverStep.leaf {P : Addr → Prop} (h : DriverStep w e sig k a c o)
    (sub : ∀ p, P p → History.Protected p ∨ Window 0x62a9c0 22 p) :
    NetRun.DenialVisit.Leaf P w e sig k a c o := by
  have hist := h.1.1.1.1
  refine ⟨⟨⟨hist.request.kernel,h.2,?_,hist.mxcsr,hist.control,
    h.1.2.2.imp_right fun log => log.mono fun _ hq => hq.2⟩,hist.skip⟩,h.1.1.2⟩
  rintro p (part|extra)
  · rcases sub p part with (guard|file)|filter
    · exact hist.request.2 p guard
    · exact hist.files p file
    · exact h.1.configFrame p filter
  exact h.1.passiveFrame p extra

def Cursor (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧
    ∃ x, Tracked i Driver.Framed.Protected n x Q ∧ Matches x (view b)

theorem normal :
    Resume.Normal e sig (Watch i (DriverStep w e sig)) (Resume.Eligible sig) (Cursor i w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.checked.1.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.checked.1.original) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.checked.1.original,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have log := safe (reading e sig op k b)
    have miss : StoresAvoid Driver.Miss e sig k b := by
      intro q v mem bad
      rw [issue.log] at mem
      exact log.2 q v mem (.inl (.inr bad))
    have fr := issueFrame issue h.world svc History.protectedInput
      (log.mono (fun _ hp => .inl (.inl hp))).2
    have words := issueFrame issue h.world svc Words.input (log.mono (fun _ hp => .inr hp)).2
    have chk : RequestStep w e sig k b c o :=
      ⟨⟨.inr ⟨op,ret⟩,SlotModel.LoaderBoundary.beforeStore issue log.1⟩,
        fr.mono fun _ hp => .inl hp⟩
    have hist : History.Step w e sig k b c o :=
      ⟨chk,fun hit => site.checked.1.skip (atSite.symm.trans hit),ret.mxcsrOf site.checked.1.mxcsr,
        fr.mono (fun _ hp => .inr hp),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨hist,miss⟩,fun hit => site.checked.2 (atSite.symm.trans hit)⟩,words,
        .inr (by rw [issue.log]; exact Driver.Framed.protectedRows log)⟩,
        by rw [issue.log]; exact log.1⟩,atSite.symm ▸ site.noEntry,site.rdi hpc mt⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Watch i (DriverStep w e sig)) (Resume.Eligible sig) (Cursor i w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ NoEntry b.cpu.RIP ∧
      (b.cpu.RIP = lm.blockedRetryPc → regRdi b.cpu = Transport.proc lm i) := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      exact ⟨eq.symm ▸ site.checked.1.original.bytes.1,eq.symm ▸ site.checked.1.skip,
        eq.symm ▸ site.noEntry,site.rdi hpc mt⟩
  obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he h seg.segments ip.1 go
  obtain ⟨same,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d ∧ NoEntry d.cpu.RIP ∧ d.cpu.RIP ≠ lm.blockedRetryPc := by
    unfold Registry.PC.skip NoEntry
    rw [p.trip.delivery.rip]
    decide
  have entered : RunControl d := by
    refine ⟨?_,?_⟩
    · intro _
      rw [p.trip.delivery.rip]
      exact ⟨by decide,by decide⟩
    · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
      exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  exact ⟨_,c,p.trip.detour
    ⟨⟨Driver.Framed.Step.interrupt (.enter p) h.world ip.2.1 ⟨fun _ => ip.1,h.masked⟩ ip.2.2.1.1,
      .enter p.trip.delivery⟩,ip.2.2⟩
    ⟨⟨Driver.Framed.Step.interrupt (.leave p) h.world no.1 entered no.2.1.1,
      .leave p.trip.restore⟩,no.2.1,fun hit => (no.2.2 hit).elim⟩,
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Tracked i Driver.Framed.Protected n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Watch i (DriverStep w e sig)) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have init : Cursor i w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt⟩
  have run : Resume.PlanCost e sig (Watch i (DriverStep w e sig)) n k a (fun _ c =>
      SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
      SlotModel.DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
    refine .segment (Inv := Cursor i w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) init normal (pauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my⟩
    cases fin with
    | done out => exact ⟨post,sc,kept,data,y,out,my⟩
  apply run.history.weaken
  rintro _ c ⟨path,_,post,sc,kept,data,out⟩
  have steps := History.Step.path (Driver.Framed.Step.path (path.map fun _ _ _ _ _ hit => hit.1.1))
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := SlotModel.KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,out⟩

theorem dispatch {R : View → View → Prop} (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e)
    (branch : ∀ {y}, Fresh i (view a) y → Begins n y (R y)) :
    Resume.PlanCost e sig (WithBoundary e sig b (DriverStep w e sig)) (162+n) k a
      (fun l c => Active (traceWith e sig b) i l ∧
        SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
          ∃ z, (∃ y, Fresh i (view a) y ∧ R y z) ∧ Matches z (view c)) := by
  have init := follow (k := k) (sig := sig) he src.selected (origin src.origin) (.refl _)
  have saved := init.onTrace (H := fun _ _ => True) src.state src.covered trivial
    (Q := WithBoundary e sig b (DriverStep w e sig))
    (fun _ hit eq _ _ => ⟨⟨hit.1,Boundary.other eq hit.2.1⟩,trivial⟩)
  apply saved.bind (m := n)
  rintro l c ⟨⟨sel,kp,dk,y,fresh,mt⟩,actual,cov,_⟩
  have cert := branch fresh
  have pos : 0 < n := by obtain ⟨m,rfl,_⟩ := cert; omega
  have run := follow (k := l) (sig := sig) he sel (cert.tracked fresh.toCaller protectedFramed) mt
  apply (activate run pos actual cov (mt.pc.trans fresh.pc) (fun hit => hit.priv)).weaken
  rintro t u ⟨active,last,keep,data,z,out,matchZ⟩
  exact ⟨active,last,kp.trans keep,dk.trans data,z,⟨y,fresh,out⟩,matchZ⟩

end Kernel.Proofs.Direct.CopyGuard.Dispatch
